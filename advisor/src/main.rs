//! Persistent, board-only decision profiler. All lengths are plies after the proposed move.
mod replay_bench;

use cozy_chess::{util, Board, Color, Move, Piece};
use serde::Deserialize;
use serde_json::{json, Value};
use std::io::{self, BufRead, Write};
use std::time::{Duration, Instant};

#[derive(Clone, Copy, Deserialize)]
#[serde(rename_all = "snake_case")]
enum Goal {
    Mate,
    Material { threshold: i32 },
}

#[derive(Clone, Deserialize)]
#[serde(deny_unknown_fields)]
struct Request {
    fen: String,
    offer: Option<String>,
    candidate: String,
    goal: Goal,
    depth: u8,
    #[serde(default)]
    witness: bool,
    nodes: u64,
    millis: u64,
}

struct Search {
    attacker: Color,
    nodes: u64,
    limit: u64,
    deadline: Instant,
}

fn live(b: &Board) -> bool {
    b.generate_moves(|_| true)
}

fn balance(b: &Board, side: Color) -> i32 {
    let mut score = 0;
    for (piece, value) in [
        (Piece::Pawn, 1),
        (Piece::Knight, 3),
        (Piece::Bishop, 3),
        (Piece::Rook, 5),
        (Piece::Queen, 9),
    ] {
        let count = |c| (b.pieces(piece) & b.colors(c)).len() as i32;
        score += value * (count(side) - count(!side));
    }
    score
}

fn moves(b: &Board) -> Vec<Move> {
    let mut list = Vec::with_capacity(40);
    b.generate_moves(|batch| {
        list.extend(batch);
        false
    });
    list
}

fn child(b: &Board, m: Move) -> Board {
    let mut next = b.clone();
    next.play_unchecked(m);
    next
}

impl Search {
    fn visit(&mut self) -> Result<(), ()> {
        if self.nodes >= self.limit || Instant::now() >= self.deadline {
            return Err(());
        }
        self.nodes += 1;
        Ok(())
    }

    fn reached(&mut self, b: &Board, goal: Goal) -> Result<bool, ()> {
        if b.side_to_move() == self.attacker {
            return Ok(false);
        }
        match goal {
            Goal::Mate => Ok(!b.checkers().is_empty() && !live(b)),
            Goal::Material { threshold } => {
                if balance(b, self.attacker) < threshold {
                    return Ok(false);
                }
                let replies = moves(b);
                if replies.is_empty() {
                    return Ok(false);
                }
                for m in replies {
                    self.visit()?;
                    let q = child(b, m);
                    if balance(&q, self.attacker) < threshold || !live(&q) {
                        return Ok(false);
                    }
                }
                Ok(true)
            }
        }
    }

    fn force(&mut self, b: &Board, goal: Goal, depth: u8) -> Result<(bool, Option<Move>), ()> {
        self.visit()?;
        if self.reached(b, goal)? {
            return Ok((true, None));
        }
        if depth == 0 {
            return Ok((false, None));
        }
        let attack = b.side_to_move() == self.attacker;
        let legal = moves(b);
        if legal.is_empty() {
            return Ok((false, None));
        }
        for m in legal {
            if self.force(&child(b, m), goal, depth - 1)?.0 == attack {
                return Ok((attack, Some(m)));
            }
        }
        Ok((!attack, None))
    }

    // Keep one choice for the policy owner and cover every opposing move.
    fn policy(
        &mut self,
        b: &Board,
        goal: Goal,
        depth: u8,
        attacking: bool,
        path: &mut Vec<String>,
        rows: &mut Vec<Vec<String>>,
    ) -> Result<bool, ()> {
        self.visit()?;
        if self.reached(b, goal)?
            || (!attacking
                && matches!(goal, Goal::Material { .. })
                && self.reached(b, Goal::Mate)?)
        {
            return Ok(attacking);
        }
        if depth == 0 || !live(b) {
            return Ok(!attacking);
        }
        let chooses = (b.side_to_move() == self.attacker) == attacking;
        let start = rows.len();
        for m in moves(b) {
            path.push(util::display_uci_move(b, m).to_string());
            let succeeds = self.policy(&child(b, m), goal, depth - 1, attacking, path, rows)?;
            if succeeds && chooses {
                rows.push(path.clone());
            }
            path.pop();
            if succeeds == chooses {
                if !succeeds {
                    rows.truncate(start);
                }
                return Ok(succeeds);
            }
        }
        Ok(!chooses)
    }

    fn assess(&mut self, b: &Board, m: Move, req: &Request) -> Result<Value, ()> {
        let q = child(b, m);
        let (won, first) = self.force(&q, req.goal, req.depth)?;
        let (status, witness) = if won {
            ("allows_goal", first)
        } else if matches!(req.goal, Goal::Material { .. }) {
            let (mate, first) = self.force(&q, Goal::Mate, req.depth)?;
            (if mate { "allows_mate" } else { "avoids" }, first)
        } else {
            ("avoids", None)
        };
        Ok(
            json!({"move":util::display_uci_move(b,m).to_string(),"status":status,
                  "first":witness.map(|w|util::display_uci_move(&q,w).to_string())}),
        )
    }
}

fn run(req: Request) -> Result<Value, String> {
    let start = Instant::now();
    if req.depth > 32 {
        return Err("maximum depth is 32 plies".into());
    }
    let deadline = start
        .checked_add(Duration::from_millis(req.millis))
        .ok_or("invalid deadline")?;
    let mut b = Board::from_fen(&req.fen, false).map_err(|e| e.to_string())?;
    if let Some(uci) = &req.offer {
        let offer = util::parse_uci_move(&b, uci).map_err(|e| e.to_string())?;
        if !b.is_legal(offer) {
            return Err("illegal offer".into());
        }
        b.play_unchecked(offer);
    }
    if !live(&b) {
        return Ok(json!({"status":"terminal"}));
    }
    let m = util::parse_uci_move(&b, &req.candidate).map_err(|e| e.to_string())?;
    if !b.is_legal(m) {
        return Err("illegal candidate".into());
    }
    let mut s = Search {
        attacker: !b.side_to_move(),
        nodes: 0,
        limit: req.nodes,
        deadline,
    };
    let candidate = s
        .assess(&b, m, &req)
        .unwrap_or_else(|_| json!({"move":req.candidate,"status":"unknown"}));
    let candidate_nodes = s.nodes;
    let candidate_us = start.elapsed().as_micros();
    let mut alternative = Value::Null;
    let mut search_status = "unneeded";
    if matches!(
        candidate["status"].as_str(),
        Some("allows_goal" | "allows_mate")
    ) {
        search_status = "exhausted";
        for other in moves(&b).into_iter().filter(|x| *x != m) {
            match s.assess(&b, other, &req) {
                Ok(r) if r["status"] == "avoids" => {
                    alternative = r;
                    search_status = "found";
                    break;
                }
                Ok(_) => (),
                Err(()) => {
                    search_status = "unknown";
                    break;
                }
            }
        }
    } else if candidate["status"] == "unknown" {
        search_status = "unknown"
    }
    let mut attack = Value::Null;
    let mut defense = Value::Null;
    if req.witness {
        let objective = match candidate["status"].as_str() {
            Some("allows_goal") => Some(req.goal),
            Some("allows_mate") => Some(Goal::Mate),
            _ => None,
        };
        if let Some(goal) = objective {
            let mut rows = Vec::new();
            attack = match s.policy(
                &child(&b, m),
                goal,
                req.depth,
                true,
                &mut Vec::new(),
                &mut rows,
            ) {
                Ok(true) => json!({"status":"complete","rows":rows,"objective":match goal {
                    Goal::Mate => json!("mate"), Goal::Material{threshold} => json!({"material":{"threshold":threshold}})
                }}),
                Ok(false) => return Err("attack replay disagrees with search".into()),
                Err(()) => json!({"status":"unknown"}),
            };
        }
        let escape = if candidate["status"] == "avoids" {
            Some(m)
        } else {
            alternative["move"]
                .as_str()
                .and_then(|uci| util::parse_uci_move(&b, uci).ok())
        };
        if let Some(escape) = escape {
            let mut rows = Vec::new();
            let result = s.policy(
                &child(&b, escape),
                req.goal,
                req.depth,
                false,
                &mut Vec::new(),
                &mut rows,
            );
            defense = match result {
                Ok(true) => {
                    json!({"status":"complete","escape":util::display_uci_move(&b,escape).to_string(),"rows":rows})
                }
                Ok(false) => json!({"status":"no_joint_defense"}),
                Err(()) => json!({"status":"unknown"}),
            };
        }
    }
    Ok(
        json!({"attack":attack,"defense":defense,"candidate":candidate,"alternative":alternative,"alternative_status":search_status,
        "scope":"board","nodes":s.nodes,"candidate_nodes":candidate_nodes,"candidate_us":candidate_us,"total_us":start.elapsed().as_micros()}),
    )
}

#[derive(Deserialize)]
struct Fixture {
    name: String,
    request: Request,
    status: String,
    first: Option<String>,
}

fn fixtures() -> Vec<Fixture> {
    serde_json::from_str(include_str!("../fixtures.json")).expect("valid fixture manifest")
}

fn check(f: &Fixture) -> Value {
    let r = run(f.request.clone()).unwrap_or_else(|e| json!({"error":e}));
    let status = if r.get("error").is_some() {
        "error"
    } else {
        r["status"]
            .as_str()
            .or(r["candidate"]["status"].as_str())
            .expect("status")
    };
    assert_eq!(status, f.status, "{}: {}", f.name, r);
    if let Some(first) = &f.first {
        assert_eq!(r["candidate"]["first"], first.as_str());
    }
    r
}

#[test]
fn reference_positions() {
    for fixture in fixtures() {
        check(&fixture);
    }
}

#[test]
fn partial_proof_survives_cutoff() {
    let mut req = fixtures().remove(0).request;
    let complete = run(req.clone()).unwrap();
    assert_eq!(complete["alternative_status"], "found");
    req.nodes = complete["candidate_nodes"].as_u64().unwrap();
    let partial = run(req.clone()).unwrap();
    assert_eq!(partial["candidate"]["status"], "allows_goal");
    assert_eq!(partial["alternative_status"], "unknown");
    req.nodes = 0;
    assert_eq!(run(req.clone()).unwrap()["candidate"]["status"], "unknown");
    req.millis = 0;
    req.nodes = 500000;
    assert_eq!(run(req).unwrap()["candidate"]["status"], "unknown");
}

fn main() -> io::Result<()> {
    if std::env::args().nth(1).as_deref() == Some("--bench-replay") {
        return replay_bench::run(false);
    }
    if std::env::args().nth(1).as_deref() == Some("--bench-paired") {
        return replay_bench::run(true);
    }
    if std::env::args().nth(1).as_deref() == Some("--bench") {
        for fixture in fixtures() {
            let mut times = Vec::new();
            for _ in 0..21 {
                let start = Instant::now();
                check(&fixture);
                times.push(start.elapsed().as_micros());
            }
            times.sort_unstable();
            println!(
                "{}: median {} us, p95 {} us",
                fixture.name, times[10], times[19]
            );
        }
        return Ok(());
    }
    let mut out = io::BufWriter::new(io::stdout().lock());
    for line in io::stdin().lock().lines() {
        let result = serde_json::from_str(&line?)
            .map_err(|e| e.to_string())
            .and_then(run);
        writeln!(out, "{}", result.unwrap_or_else(|e| json!({"error":e})))?;
        out.flush()?;
    }
    Ok(())
}

#[test]
#[ignore = "build the Lean reference executable with lake build profileDecision"]
fn differential_profiles() {
    use std::{collections::BTreeMap, path::Path, process::Command};
    let oracle = Path::new(env!("CARGO_MANIFEST_DIR")).join("../.lake/build/bin/profileDecision");
    for fixture in fixtures() {
        let req = fixture.request;
        let b = Board::from_fen(&req.fen, false).unwrap();
        let goal = match req.goal {
            Goal::Mate => "mate".to_string(),
            Goal::Material { threshold } => threshold.to_string(),
        };
        let result = Command::new(&oracle)
            .args([&req.fen, &req.depth.to_string(), &goal])
            .output()
            .unwrap();
        assert!(result.status.success());
        let stdout = String::from_utf8(result.stdout).unwrap();
        let expected: BTreeMap<_, _> = stdout
            .lines()
            .map(|line| {
                let (m, s) = line.split_once(' ').unwrap();
                (m.to_owned(), s.to_owned())
            })
            .collect();
        let mut actual = BTreeMap::new();
        for m in moves(&b) {
            let mut search = Search {
                attacker: !b.side_to_move(),
                nodes: 0,
                limit: 10_000_000,
                deadline: Instant::now() + Duration::from_secs(5),
            };
            let r = search.assess(&b, m, &req).unwrap();
            actual.insert(
                r["move"].as_str().unwrap().to_owned(),
                r["status"].as_str().unwrap().to_owned(),
            );
        }
        assert_eq!(actual, expected, "{}", fixture.name);
    }
}

#[test]
#[ignore = "requires lake build profileDecision"]
fn replay_french_defense() {
    use std::process::{Command, Stdio};
    let mut req = fixtures().remove(0).request;
    req.witness = true;
    req.millis = 5000;
    let result = run(req.clone()).unwrap();
    let proof = &result["defense"];
    assert_eq!(proof["status"], "complete");
    let mut rows = proof["rows"].as_array().unwrap().clone();
    assert!(!rows.is_empty());
    let verify = |rows: &[Value]| {
        let mut verifier = Command::new(concat!(
            env!("CARGO_MANIFEST_DIR"),
            "/../.lake/build/bin/profileDecision"
        ))
        .args([&req.fen, "3", "2", proof["escape"].as_str().unwrap()])
        .stdin(Stdio::piped())
        .spawn()
        .unwrap();
        serde_json::to_writer(verifier.stdin.take().unwrap(), rows).unwrap();
        verifier.wait().unwrap().code()
    };
    assert_eq!(verify(&rows), Some(0));
    rows.pop();
    assert_eq!(verify(&rows), Some(1));
    req.nodes = result["nodes"].as_u64().unwrap() - 1;
    let partial = run(req).unwrap();
    assert_eq!(partial["alternative_status"], "found");
    assert_eq!(partial["defense"]["status"], "unknown");
}

#[test]
#[ignore = "requires lake build profileDecision"]
fn replay_french_attack() {
    use std::process::{Command, Stdio};
    let mut req = fixtures().remove(0).request;
    req.witness = true;
    req.millis = 5000;
    let result = run(req.clone()).unwrap();
    let proof = &result["attack"];
    assert_eq!(proof["status"], "complete");
    let rows = proof["rows"].as_array().unwrap();
    let verify = |req: &Request, rows: &[Value]| {
        let mut verifier = Command::new(concat!(
            env!("CARGO_MANIFEST_DIR"),
            "/../.lake/build/bin/profileDecision"
        ));
        verifier.args([&req.fen, "3", "2"]);
        if let Some(offer) = &req.offer {
            verifier.args(["offer", offer]);
        }
        let mut child = verifier
            .args(["attack", &req.candidate])
            .stdin(Stdio::piped())
            .spawn()
            .unwrap();
        serde_json::to_writer(child.stdin.take().unwrap(), rows).unwrap();
        child.wait().unwrap().code()
    };
    assert_eq!(verify(&req, rows), Some(0));
    let mut incomplete = rows.clone();
    incomplete.remove(
        rows.iter()
            .position(|row| row.as_array().unwrap().len() == 3)
            .unwrap(),
    );
    assert_eq!(verify(&req, &incomplete), Some(1));
    req.fen = "r1b2rk1/p2n1ppp/2pb4/q2p4/1p1PnB2/3B1Q2/PPP1NPPP/1K1NR2R b - - 3 13".into();
    req.offer = Some("f8e8".into());
    let pre = run(req.clone()).unwrap();
    for key in ["candidate", "alternative", "attack", "defense"] {
        assert_eq!(pre[key], result[key]);
    }
    assert_eq!(verify(&req, rows), Some(0));
}
