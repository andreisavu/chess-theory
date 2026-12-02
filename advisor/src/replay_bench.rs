//! Measure when a checked candidate verdict becomes available to a caller.
use super::fixtures;
use serde_json::Value;
use std::io::{self, BufRead, BufReader, Write};
use std::path::Path;
use std::process::{Command, Stdio};
use std::time::{Duration, Instant};

fn fresh(checker: &Path, args: &[String], rows: &Value) -> io::Result<()> {
    let mut child = Command::new(checker)
        .args(args)
        .stdin(Stdio::piped())
        .stdout(Stdio::null())
        .spawn()?;
    serde_json::to_writer(child.stdin.take().unwrap(), rows)?;
    if child.wait()?.success() {
        Ok(())
    } else {
        Err(io::Error::other("fresh checker rejected certificate"))
    }
}

struct Server {
    child: std::process::Child,
    input: std::process::ChildStdin,
    output: BufReader<std::process::ChildStdout>,
}

impl Server {
    fn new(checker: &Path) -> io::Result<Self> {
        let mut child = Command::new(checker)
            .arg("--serve")
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .spawn()?;
        let input = child.stdin.take().unwrap();
        let output = BufReader::new(child.stdout.take().unwrap());
        let mut server = Self {
            child,
            input,
            output,
        };
        server.exchange(&Value::Null, "2")?;
        Ok(server)
    }

    fn exchange(&mut self, request: &Value, expected: &str) -> io::Result<()> {
        serde_json::to_writer(&mut self.input, request)?;
        writeln!(self.input)?;
        self.input.flush()?;
        let mut reply = String::new();
        self.output.read_line(&mut reply)?;
        if reply.trim() != expected {
            return Err(io::Error::other(format!(
                "checker returned {reply:?}, expected {expected}"
            )));
        }
        Ok(())
    }

    fn close(mut self) -> io::Result<()> {
        drop(self.input);
        if self.child.wait()?.success() {
            Ok(())
        } else {
            Err(io::Error::other("checker failed"))
        }
    }
}

pub(super) fn run(paired: bool) -> io::Result<()> {
    let manifest: Value = serde_json::from_str(include_str!("../fixtures.json"))?;
    let mut worker = Command::new(std::env::current_exe()?)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()?;
    let mut input = worker.stdin.take().unwrap();
    let mut output = BufReader::new(worker.stdout.take().unwrap());
    let checker = Path::new(env!("CARGO_MANIFEST_DIR")).join("../.lake/build/bin/profileDecision");
    let mut server = if paired {
        Some(Server::new(&checker)?)
    } else {
        None
    };
    if paired {
        print!("checker,");
    }
    println!("budget_ms,fixture,trial,outcome,worker_us,total_us");
    // Keep worker startup outside the warm round-trip measurement.
    writeln!(input, "{{}}")?;
    input.flush()?;
    output.read_line(&mut String::new())?;
    for (i, fixture) in fixtures().into_iter().enumerate() {
        let kind = match fixture.status.as_str() {
            "allows_goal" | "allows_mate" => "attack",
            "avoids" => "defense",
            _ => continue,
        };
        for budget in [10, 50, 250] {
            let mut request = manifest[i]["request"].clone();
            request["witness"] = true.into();
            request["millis"] = budget.into();
            for trial in 1..=5 {
                let start = Instant::now();
                serde_json::to_writer(&mut input, &request)?;
                writeln!(input)?;
                input.flush()?;
                let mut reply = String::new();
                output.read_line(&mut reply)?;
                let result: Value = serde_json::from_str(&reply)?;
                let worker_time = start.elapsed();
                let proof = &result[kind];
                let label = result["candidate"]["status"].as_str();
                if label != Some("unknown") && label != Some(&fixture.status) {
                    return Err(io::Error::other(format!("unexpected verdict: {result}")));
                }
                let goal = if fixture.status == "allows_mate" {
                    &Value::Null
                } else {
                    &request["goal"]
                };
                let objective = goal["material"]["threshold"]
                    .as_i64()
                    .map(|v| v.to_string())
                    .unwrap_or_else(|| "mate".into());
                let mut args = vec![
                    fixture.request.fen.clone(),
                    fixture.request.depth.to_string(),
                    objective,
                ];
                if let Some(offer) = &fixture.request.offer {
                    args.extend(["offer".into(), offer.clone()]);
                }
                if kind == "attack" {
                    args.push("attack".into());
                }
                args.push(fixture.request.candidate.clone());
                let setup = start.elapsed();
                let order: &[bool] = if !paired {
                    &[false]
                } else if trial % 2 == 0 {
                    &[true, false]
                } else {
                    &[false, true]
                };
                for &warm in order {
                    let replay = Instant::now();
                    let complete = proof["status"] == "complete";
                    if complete {
                        if warm {
                            server.as_mut().unwrap().exchange(
                                &serde_json::json!({"args":args,"rows":proof["rows"]}),
                                "0",
                            )?;
                        } else {
                            fresh(&checker, &args, &proof["rows"])?;
                        }
                    }
                    let total = setup + replay.elapsed();
                    let outcome = if !complete {
                        "unknown"
                    } else if total <= Duration::from_millis(budget) {
                        "verified"
                    } else {
                        "late"
                    };
                    if paired {
                        print!("{},", if warm { "warm" } else { "fresh" });
                    }
                    println!(
                        "{budget},{},{trial},{outcome},{},{}",
                        fixture.name,
                        worker_time.as_micros(),
                        total.as_micros()
                    );
                }
            }
        }
    }
    if let Some(s) = server {
        s.close()?;
    }
    drop(input);
    if !worker.wait()?.success() {
        return Err(io::Error::other("worker failed"));
    }
    Ok(())
}

#[test]
#[ignore = "requires lake build profileDecision"]
fn server_recovers_between_requests() {
    let checker = Path::new(env!("CARGO_MANIFEST_DIR")).join("../.lake/build/bin/profileDecision");
    let mut server = Server::new(&checker).unwrap();
    let req = fixtures()
        .into_iter()
        .find(|f| f.name == "Fools mate")
        .unwrap()
        .request;
    let mut proof = serde_json::json!({
        "args":[req.fen,req.depth.to_string(),"mate","attack",req.candidate],
        "rows":[["d8h4"]]
    });
    server.exchange(&proof, "0").unwrap();
    proof["rows"] = serde_json::json!([]);
    server.exchange(&proof, "1").unwrap();
    proof["rows"] = Value::Null;
    server.exchange(&proof, "2").unwrap();
    proof["rows"] = serde_json::json!([["d8h4"]]);
    server.exchange(&proof, "0").unwrap();
    server.close().unwrap();
}
