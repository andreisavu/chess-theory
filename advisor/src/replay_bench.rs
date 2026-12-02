//! Measure when a checked candidate verdict becomes available to a caller.
use super::fixtures;
use serde_json::Value;
use std::io::{self, BufRead, BufReader, Write};
use std::path::Path;
use std::process::{Command, Stdio};
use std::time::{Duration, Instant};

pub(super) fn run() -> io::Result<()> {
    let manifest: Value = serde_json::from_str(include_str!("../fixtures.json"))?;
    let mut worker = Command::new(std::env::current_exe()?)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()?;
    let mut input = worker.stdin.take().unwrap();
    let mut output = BufReader::new(worker.stdout.take().unwrap());
    let checker = Path::new(env!("CARGO_MANIFEST_DIR")).join("../.lake/build/bin/profileDecision");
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
                let outcome = if proof["status"] == "complete" {
                    let goal = if fixture.status == "allows_mate" {
                        &Value::Null
                    } else {
                        &request["goal"]
                    };
                    let objective = goal["material"]["threshold"]
                        .as_i64()
                        .map(|v| v.to_string())
                        .unwrap_or_else(|| "mate".into());
                    let mut cmd = Command::new(&checker);
                    cmd.args([
                        &fixture.request.fen,
                        &fixture.request.depth.to_string(),
                        &objective,
                    ]);
                    if let Some(offer) = &fixture.request.offer {
                        cmd.args(["offer", offer]);
                    }
                    if kind == "attack" {
                        cmd.arg("attack");
                    }
                    let mut check = cmd
                        .arg(&fixture.request.candidate)
                        .stdin(Stdio::piped())
                        .stdout(Stdio::null())
                        .spawn()?;
                    serde_json::to_writer(check.stdin.take().unwrap(), &proof["rows"])?;
                    if !check.wait()?.success() {
                        return Err(io::Error::other(format!(
                            "rejected witness for {}",
                            fixture.name
                        )));
                    }
                    if start.elapsed() <= Duration::from_millis(budget) {
                        "verified"
                    } else {
                        "late"
                    }
                } else {
                    "unknown"
                };
                println!(
                    "{budget},{},{trial},{outcome},{},{}",
                    fixture.name,
                    worker_time.as_micros(),
                    start.elapsed().as_micros()
                );
            }
        }
    }
    drop(input);
    if !worker.wait()?.success() {
        return Err(io::Error::other("worker failed"));
    }
    Ok(())
}
