# Board-only trap advisor

This first M0/M1 slice assesses one proposed move and searches legal alternatives if that move allows the opponent’s objective. It runs as a persistent, single-threaded Rust process. Send one JSON object per line on stdin and read one flushed response per line. LittlePly can keep the process warm. There is no socket listener or live move-selection integration.

```sh
cargo run --release --locked --manifest-path advisor/Cargo.toml
```

```json
{"fen":"r1b1r1k1/p2n1ppp/2pb4/q2p4/1p1PnB2/3B1Q2/PPP1NPPP/1K1NR2R w - - 4 14","candidate":"f4d6","goal":{"material":{"threshold":2}},"depth":3,"nodes":500000,"millis":250}
```

The French capture Bxd6 allows e4d2 (…Nd2+). The search finds a2a3 as a bounded escape. It checks moves in generator order; positional quality beyond the horizon is open. Supply orthodox FEN and a legal UCI move. Depth is in plies after the candidate (0–32). The attacker is the side opposite the decision maker. A material threshold is an absolute signed material balance for the attacker, using 1/3/3/5/9. At the checkpoint the defender moves next and every legal reply preserves both the balance and a playable board. Set `goal` to `"mate"` for checkmate instead.

`allows_goal` is an exhaustive bounded Rust search result. The first attacking move is a witness to inspect. For a material request the worker also checks opponent mate before reporting `avoids`. A positive material result does not exclude a faster mate. `unknown` means a budget ran out. The worker retains the completed candidate result if time or nodes run out during the alternative search. Node counts include consolidation children. Microsecond timings start at request execution, excluding queueing, JSON decoding and response transport. Limits are cooperative. Invalid requests receive an error and the worker continues. Terminal boards return `terminal`.

## Reference and benchmark

The Lean decision profile has a soundness theorem. Rust uses cozy-chess legal bitboard move generation and short-circuit AND/OR search. The native result is not itself a Lean certificate. Differential tests compare **every legal root move** with the Lean executable for each fixture. The fixture manifest covers the French capture and shorter horizon, a quiet escape, Fool’s Mate, terminal boards, castling rights and en passant availability. The Rust suite also interrupts analysis between the punishment and escape.

```sh
lake build profileDecision
cargo test --release --locked --manifest-path advisor/Cargo.toml
cargo test --release --locked --manifest-path advisor/Cargo.toml -- --ignored
cargo run --release --locked --manifest-path advisor/Cargo.toml -- --bench
```

Initial measurement on an Apple M1 Max with Rust 1.100.0, one thread, release profile: 21 in-process trials of the French Bxd6 request yielded median 347 µs and p95 381 µs. One separate process used 2,867,200 bytes maximum RSS and visited 489 nodes for the candidate, 9,714 including the escape. The standalone Lean oracle enumerated all 39 legal decisions at the same root in 51.86 s wall time. That run profiles every reply, whereas the worker stops once it finds an escape. These timings measure different workloads and should not be used as a backend speedup ratio. The benchmark checks the expected labels before reporting timings.

## Scope

History, draw claims, whole-game safety, push cancellation, proof export and harness final vetting remain future work. A board-only escape is specific to the supplied objective and depth. The underlying FEN reader supports halfmove clocks up to 100. Keep game context and the final decision in the harness. M0 still needs the held-out/stage-stratified corpus and a LittlePly baseline. M1 still needs defensive continuation witnesses and game-aware dispatch.

Set `"witness":true` to request a bounded defensive strategy for an avoiding candidate
or the first avoiding alternative. A complete defense supplies an escape UCI move
and an array of UCI paths starting immediately after that escape. The last move
in each row is the defender's reply. The same strategy avoids both the requested
objective and checkmate through the horizon. Separate profile labels can coexist
with `no_joint_defense` if each objective needs a different reply. The shared
budget can yield `unknown` even after the worker has found an alternative.

To verify a complete defense, pass its rows array as one JSON line on stdin to
`.lake/build/bin/profileDecision FEN DEPTH OBJECTIVE ESCAPE` (quote the FEN).
Use `mate` or a signed material threshold as OBJECTIVE. Lean checks every legal
attacking continuation and accepts only legal nominated replies. Exit codes are
0 for verified, 1 for failed replay and 2 for malformed input. The result is
board-only and applies through the requested ply horizon.

For a dangerous candidate, the same witness request also returns an `attack`
with the proved objective and one row per required attacking choice. Paths start
after the candidate. Replay the rows with
`profileDecision FEN DEPTH OBJECTIVE attack CANDIDATE`.
For a known preceding offer, supply the pre-offer FEN and the optional UCI
request field `offer`. Insert `offer OFFER` after OBJECTIVE in the checker
arguments. Both programs play the offer before identifying the attacking side.
Attack and defense extraction share the original node and time limits.


### Budget for a verified candidate verdict

Build the Lean oracle with `lake build profileDecision`, then run
`cargo run --manifest-path advisor/Cargo.toml --locked --release -- --bench-replay`.
The benchmark sends JSON over stdio to a warm Rust worker and launches the Lean
checker for each candidate certificate. It lets late checks finish to measure
their cost. The timer includes IPC, search, certificate extraction and candidate
replay. Alternative certificates are produced when available but are not replayed
in this measurement.

Apple M1 Max, macOS 26.5.2, release build, five sequential trials per budget and
fixture. Entries in the first three columns count verdicts verified on time out
of five. Medians pool all 15 trials for each fixture. Terminal and illegal
requests do not produce candidate certificates and are excluded.
[Raw measurements](replay-baseline.csv)

| Fixture | 10 ms | 50 ms | 250 ms | Worker round trip, median ms | Through Lean replay, median ms |
|---|---:|---:|---:|---:|---:|
| French bishop capture | 0 | 0 | 5 | 0.99 | 60.1 |
| French shorter horizon | 0 | 0 | 5 | 0.14 | 195.7 |
| French quiet escape | 0 | 0 | 0 | 1.04 | 1324.7 |
| Fools mate | 0 | 5 | 5 | 0.07 | 34.7 |
| castle | 0 | 5 | 5 | 0.07 | 36.0 |
| ep available | 0 | 5 | 5 | 0.07 | 35.0 |


### Persistent Lean replay

Run `profileDecision --serve` with one JSON object per line. Each object has
`args` (the same string array as a single-certificate invocation) and `rows`
(the certificate). The server flushes one integer per request: 0 verifies the
claim, 1 rejects the strategy, and 2 signals invalid input. EOF closes the
process. Each request supplies its own position, objective, horizon and policy.

Run `trap-advisor --bench-paired` to time both checker modes on the same worker
response. The warm checker acknowledges a startup handshake before timing.
Each trial adds its worker round trip and shared setup time to the elapsed
time of just the selected replay. Replay order alternates within each sweep.
The benchmark allows late checks to finish. Five trials per budget per fixture,
Apple M1 Max, macOS 26.5.2. [Paired measurements](paired-replay-baseline.csv)

| Fixture | Fresh median (ms) | Warm median (ms) |
|---|---:|---:|
| French bishop capture | 61.7 | 33.2 |
| French shorter horizon | 204.9 | 177.7 |
| French quiet escape | 1338.8 | 1314.7 |
| Fools mate | 35.9 | 7.4 |
| castle | 36.6 | 8.1 |
| ep available | 35.6 | 7.5 |

| Budget | Fresh on time | Warm on time |
|---|---:|---:|
| 10 ms | 0/30 | 15/30 |
| 50 ms | 15/30 | 20/30 |
| 250 ms | 25/30 | 25/30 |
