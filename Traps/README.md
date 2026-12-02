# Trap research

Start at the reply that takes the bait. Ask what the attacker can force from that point, how long the defender can delay it, and when the consequence becomes apparent. Record which replies avoid the punishment and whether the escape is unique. [Lean model](ChessTraps/Material.lean)

**Forcing depth** is the least number of plies after the bait in which the attacker can secure the specified outcome against every defense. For material, measure the swing from before the offer and state the additional consolidation window. An exact depth of (d) requires a forcing strategy within (d) plies and a defense that avoids the secured outcome through (d-1).

**Concealment** depends on what the defender can see when choosing a reply. A long sequence of checks can be easy to recognize, while a short tactic can hinge on an unexpected quiet move or sacrifice. For a specified evaluator and search procedure, record the first tested depth at which the escape outranks the bait. Report the tested range and any later reversals. Human difficulty requires evidence about players.

In the Elephant Trap, White's pawn grab allows Black to secure a three-point swing in two to seven plies with one additional ply of consolidation. White can escape the same bounded punishment with `6.e3`. The apparent pin makes the pawn grab attractive, and the intervening check explains why taking Black's queen fails. The certificate establishes the forcing bounds and the escape. Exact depth and evaluator-based concealment remain open. [Elephant Trap certificate](ChessTrapsTests/Elephant.lean)

## Opening trap atlas

[Explore the boards](discovery/index.html) · [Verified findings](discovery/findings.json) · [Lean fork checker](ChessTraps/Fork.lean)

The atlas searches forward from legal opening histories to build a set of reachable positions. At each decision it tries every legal offer and every capturing reply. For mate in two, it nominates checking first moves and tests every defense. It also detects immediate mates. A second search chooses a sibling that avoids the same horizon, allowing quiet attacking moves when checking the escape.

The Lean checker replays the prefix, offer and both replies. It evaluates the unrestricted retrograde layers for the goal on the two children. First entry at depth three means that one attacking move, one defense and one more attacking move suffice against every defense, and a shorter budget fails. The escape stays outside that same layer. The checker takes any Boolean board objective. The discovery front end currently searches for mate.

The 24 hand-selected opening lines yield 150 distinct positions when indexed by full FEN. The search nominated 78 forks in 21 positions. The gallery keeps one verified fork per position, preferring delayed mate, then captures on the offer square, then higher captured value. Positions with related move orders can share a motif. These counts describe this corpus and search filter. An escape can still lose later, or lose material immediately.

To reproduce, build the Lean executable and run the Python front end with python-chess 1.999. Run from the repository root.

```sh
lake build checkTrapFork
python3 -m venv /tmp/trap-atlas
/tmp/trap-atlas/bin/pip install python-chess==1.999
/tmp/trap-atlas/bin/python Traps/discovery/find.py --output Traps/discovery/findings.json
/tmp/trap-atlas/bin/python Traps/discovery/gallery.py Traps/discovery/findings.json Traps/discovery/replays.js
/tmp/trap-atlas/bin/python Traps/discovery/trace.py --mate 'Qe6#'
```

Open the gallery HTML directly. The outcome lookup also accepts an exact terminal FEN, including clocks. It returns histories from the indexed findings. Multiple histories can reach the same decision or finish. Each returned line is one legal replay. The universal guarantee after the bait comes from the layer check.

To mine just one position, pass a space-separated SAN prefix with `--prefix`, or supply a FEN. A FEN starts a local fragment and makes no claim about its earlier history. For example, the following move-13 fragment yields `13.Bf4 exf4 14.Ba6+ Kc7 15.Qb7#`. Black can avoid that mate horizon with `13...Bxb3`.

```sh
/tmp/trap-atlas/bin/python Traps/discovery/find.py \
  --fen '2kr3r/p2nqppp/4bn2/1B2p1B1/4P3/1QN5/PPP2PPP/2KR3R w - - 0 13' \
  --output /tmp/fragment-forks.json
```

## Concealed material gains in the opening

[Strong-player examples and recognition profiles](discovery/rapid-material.md) · [Discovery](discovery/material.py) · [Live material checkpoint](ChessTraps/OpeningMaterial.lean)

The material search compares the capture with a legal alternative on three measures.

- **Immediate appeal.** Counting pawns as 1, minor pieces as 3, rooks as 5 and queens as 9, the capture leaves the defender with a better material balance than the escape does.
- **Forced cost.** From the position after the capture, the setter must be able to force a positive lead and a swing of at least two material points from before the offer. The first sufficient horizon must be exactly three plies. At the checkpoint the defender moves next. Every legal reply must leave the board playable and preserve the threshold. Lean also checks that the escape avoids the same objective for three plies and neither the bait nor the escape allows forced mate within that horizon. Longer-term compensation and later liquidation remain open.
- **Recognition.** For the defender, record Stockfish’s unrestricted best move and its separate evaluations of the bait and escape at 100, 1,000 and 10,000 nodes. Each search starts a fresh engine game, using one thread and 16 MiB hash. A change from preferring bait to preferring escape measures concealment for this observer. An actual capture by a highly rated opponent supplies a different observation about practical play.

The seeded scan considers the recorded opening offers and up to three engine suggestions per position. The PGN scan instead takes offers and captures played in standard-start games with both listed ratings at least 2500, through Black’s fifteenth move. It deduplicates by before-offer FEN, offer and bait. The attack nominator tries captures and checks, then checks every legal defense for a consolidating move. The Lean verifier allows all legal attacking moves. The tool keeps the first verified capture per offer in seeded mode and one verified escape per capture. The returned escape can still lose over a longer horizon.

The practical shortlist requires the 10,000-node escape to score at least −100 centipawns for the defender and at least 100 centipawns above the bait. These screening thresholds are configurable in the report code. A forcing material line can carry substantial compensation. Use the shortlist to pick exercises with a credible alternative.

The rapid report uses the first 1,000 games of the August 2026 Lichess 2500+ rapid extract. Its denominator counts distinct observed capture decisions. It does not estimate the probability of taking any individual bait.

```sh
lake build checkTrapFork
python Traps/discovery/material.py --engine stockfish --output seeded-material.json
python Traps/discovery/material.py --engine stockfish --pgn games.pgn --games 1000 --output rapid.json
python Traps/discovery/sunfish_depth.py /path/to/sunfish.py rapid.json sunfish.json
python Traps/discovery/material_report.py rapid.json sunfish.json rapid.md
```

Use the python-chess environment described above. A single fork can also be checked directly by adding a positive material gain after the depth in the checker invocation.

```sh
lake exe checkTrapFork start 'e4 e5 Nf3 Nc6 Bc4 Bc5 c3' Nf6 Nxe5 d4 3 2
```

### What changes when the defender calculates one more move?

[Sunfish observer](discovery/sunfish_depth.py) · [Blind calculation drill](discovery/calculation_drill.py)

Each depth counts **plies after the candidate reply**. At depth zero the defender compares the two resulting boards immediately. Two plies give each side one further move. Four plies give each side two. The strict observer uses Sunfish’s opening piece-square evaluation at the leaves and minimax over legal chess moves. Alpha-beta pruning preserves that fixed-horizon result. A second observer runs native Sunfish to each completed nominal depth, which permits quiescence search beyond the horizon. Native results are score brackets from Sunfish’s convergence criterion. Overlap leaves the preference unresolved. Both pairwise comparisons assume the defender has already considered the bait and escape. A third run gives native Sunfish the decision board and records its free choice at depths 1–4 from that board. Each distinct choice is scored against the Lean material objective.

To reproduce the profiles, use upstream Sunfish at revision `e396948acbd80cdcbad3dccfb07e878fba9df8f4`. The results include the engine file digest. To measure an actual person, use the blind drill. It presents the position without naming either reply, asks for a free move, then asks for the anticipated line after the capture. Lean scores any legal choice against the bounded objective. The log records the assigned horizon, elapsed decision time and volunteered line. The assigned horizon is an instruction to the player. Actual mental search depth is unobserved. For a comparison across horizons, assign unseen positions to players before revealing solutions.

```sh
python Traps/discovery/sunfish_depth.py /path/to/sunfish.py rapid.json sunfish.json
python Traps/discovery/calculation_drill.py --practical --moves 2 --count 1 --log trials.jsonl
```

[Opening piece-sacrifice screen and replayable examples](discovery/piece-sacrifices.md)
