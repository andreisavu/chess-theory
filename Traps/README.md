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
