# Opening captures with a forced material cost

6 of 4,821 distinct sampled decisions passed the material checker. Every capture in this report was played in the cited game.

Given the decision board alone, native Sunfish selected a verified defense in 4, 4, 4, 5 of 6 cases at nominal depths 1, 2, 3 and 4, respectively. A defense can be any legal move that avoids both bounded punishments.

Stockfish 19 scores are from the defender’s perspective in centipawns or mate distance. They screen for compensation. The depth experiment below uses Sunfish.

## Practical shortlist

At 10,000 Stockfish nodes, require the recorded escape to score at least −100 cp for the defender and improve on the capture by at least 100 cp. These cutoffs prioritize roughly playable alternatives and filter materially losing captures with positional compensation.

- Queen's Gambit Declined: Tartakower Defense · Bc4 / Bxc4 (escape Nc6)

## Calculation horizon

Each cell is the strict Sunfish score for the escape minus the score for the bait, from the defender’s perspective. Positive values favor the escape. Plies are counted after the defender’s candidate move.

| Offer / capture | Static | 1 ply | 2 plies | 3 plies | 4 plies |
|---|---:|---:|---:|---:|---:|
| b4 / Ncxe4 | -114 | -85 | -104 | +48 | +190 |
| Bc4 / Bxc4 | -308 | +235 | +120 | -127 | +241 |
| exd5 / Nxd5 | -123 | -107 | -179 | -106 | +120 |
| exd6+ / Kxd6 | -137 | -137 | +8 | -14 | +284 |
| Bxc6+ / bxc6 | -293 | -293 | -119 | -659 | +12 |
| cxd5 / Bxg4 | -110 | -98 | -98 | +102 | +194 |

## King's Indian Defense: Petrosian Variation, Stein Defense

**14. b4 Ncxe4** allows White to force a live material balance of at least **+2**. Before the offer White stood at +0, and immediately after the capture at -1. The escape is **14. b4 g5**.

Opening prefix: `d4 Nf6 c4 g6 Nc3 Bg7 e4 d6 Be2 O-O Nf3 e5 d5 a5 Bg5 h6 Bh4 Na6 Nd2 Qe8 a3 Bd7 b3 Nc5 O-O a4`.

Played continuation: `14...Ncxe4 15. Ndxe4 Nxe4 16. Nxe4 f5`. Ratings (White / Black): 2535 / 2658. [Game](https://lichess.org/4w3S693v)

One forcing continuation is `14. b4 Ncxe4 15. Ncxe4 Nxe4 16. Nxe4`. The witness covers 32 legal replies to Ncxe4.

| Nodes | Bait | Escape | Unrestricted best |
|---:|---:|---:|---|
| 100 | -248 | -97 | g5 |
| 1,000 | -114 | -178 | g5 |
| 10,000 | -48 | -145 | Ncxe4 |

Given the board alone, Sunfish chose g5 (escapes), g5 (escapes), g5 (escapes), Na6 (escapes) at nominal depths 1–4 from the decision.

Native Sunfish preference at nominal depths 1–4: escape, escape, escape, escape.

## Queen's Gambit Declined: Tartakower Defense

**14. Bc4 Bxc4** allows White to force a live material balance of at least **+1**. Before the offer White stood at -2, and immediately after the capture at -5. The escape is **14. Bc4 Nc6**.

Opening prefix: `d4 Nf6 Nf3 e6 c4 d5 Nc3 Be7 Bg5 h6 Bh4 O-O e3 b6 Qc2 Bb7 Bxf6 Bxf6 cxd5 exd5 O-O-O c5 dxc5 bxc5 Nxd5 Bxd5`.

Played continuation: `14...Bxc4 15. Rxd8 Rxd8 16. Qxc4 Nc6`. Ratings (White / Black): 2515 / 2563. [Game](https://lichess.org/cJM3vpVn)

One forcing continuation is `14. Bc4 Bxc4 15. Rxd8 Rxd8 16. Qxc4`. The witness covers 28 legal replies to Rxd8.

| Nodes | Bait | Escape | Unrestricted best |
|---:|---:|---:|---|
| 100 | -427 | -110 | Bxf3 |
| 1,000 | -418 | -34 | Bd4 |
| 10,000 | -174 | -8 | Nc6 |

Given the board alone, Sunfish chose Bxb2+ (escapes), Bxb2+ (escapes), Bxb2+ (escapes), Bxb2+ (escapes) at nominal depths 1–4 from the decision.

Native Sunfish preference at nominal depths 1–4: escape, escape, escape, escape.

## Sicilian Defense: Closed

**7...exd5 8. Nxd5** allows Black to force a live material balance of at least **+1**. Before the offer Black stood at -1, and immediately after the capture at -1. The escape is **7...exd5 8. Bg5**.

Opening prefix: `e4 c5 Nc3 e6 Bc4 Nc6 d3 Nf6 Be3 a6 a4 d5 exd5`.

Played continuation: `8. Nxd5 Nxd5 9. Qf3 Be6 10. Nh3`. Ratings (White / Black): 2524 / 2539. [Game](https://lichess.org/mOTgc9bJ)

One forcing continuation is `7...exd5 8. Nxd5 Nxd5 9. Bxd5 Qxd5`. The witness covers 40 legal replies to Nxd5.

| Nodes | Bait | Escape | Unrestricted best |
|---:|---:|---:|---|
| 100 | -595 | -713 | Ba2 |
| 1,000 | -706 | -702 | Ba2 |
| 10,000 | -714 | -675 | Bb3 |

Given the board alone, Sunfish chose Bb3 (escapes), Bb3 (escapes), Bb3 (escapes), Bb3 (escapes) at nominal depths 1–4 from the decision.

Native Sunfish preference at nominal depths 1–4: bait, bait, bait, bait.

## King's Gambit Accepted: Lolli Gambit

**14. exd6+ Kxd6** allows White to force a live material balance of at least **+6**. Before the offer White stood at +4, and immediately after the capture at +4. The escape is **14. exd6+ Kd7**.

Opening prefix: `e4 e5 f4 exf4 Nf3 g5 Bc4 g4 Bxf7+ Kxf7 O-O gxf3 Qxf3 Qf6 d4 Qxd4+ Be3 Qxe3+ Qxe3 Bd6 e5 Bb4 Rxf4+ Ke7 Rxb4 d6`.

Played continuation: `14...Kxd6 15. Rd4+ Kc6 16. Qc3+ Kb6`. Ratings (White / Black): 2724 / 2522. [Game](https://lichess.org/vh7cZfPu)

One forcing continuation is `14. exd6+ Kxd6 15. Qd4+ Ke7 16. Qxh8`. The witness covers 3 legal replies to Qd4+.

| Nodes | Bait | Escape | Unrestricted best |
|---:|---:|---:|---|
| 100 | -1068 | -898 | Kd7 |
| 1,000 | -1082 | -1078 | Kf7 |
| 10,000 | #-4 | -1031 | Kd8 |

Given the board alone, Sunfish chose Kxd6 (allows gain or mate), Kxd6 (allows gain or mate), Kxd6 (allows gain or mate), Kd7 (escapes) at nominal depths 1–4 from the decision.

Native Sunfish preference at nominal depths 1–4: bait, bait, escape, escape.

## Caro-Kann Defense: Accelerated Panov Attack, Modern Variation

**9. Bxc6+ bxc6** allows White to force a live material balance of at least **+1**. Before the offer White stood at -3, and immediately after the capture at -3. The escape is **9. Bxc6+ Bd7**.

Opening prefix: `e4 c6 c4 d5 cxd5 cxd5 exd5 Nf6 Nc3 Nxd5 Nf3 Nc6 Bb5 Bg4 Qa4 Nxc3`.

Played continuation: `9...bxc6 10. Qxc6+ Bd7 11. Qxc3 Bb5`. Ratings (White / Black): 2537 / 2527. [Game](https://lichess.org/2zEoj1iD)

One forcing continuation is `9. Bxc6+ bxc6 10. Qxc6+ Qd7 11. Qxa8+`. The witness covers 2 legal replies to Qxc6+.

| Nodes | Bait | Escape | Unrestricted best |
|---:|---:|---:|---|
| 100 | -56 | -770 | bxc6 |
| 1,000 | -46 | -752 | bxc6 |
| 10,000 | -71 | -730 | bxc6 |

Given the board alone, Sunfish chose bxc6 (allows gain or mate), bxc6 (allows gain or mate), bxc6 (allows gain or mate), bxc6 (allows gain or mate) at nominal depths 1–4 from the decision.

Native Sunfish preference at nominal depths 1–4: bait, bait, bait, bait.

## King's Indian Defense: Karpov System

**14. cxd5 Bxg4** allows White to force a live material balance of at least **+1**. Before the offer White stood at -1, and immediately after the capture at -1. The escape is **14. cxd5 Bd7**.

Opening prefix: `d4 Nf6 c4 g6 Nc3 Bg7 e4 d6 h3 O-O Be3 e5 d5 Nbd7 g4 Nc5 f3 a5 Nge2 a4 Ng3 c6 h4 Qa5 Qd2 cxd5`.

Played continuation: `14...Bxg4 15. fxg4 Nxg4 16. Bg1 Bh6`. Ratings (White / Black): 2510 / 2574. [Game](https://lichess.org/1auw28Xn)

One forcing continuation is `14. cxd5 Bxg4 15. fxg4 Qxc3 16. Qxc3`. The witness covers 39 legal replies to fxg4.

| Nodes | Bait | Escape | Unrestricted best |
|---:|---:|---:|---|
| 100 | -155 | -151 | Bd7 |
| 1,000 | -92 | -103 | a3 |
| 10,000 | -94 | -73 | Bd7 |

Given the board alone, Sunfish chose Re8 (escapes), Re8 (escapes), a3 (escapes), a3 (escapes) at nominal depths 1–4 from the decision.

Native Sunfish preference at nominal depths 1–4: escape, escape, escape, escape.
