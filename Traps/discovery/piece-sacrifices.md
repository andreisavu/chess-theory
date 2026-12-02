# Opening piece sacrifices with a material payoff

The screen covers captures through move 15 in August 2026 Lichess blitz games with both players rated at least 2500. Acceptance must take a knight, bishop, rook or queen, cost the setter at least two net points across the offer and capture, and leave the setter materially behind. The underlying unit values are 1/3/3/5/9. The filter includes offers of a piece on a different square from the setter’s last move.

In the first 6,000 games, an unrestricted scan of qualifying accepted offers returned five exact three-ply forks. In the first 20,000 games (including the first sample), 83,507 distinct opening capture decisions yielded 575 played lines with a delayed material return. Rechecking those 575 yielded 19 exact forks, with one overlap between the searches. The 23 distinct forks comprise 11 bishop captures, six knight captures, four queen captures and two rook captures. These are counts before screening out routine exchanges or poor declines. A move qualifies as an exact fork when Lean verifies first entry into the live material layer at three plies, at least a two-point swing and a positive balance through every immediate reply. A recorded alternative avoids both the material and mate horizons. The five highlighted positions also have Sunfish depth profiles and separate 100,000-node Stockfish 19 estimates for accepting and the best non-accepting move. Engine scores below are from the defender’s perspective.

| Offer | Played continuation | Why the position is interesting |
|---|---|---|
| [French, 13...Re8](https://lichess.org/Cat4j8nu/26) | 14.Bxd6 Nd2+ 15.Ka1 Nxf3 16.gxf3 | The bishop on f4 guarded d2. Taking Black’s d6-bishop abandons that square. The knight then checks the king and attacks the queen on f3. Black goes from −3 to +3 in the game. Lean guarantees at least +2. Stockfish scored the capture −645 cp and 14.Ng3 −14 cp. Unprompted Sunfish took the bishop at every nominal depth from one through four. |
| [Zukertort, 11...Qb6](https://lichess.org/8ST7Kd1f/22) | 12.Nxb4 Qxf2+ 13.Kd1 Nxd2 14.Nxd2 | Black is six points down after surrendering the b4-bishop. The check on f2 gives White exactly one legal response. The e4-knight takes White’s queen on d2. Black remains a pawn ahead after the recapture. Stockfish scored the bait −165 cp and 12.Qd4 +8 cp. |
| [Catalan setup, 7.Nxc6](https://lichess.org/nfJIfcCa/13) | 7...Nxc6 8.Bxc6+ Bd7 9.Bxa8 Qxa8 | The first knight removes a pawn. Black’s recapturing knight gives White’s g2-bishop a checking capture on the long diagonal. All four legal answers to the check allow Bxa8. White is two points ahead after the bishop itself is taken. The harder choice is at move seven. Unprompted Sunfish took at depths one and two, then played 7...Qc7 at depths three and four. Stockfish scored the bait −139 cp and the decline −46 cp. |
| [Sicilian, 13...Rd8](https://lichess.org/UuKt9s4V/26) | 14.Qxd8+ Bxd8 15.e5 Be7 | White takes a whole rook with check. The bishop on f6 takes the queen, and if White continues 15.Rxd8+, Black’s queen on a5 recaptures on d8. The game leaves Black three points ahead. White could keep the queen with 14.Qa3 (−80 cp, versus −639 cp for the capture). The queen falls on Black’s first reply, and the exact three-ply result concerns consolidation. |
| [Kádas, 14.Nxe6](https://lichess.org/n17HDHS8/27) | 14...Qxb5 15.Nxd8+ Kxd8 16.Nxb5 | White ignores the attack on the queen. One knight takes the d8-rook with discovered check and the other takes the queen on b5. White goes from −8 to +3 in the game. A good bluff to recognize: 14...d2+ gave Black +589 cp, versus −630 cp for accepting. |

## Longer delays after acceptance

In the [French Advance](https://lichess.org/jg7PertF/27), White plays **14.Ne4** while Black’s d4-pawn attacks the bishop on e3. After **14...dxe3** White is four points down. **15.Nd6+ Kd8 16.Nxf7+ Kc7 17.Nxh8** puts White two points ahead. The first check captures nothing. The second takes one pawn. The rook finally falls on the third white turn. Lean verified a consolidated lead of at least one within five plies against all defenses and rejected a one-ply payoff. At 100,000 nodes Stockfish preferred accepting (−16 cp) to the best decline (14...Nf5, −99 cp), so material alone gives an incomplete judgment of the offer.

In the [English Opening](https://lichess.org/Rvl6vSIW/25), **13.Nxf7 Kxf7 14.Qxg6+ Kf8 15.Qg7+ Ke8 16.Qxh8+** takes the rook only after two intervening checks. White goes from −2 to +4. Lean verified at least +2 within five plies and rejected a one-ply payoff. Black’s best tested decline already evaluated as losing. These two longer certificates establish upper bounds after acceptance. Their minimum depth and same-horizon escapes have not been established.

## Replay

The [findings file](piece-sacrifices.json) includes the opening prefixes, all 23 exact forks, the tested strategies for both longer examples, and the five selected recognition profiles. The long-strategy checker uses the listed square moves as attacking candidates and enumerates every defense. A failed candidate set is inconclusive. Run the Python commands in the project’s python-chess environment with Stockfish on the path.

```sh
lake build checkTrapFork checkSacrifice
python Traps/discovery/sacrifices.py games.pgn early.json --games 6000
python Traps/discovery/sacrifices.py games.pgn played.json --games 20000 --played
python Traps/discovery/sacrifices.py played.json verified.json --recheck-played
lake exe checkSacrifice 'e4 e6 d4 d5 e5 c5 c3 Nc6 Nf3 Qb6 Bd3 cxd4 O-O dxc3 Nxc3 Bd7 Re1 Nge7 h4 a6 h5 Nd4 Be3 Nxf3+ Qxf3 d4' Ne4 dxe3 5 2 d6f7 e4d6 e5d6 f7h8
```
