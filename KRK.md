# How a king and rook force checkmate

White has a king and a rook. Black has a lone king. It is White’s turn. From every starting board admitted by this library, White can follow the same set of rules and eventually give checkmate, whatever legal moves Black chooses. Lean checks both the rules that pick White’s moves and the proof that they win. [Winning theorem](Endgames/ChessKingRookKing/WinningStrategy.lean)

## A mate you can see

White’s king is on **a3**, its rook on **h4**, and Black’s king on **b1**. Uppercase pieces are White.

```text
8  . . . . . . . .
7  . . . . . . . .
6  . . . . . . . .
5  . . . . . . . .
4  . . . . . . . R
3  K . . . . . . .
2  . . . . . . . .
1  . k . . . . . .
   a b c d e f g h
```

1. **Rc4.** The rook cuts off the c-file. White’s king covers a2 and b2. From b1, Black has exactly one legal move left.
2. **…Ka1.** Leaving a1 open mattered. Trapping Black with no legal move and no check would have been stalemate.
3. **Rc1#.** Now the rook gives check along the first rank. It covers b1, and White’s king still covers both exits on the second rank.

The quiet first move is the interesting one. White already has a way to bring the rook closer to its king, but the strategy looks for a forced finish first. This example runs the actual move selector, checks Black’s sole reply, and checks the final board status. [Executable example](Endgames/ChessKingRookKingTests/WinningStrategy.lean) · [Mate-in-two rule](Endgames/ChessKingRookKing/ReadyToMate.lean)

## What if Black has choices?

A rook can fence the black king into a rectangle. When White can safely move a boundary inward, it **squeezes** the room. When the rook needs support, White can use a king move to approach the box or wait for a better alignment. Each nonmating move must leave Black a playable position. The proof follows every legal reply, including moves that attack the rook. [Rook barrier](Endgames/ChessKingRookKing/Barrier.lean) · [Squeeze through every reply](Endgames/ChessKingRookKing/SqueezeReply.lean) · [Rook capture and stalemate examples](Endgames/ChessKingRookKingTests/Squeeze.lean)

Why can’t Black shuffle forever? Lean assigns a whole-number score to each board. A smaller room comes first. Within the same room, White scores better by bringing its king closer to the corner of the box next to the rook. Lower is better. In one checked line the score goes **93 → 92 → 93 → 91**. After two rounds White is back at its starting score. After three it is ahead. A *round* here is one White move and Black’s reply. [Score definition](Endgames/ChessKingRookKing/ProgressRank.lean) · [The three-round example](Endgames/ChessKingRookKingTests/ThreeRoundRank.lean)

Lean proves that **every three consecutive rounds of squeezing or king maneuvers that start in large rooms lower the score**. A nonnegative whole number can fall only finitely many times. If one of those rounds reaches a sufficiently small room, a separate proof gives mate within **five more White moves**. That is a bound from the small-room checkpoint. The overall theorem promises eventual mate without specifying a global move count or a shortest line. [Three-round decrease](Endgames/ChessKingRookKing/ThreeRoundRank.lean) · [Small-room finish](Endgames/ChessKingRookKing/BasicSmallRoom.lean) · [Induction to mate](Endgames/ChessKingRookKing/BasicMate.lean)

## What if the rook starts in trouble?

White can bring the rook “home,” onto a file or rank next to its king, or escape to a new edge. Recovery itself has to end. Two home rounds in a row reach the proven winning phase. Two escapes in a row are impossible. To keep alternating, White would have to escape, come home, and escape again. Lean rules this out by showing that a higher-priority move was available on the home turn or after Black’s reply. A mating setup like **Rc4** above is one of those moves. [Two home rounds](Endgames/ChessKingRookKing/RecoveryRound.lean) · [After an escape](Endgames/ChessKingRookKing/EscapeContinuation.lean) · [Final recovery proof](Endgames/ChessKingRookKing/WinningStrategy.lean)

The proof uses finite checks of board geometry and short sequences of moves. Induction turns those local facts into a guarantee for a game of any length. The strategy follows the Bratko-style KRK strategy studied by Marić, Janičić, and Maliković. [Three-round geometry check](Endgames/ChessKingRookKing/KingBlockCheck.lean) · [Published Isabelle/HOL and Z3 proof](https://poincare.matf.bg.ac.rs/~janicic/papers/2015-cade-krk.pdf)

## Exactly which boards?

The board is 8×8, with exactly these three pieces on distinct squares, separated kings, and White to move. Black is not already in check. There are no castling rights or en passant target, and the move counters satisfy the local validator. The theorem takes the board as given. Repetition history, optional draw claims, and automatic game endings belong to the separate game-state model. For example, a game already drawn by repetition cannot be continued just because its board position admits a mating strategy. [Starting domain](Endgames/ChessKingRookKing/StartGeometry.lean) · [Board-level forced mate](Chess/Strategy.lean) · [Game-state rules](Chess/GameState.lean)

## One move before the pawn comes off

Give White a king on c7 and a rook on h2. Give Black a king on a8 and a pawn on h7, with Black to move. The white king covers b6, b7 and b8. Black has exactly three moves. After **…Ka7**, White plays **Rxh7**. After **…h6**, White plays **Rxh6**. After **…h5**, White plays **Rxh5**. Each capture leaves Black a legal move and the rook out of reach. From there the KRK strategy finishes against every defense. [Four-piece theorem](Endgames/ChessKingRookKing/RookPawnPredecessor.lean) · [Strategy handoff](Endgames/ChessKingRookKing/Conversion.lean)

Move the black king to g6 and the last line changes: **…h5 Rxh5 Kxh5** leaves just the kings. A rook capture that wins in the first position gives away the rook in the second. [Regression examples](Endgames/ChessKingRookKingTests/RookPawnPredecessor.lean)

## Using the theorem in Lean

```lean
import ChessKingRookKing
open Chess

example {p : Position} (start : KRK.Start p) (fallback : Position → Move) :
    ForcesMate .white (KRK.strategy fallback) p :=
  start.forcesMate fallback
```

The selector accepts a fallback to make it callable on arbitrary boards. On an admitted KRK board the strategy always finds its own move, so the theorem works for any fallback. Run `lake test` to check the examples and guarded axiom report, and `lake build` to build the repository. [Strategy coverage](Endgames/ChessKingRookKing/StrategyStep.lean) · [Axiom guard](Endgames/ChessKingRookKingTests/WinningStrategy.lean)
