# Endgame proofs

Each library studies a material pattern on the ordinary 8×8 board. The letters list White's pieces first. **KPK** means White king and pawn against Black king. The knight and bishop results also apply with colors reversed. Each library has a public Lean import and a matching regression suite.

| Import | Starting point and guarantee | Proof and examples |
| --- | --- | --- |
| `ChessKingRookKing` | From every admitted White-to-move KRK board, a fixed strategy forces mate against every legal defense. White may start with the rook under attack. | [Strategy explained](../KRK.md) · [Winning theorem](ChessKingRookKing/WinningStrategy.lean) · [Tests](ChessKingRookKingTests/) |
| `ChessKingKnightKing` | With two kings and at most one knight, neither player can reach checkmate through any finite legal continuation, even with cooperation. | [No-mate theorem](ChessKingKnightKing/NoMate.lean) · [Last-pawn capture and near miss](ChessKingKnightKingTests/NoMate.lean) |
| `ChessKingBishopKing` | The same no-mate guarantee holds with at most one bishop. A checking bishop needs a clear diagonal, and the defending king always has a legal escape. | [No-mate theorem](ChessKingBishopKing/NoMate.lean) · [Capture and near miss](ChessKingBishopKingTests/NoMate.lean) |
| `ChessKingPawnKing` | White can win by promoting straight to a rook on any file when the promotion mates or leaves Black a legal move without a legal capture of the rook. This covers pawns ready to promote. | [Promotion theorem](ChessKingPawnKing/RookPromotion.lean) · [Winning and drawing examples](ChessKingPawnKingTests/RookPromotion.lean) |

## How one ending leads into another

Put White's king on c7 and pawn on b7, with Black's king on a7 and White to move. After **b8=R**, White's king guards b8. Black still has a move, such as **…Ka6**. Whatever legal reply Black chooses, White gets a turn in a winning KRK position. The KPK theorem starts before the promotion and proves that this strategy forces mate. Moving White's king to c6 lets Black play **…Kxb8** instead. [Promotion examples](ChessKingPawnKingTests/RookPromotion.lean)

The turn matters when using these proofs backward. The main rook theorem starts on White's turn, while a White promotion or capture hands the move to Black. The conversion lemma checks that every legal Black reply reaches the rook theorem's starting domain. Stalemate has to be excluded explicitly because a safe rook alone does not guarantee a win. The same handoff also works one move earlier in a four-piece rook-versus-pawn example with three different defenses. [Conversion lemma](ChessKingRookKing/Conversion.lean) · [Four-piece predecessor](ChessKingRookKing/RookPawnPredecessor.lean)

## Scope and verification

These statements use board-level legal moves. The rook and pawn results establish eventual mate without promising a shortest line or a global move bound. Their endgame models assume empty castling rights. History-dependent draws and optional claims belong to the game-state library. [Board strategy semantics](../Chess/Strategy.lean) · [KRK starting conditions](ChessKingRookKing/StartGeometry.lean) · [Game-state rules](../Chess/GameState.lean)

From the repository root, run `lake build`, `lake lint`, and `lake test`. To check only the new promotion examples, run `lake build +ChessKingPawnKingTests.RookPromotion`. The test modules include guarded axiom reports for the main results.
