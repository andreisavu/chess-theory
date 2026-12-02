import ChessTraps
import Chess

open Chess

private def holdsRook (fen : String) : Bool :=
  (FEN.parse fen).toOption.any (Traps.liveMaterial .white 5)

-- In both positions White is a rook up. On a8 the king can take it.
#guard holdsRook "7k/R7/8/8/8/8/8/2K5 b - - 0 1"
#guard !holdsRook "k7/R7/8/8/8/8/8/2K5 b - - 0 1"
-- The same material on a checkmated board cannot satisfy a live checkpoint.
#guard !holdsRook "k6R/8/1K6/8/8/8/8/8 b - - 0 1"

/-- info: 'Chess.Traps.liveMaterial_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Chess.Traps.liveMaterial_holds
