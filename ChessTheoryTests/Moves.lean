import ChessTheory

/-! Attack detection and legal moves. -/
namespace ChessTheory.Tests

private def sq (s : String) : Square := (Square.fromAlgebraic s).getD ⟨0, 0⟩

#guard !Position.initial.board.attacked .white (sq "h6")
#guard Position.initial.board.attacked .white (sq "c3")
#guard Position.initial.legalMoves.length == 20

#guard (Position.initial.legalMoves.map (fun (_, p) => p.legalMoves.length)).sum == 400

private def kingless : Position :=
  { board := Board.empty.place (sq "a1") (some ⟨.white, .rook⟩) }

#guard !(kingless.play ⟨sq "a1", sq "a2", none⟩).isOk
#guard kingless.legalMoves.isEmpty
#guard kingless.status == .invalid

end ChessTheory.Tests

/-- info: 'ChessTheory.Position.play_preserves_localConsistency' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ChessTheory.Position.play_preserves_localConsistency

/-- info: 'ChessTheory.Position.mem_legalMoves_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ChessTheory.Position.mem_legalMoves_iff
