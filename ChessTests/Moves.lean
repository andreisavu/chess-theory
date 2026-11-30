import Chess

/-! Attack detection and legal moves. -/
namespace Chess.Tests

#guard !Position.initial.board.attacked .white (square "h6")
#guard Position.initial.board.attacked .white (square "c3")
#guard Position.initial.legalMoves.length == 20

#guard (Position.initial.legalMoves.map (fun (_, p) => p.legalMoves.length)).sum == 400

private def kingless : Position :=
  { board := Board.empty.place (square "a1") (some ⟨.white, .rook⟩) }

#guard !(kingless.play ⟨square "a1", square "a2", none⟩).isOk
#guard kingless.legalMoves.isEmpty
#guard kingless.status == .invalid

end Chess.Tests

/-- info: 'Chess.Position.play_preserves_localConsistency' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Chess.Position.play_preserves_localConsistency

/-- info: 'Chess.Position.mem_legalMoves_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Chess.Position.mem_legalMoves_iff
