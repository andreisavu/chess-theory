import ChessTraps
import Chess

open Chess

example (p : Position) (side : Color) (goal : Position → Prop) :
    ForcesWithin side goal 0 p ↔ goal p := Iff.rfl

example (p : Position) (side : Color) (goal : Position → Prop) (n : Nat)
    (terminal : p.status ≠ .playable) :
    ForcesWithin side goal (n + 1) p ↔ goal p := by
  simp [ForcesWithin, terminal]

private def exchangeValue : PieceKind → Int
  | .pawn => 1
  | .knight | .bishop => 3
  | .rook => 5
  | .queen => 9
  | .king => 0

/-- White starts a pawn ahead and aims to finish a rook ahead.
This necessary material condition also counts promotion alternatives. -/
private def reachesFive : Nat → Position → Bool
  | 0, p => p.board.materialBalance .white exchangeValue ≥ 5
  | n + 1, p =>
    p.board.materialBalance .white exchangeValue ≥ 5 ||
    (if p.turn == .white then p.legalMoves.any fun (_, q) => reachesFive n q
     else !p.legalMoves.isEmpty && p.legalMoves.all fun (_, q) => reachesFive n q)

/- White offers the h-pawn. Every evasion of the ensuing rook check
allows White to take the black rook and keep its own through Black's reply. -/
#guard match FEN.parse "7r/3k4/7P/8/8/8/R7/1K6 w - - 0 1" with
  | .error _ => false
  | .ok p =>
    (p.play ⟨square "h6", square "h7", none⟩).toOption.any fun choice =>
      ((choice.play ⟨square "d7", square "e6", none⟩).toOption.any fun q => !reachesFive 3 q) &&
      (choice.play ⟨square "h8", square "h7", none⟩).toOption.any fun bait =>
      !reachesFive 1 bait &&
      (bait.play ⟨square "a2", square "a7", none⟩).toOption.any fun check =>
      !check.legalMoves.isEmpty && check.legalMoves.all fun (_, flight) =>
      (flight.play ⟨square "a7", square "h7", none⟩).toOption.any fun krk =>
      krk.status == .playable && krk.legalMoves.all fun (_, next) =>
        next.board (square "h7") == some ⟨.white, .rook⟩ &&
        next.board.pieceCount .black .rook == 0

/-- info: 'Chess.Traps.checkTactic_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Chess.Traps.checkTactic_sound

/-- info: 'Chess.Traps.checkDefense_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Chess.Traps.checkDefense_sound

/-- info: 'Chess.Position.mem_analysisMoves_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Chess.Position.mem_analysisMoves_iff
