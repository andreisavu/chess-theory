import Chess

/-! Forced lines with history-dependent endpoints. -/
namespace Chess.Tests

private def forcedReply (clock : Nat) :=
  FEN.parse s!"7k/5K2/8/6Q1/8/8/8/8 b - - {clock} 76"

#guard match forcedReply 149 with
  | .ok position =>
    match position.forcedMove with
    | some (move, _) =>
      let game : GameState := ⟨position, []⟩
      (position.drawClaims game.prior).fiftyMoves &&
        (game.checkUniqueBoardMoveLine [move]).toOption == some (.automaticDraw .seventyFiveMoves)
    | none => false
  | .error _ => false

#guard match forcedReply 150 with
  | .ok position =>
    match position.forcedMove with
    | some (move, _) =>
      let game : GameState := ⟨position, []⟩
      (position.play move).isOk && !(game.play move).isOk &&
        !(game.checkUniqueBoardMoveLine [move]).isOk
    | none => false
  | .error _ => false

#guard match forcedReply 0 with
  | .ok position =>
    let game : GameState := ⟨position, List.replicate 4 position.repetitionKey⟩
    (game.checkUniqueBoardMoveLine []).toOption == some (.automaticDraw .fivefoldRepetition)
  | .error _ => false

end Chess.Tests

/-- info: 'Chess.GameState.checkUniqueBoardMoveLine_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Chess.GameState.checkUniqueBoardMoveLine_sound
