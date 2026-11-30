import Chess.GameState
import Chess.Forced

/-! A supplied forced line checked against the rules for a live game. -/
namespace Chess

/-- Evidence that all plies are uniquely legal in live games with the reported ending. -/
inductive GameState.UniqueBoardMoveLine : GameState → List Move → GameEnding → Prop where
  /-- The game has reached the reported terminal status. -/
  | ended {game : GameState} {ending : GameEnding}
      (status : game.status = .ended ending) :
      GameState.UniqueBoardMoveLine game [] ending
  /-- The unique legal board move can be played in this game, then the line continues. -/
  | step {game next : GameState} {move : Move} {moves : List Move}
      {ending : GameEnding}
      (forced : ∃ position, game.position.forcedMove = some (move, position))
      (played : game.play move = .ok next)
      (tail : GameState.UniqueBoardMoveLine next moves ending) :
      GameState.UniqueBoardMoveLine game (move :: moves) ending

/-- Check the supplied plies without searching for a continuation. -/
def GameState.checkUniqueBoardMoveLine (game : GameState) (moves : List Move) :
    Except String GameEnding :=
  match moves with
  | [] =>
    match game.status with
    | .ended ending => .ok ending
    | .invalid => .error "line ends on an invalid board"
    | .noRecognizedEnding => .error "line ends in a live game"
  | move :: rest =>
    match game.position.forcedMove with
    | none => .error "position has no unique legal move"
    | some (onlyMove, _) =>
      if move = onlyMove then
        match game.play move with
        | .error msg => .error msg
        | .ok next => next.checkUniqueBoardMoveLine rest
      else .error "supplied move differs from the forced move"

/-- An accepted line certifies uniquely legal live steps and the reported ending. -/
theorem GameState.checkUniqueBoardMoveLine_sound {game : GameState} {moves : List Move}
    {ending : GameEnding}
    (h : game.checkUniqueBoardMoveLine moves = .ok ending) :
    GameState.UniqueBoardMoveLine game moves ending := by
  induction moves generalizing game with
  | nil =>
    cases status : game.status <;> simp [checkUniqueBoardMoveLine, status] at h
    subst ending
    exact .ended status
  | cons move rest ih =>
    cases forced : game.position.forcedMove with
    | none => simp [checkUniqueBoardMoveLine, forced] at h
    | some pair =>
      obtain ⟨onlyMove, pos⟩ := pair
      by_cases same : move = onlyMove
      · subst onlyMove
        cases played : game.play move with
        | error msg => simp [checkUniqueBoardMoveLine, forced, played] at h
        | ok next =>
          simp [checkUniqueBoardMoveLine, forced, played] at h
          exact .step ⟨pos, forced⟩ played (ih h)
      · simp [checkUniqueBoardMoveLine, forced, same] at h

end Chess
