import ChessTheory.GameState
import ChessTheory.Forced

/-! A supplied forced line checked against the rules for a live game. -/
namespace ChessTheory

/-- Evidence that all plies are uniquely legal in live games with the reported ending. -/
inductive GameForcedLine : GameState → List Move → GameEnding → Prop where
  /-- The game has reached the reported terminal status. -/
  | ended {game : GameState} {ending : GameEnding}
      (status : game.status = .ended ending) :
      GameForcedLine game [] ending
  /-- The unique legal board move can be played in this game, then the line continues. -/
  | step {game next : GameState} {move : Move} {moves : List Move}
      {ending : GameEnding}
      (forced : ∃ position, game.position.forcedMove = some (move, position))
      (played : game.play move = .ok next)
      (tail : GameForcedLine next moves ending) :
      GameForcedLine game (move :: moves) ending

/-- Check the supplied plies without searching for a continuation. -/
def GameState.checkForcedLine (game : GameState) (moves : List Move) :
    Except String GameEnding :=
  match moves with
  | [] =>
    match game.status with
    | .ended ending => .ok ending
    | .invalid => .error "line ends on an invalid board"
    | .live => .error "line ends in a live game"
  | move :: rest =>
    match game.position.forcedMove with
    | none => .error "position has no unique legal move"
    | some (onlyMove, _) =>
      if move = onlyMove then
        match game.play move with
        | .error msg => .error msg
        | .ok next => next.checkForcedLine rest
      else .error "supplied move differs from the forced move"

/-- An accepted line certifies uniquely legal live steps and the reported ending. -/
theorem GameState.checkForcedLine_sound {game : GameState} {moves : List Move}
    {ending : GameEnding}
    (h : game.checkForcedLine moves = .ok ending) :
    GameForcedLine game moves ending := by
  induction moves generalizing game with
  | nil =>
    cases status : game.status <;> simp [checkForcedLine, status] at h
    subst ending
    exact .ended status
  | cons move rest ih =>
    cases forced : game.position.forcedMove with
    | none => simp [checkForcedLine, forced] at h
    | some pair =>
      obtain ⟨onlyMove, pos⟩ := pair
      by_cases same : move = onlyMove
      · subst onlyMove
        cases played : game.play move with
        | error msg => simp [checkForcedLine, forced, played] at h
        | ok next =>
          simp [checkForcedLine, forced, played] at h
          exact .step ⟨pos, forced⟩ played (ih h)
      · simp [checkForcedLine, forced, same] at h

end ChessTheory
