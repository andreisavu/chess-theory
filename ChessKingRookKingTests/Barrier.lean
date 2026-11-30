import Chess
import ChessKingRookKing

/-! A rank barrier, a file barrier, and the capture and blocker exceptions. -/
namespace Chess.Tests

/-- info: 'Chess.KRK.rook_barrier' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Chess.KRK.rook_barrier

/-- info: 'Chess.KRK.seventh_rank_barrier' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Chess.KRK.seventh_rank_barrier

private def backRank : Position where
  turn := .black
  board s := if s = ⟨3, 7⟩ then some ⟨.black, .king⟩
    else if s = ⟨0, 6⟩ then some ⟨.white, .rook⟩
    else if s = ⟨3, 4⟩ then some ⟨.white, .king⟩ else none

-- Ra7 confines Kd8 even with the white king all the way back on d5.
example {m : Move} {q : Position} (played : backRank.play m = .ok q) :
    q.board m.to = some ⟨.black, .king⟩ ∧ m.to.rank = 7 := by
  apply KRK.seventh_rank_barrier ⟨3, 7⟩ ⟨0, 6⟩ rfl _ _ rfl rfl rfl _ _ played
  · intro s pc occupied side
    dsimp only [backRank] at occupied
    repeat' split at occupied
    all_goals cases occupied
    all_goals simp_all
  · intro wing
    cases wing <;> rfl
  · rintro ⟨f, r⟩ rank other
    change r = 6 at rank
    subst r
    simp [backRank, other]
  · decide

#guard (backRank.legalMoves.map (fun (m, _) => m.to.algebraic)).mergeSort == ["c8", "e8"]

-- An unprotected a7 rook is capturable from b8.
#guard match FEN.parse "1k6/R7/8/3K4/8/8/8/8 b - - 0 1" with
  | .ok p => (p.play ⟨⟨1, 7⟩, ⟨0, 6⟩, none⟩).toOption.any (·.deadByMaterial)
  | .error _ => false

-- If Kb6 protects that same rook, adjacency alone gives Black no escape.
#guard match FEN.parse "1k6/R7/1K6/8/8/8/8/8 b - - 0 1" with
  | .ok p => (p.legalMoves.map (fun (m, _) => m.to.algebraic)).mergeSort == ["c8"]
  | .error _ => false

-- A white king on c7 blocks Ra7, allowing Kg8-g7 behind it.
#guard match FEN.parse "6k1/R1K5/8/8/8/8/8/8 b - - 0 1" with
  | .ok p => (p.play ⟨⟨6, 7⟩, ⟨6, 6⟩, none⟩).isOk
  | .error _ => false

-- Rd1 confines Kc6 to the left side of the d-file in the middle of the board.
#guard match FEN.parse "8/8/2k5/8/8/8/K7/3R4 b - - 0 1" with
  | .ok p => (p.legalMoves.map (fun (m, _) => m.to.algebraic)).mergeSort ==
      ["b5", "b6", "b7", "c5", "c7"]
  | .error _ => false

/-- info: 'Chess.KRK.rook_barrier_of_clear_approaches' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Chess.KRK.rook_barrier_of_clear_approaches

-- After Kc4 the white king occupies the rook's file behind c5.
private def afterKc4 : Position where
  turn := .black
  board s := if s = square "d6" then some ⟨.black, .king⟩
    else if s = square "c5" then some ⟨.white, .rook⟩
    else if s = square "c4" then some ⟨.white, .king⟩ else none

example {m : Move} {q : Position} (played : afterKc4.play m = .ok q) :
    q.board (square "c5") = some ⟨.white, .rook⟩ ∧ (square "c5").file < m.to.file := by
  have clear (target : Square)
      (step : (Piece.mk .black .king).attacksOnEmptyBoard (square "d6") target = true)
      (onFile : target.file = (square "c5").file) :
      ((square "c5").between target).all (fun s => (afterKc4.board s).isNone) = true := by
    cases target
    decide +revert
  obtain ⟨_, kept, side⟩ := KRK.rook_barrier_of_clear_approaches .file
    (square "d6") (square "c5") rfl (p := afterKc4) (by
      intro s pc atSquare black
      dsimp only [afterKc4] at atSquare
      repeat' split at atSquare
      all_goals cases atSquare
      all_goals simp_all) (by intro wing; cases wing <;> rfl) rfl (by decide)
    (fun target step onFile s hs => by
      simpa using List.all_eq_true.mp (clear target step onFile) s hs)
    (by decide) played
  exact ⟨kept, side.resolve_left (fun h => (by decide : ¬(square "d6").file < (square "c5").file) h.1) |>.2⟩

#guard (afterKc4.legalMoves.map (fun entry => entry.1.to.algebraic)) == ["e6", "d7", "e7"]

end Chess.Tests
