import Chess
import ChessKingRookKing

/-! A safe inward slide and near misses for each practical safety condition. -/
namespace Chess.Tests

/-- info: 'Chess.KRK.room_lt_of_inwardSlide' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Chess.KRK.room_lt_of_inwardSlide

/-- info: 'Chess.KRK.inwardSlide_reducesRoom_afterEveryReply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Chess.KRK.inwardSlide_reducesRoom_afterEveryReply

private def c3 : Square := ⟨2, 2⟩
private def c5 : Square := ⟨2, 4⟩
private def d4 : Square := ⟨3, 3⟩
private def f7 : Square := ⟨5, 6⟩

private def squeezeStart (wk rook bk : Square) : Position where
  board s := if s = wk then some ⟨.white, .king⟩
    else if s = rook then some ⟨.white, .rook⟩
    else if s = bk then some ⟨.black, .king⟩ else none
  fullmove := 47
  halfmove := 92

private theorem squeezePlacement {wk rook bk : Square}
    (rw : rook ≠ wk) (bw : bk ≠ wk) (br : bk ≠ rook) :
    KRK.Placement (squeezeStart wk rook bk).board wk rook bk := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [squeezeStart]
  · simp [squeezeStart, rw]
  · simp [squeezeStart, bw, br]
  · intro s white rook black
    simp [squeezeStart, white, rook, black]

-- Rc3-c5 cuts a 5 × 5 box to 5 × 3. Kf8 witnesses that Black can move.
-- The conclusion holds even when Black chooses a different reply.
example {m : Move} {next : Position}
    (played : (KRK.candidateAfterQuietWhiteRookSlide (squeezeStart d4 c3 f7) c3 c5).play m = .ok next) :
    next.turn = .white ∧ next.castling = {} ∧ next.LocallyConsistent ∧
      KRK.Placement next.board d4 c5 m.to ∧ KRK.room c5 m.to = 8 ∧ KRK.room c5 m.to < 10 := by
  have placed := squeezePlacement (wk := d4) (rook := c3) (bk := f7)
    (by decide) (by decide) (by decide)
  have squeeze := KRK.inwardSlide_reducesRoom_afterEveryReply (dst := c5) placed rfl rfl (by decide) (by decide)
    (by decide) (Or.inl (by decide)) ⟨f7, ⟨5, 7⟩, none⟩ (by decide)
  have reply := squeeze.afterReply played
  exact ⟨reply.whiteTurn, reply.noCastling, reply.consistent, reply.placement,
    KRK.room_eq_of_sameRoom reply.sameRoom, reply.smaller⟩

-- Alignment on either axis gets the sentinel above the largest strict rectangle.
#guard KRK.room c3 c5 == 15
#guard KRK.room c3 ⟨7, 2⟩ == 15
#guard KRK.room ⟨0, 0⟩ ⟨7, 7⟩ == 14
#guard KRK.room c3 f7 == 10 && KRK.room c5 f7 == 8

-- Rf6-d6 squeezes to the left. Kc5 could reach d6, but Ke5 protects it.
-- Kb4 is a legal flight. Every reply keeps all three pieces.
example {m : Move} {next : Position}
    (played : (KRK.candidateAfterQuietWhiteRookSlide (squeezeStart ⟨4, 4⟩ ⟨5, 5⟩ c5) ⟨5, 5⟩ ⟨3, 5⟩).play m = .ok next) :
    next.board.attacksFrom ⟨4, 4⟩ ⟨3, 5⟩ = true ∧ KRK.room ⟨3, 5⟩ m.to = 8 := by
  have placed := squeezePlacement (wk := ⟨4, 4⟩) (rook := ⟨5, 5⟩) (bk := c5)
    (by decide) (by decide) (by decide)
  have squeeze := KRK.inwardSlide_reducesRoom_afterEveryReply (dst := ⟨3, 5⟩) placed rfl rfl (by decide) (by decide)
    (by decide) (Or.inr (by decide)) ⟨c5, ⟨1, 3⟩, none⟩ (by decide)
  have reply := squeeze.afterReply played
  exact ⟨reply.placement.rook_defended (by decide), KRK.room_eq_of_sameRoom reply.sameRoom⟩

#guard ¬ KRK.InwardSlide c5 c3 f7
#guard ¬ KRK.InwardSlide c3 ⟨2, 6⟩ f7

-- Kd6 is adjacent to c5. Kd4 protects the rook and Ke6 remains legal.
#guard match FEN.parse "8/8/3k4/8/3K4/2R5/8/8 w - - 0 1" >>= (·.play ⟨c3, c5, none⟩) with
  | .ok q => !(q.play ⟨⟨3, 5⟩, c5, none⟩).isOk && (q.play ⟨⟨3, 5⟩, ⟨4, 5⟩, none⟩).isOk
  | .error _ => false

-- Put White's king on h1 instead and Kxc5 leaves bare kings.
#guard match FEN.parse "8/8/3k4/8/8/2R5/8/7K w - - 0 1" >>= (·.play ⟨c3, c5, none⟩) with
  | .ok q => (q.play ⟨⟨3, 5⟩, c5, none⟩).toOption.any (·.deadByMaterial)
  | .error _ => false

-- Kd5 blocks its own rook on c5. Black can now step onto the fifth rank.
#guard match FEN.parse "8/8/5k2/3K4/8/2R5/8/8 w - - 0 1" >>= (·.play ⟨c3, c5, none⟩) with
  | .ok q => (q.play ⟨⟨5, 5⟩, ⟨5, 4⟩, none⟩).isOk
  | .error _ => false

-- With Kb1, Rc5 survives the reply from e7 to d6, but now the rook is attacked
-- and undefended. The king is one file and one rank away, leaving no inward slide.
example :
    let p := squeezeStart ⟨1, 0⟩ c3 ⟨4, 6⟩
    let q := KRK.candidateAfterQuietWhiteRookSlide p c3 c5
    p.play ⟨c3, c5, none⟩ = .ok q ∧
      (q.play ⟨⟨4, 6⟩, ⟨3, 5⟩, none⟩).toOption.any (fun next =>
        next.board c5 == some ⟨.white, .rook⟩ && next.board.attacked .black c5 &&
        !next.board.attacked .white c5) = true := by
  intro p q
  have placed := squeezePlacement (wk := ⟨1, 0⟩) (rook := c3) (bk := ⟨4, 6⟩)
    (by decide) (by decide) (by decide)
  have squeeze := KRK.inwardSlide_reducesRoom_afterEveryReply (dst := c5) placed rfl rfl (by decide) (by decide)
    (by decide) (Or.inl (by decide)) ⟨⟨4, 6⟩, ⟨3, 5⟩, none⟩ (by decide)
  exact ⟨squeeze.played, by decide⟩

example (dst : Square) : ¬ KRK.InwardSlide c5 dst ⟨3, 5⟩ := by
  rintro (⟨_, _, lo | hi⟩ | ⟨_, _, lo | hi⟩) <;> simp [c5] at * <;> omega

-- Rg5-g7 shrinks the box and Kf6 guards g7, but Kh8 has no legal reply.
#guard match FEN.parse "7k/8/5K2/6R1/8/8/8/8 w - - 0 1" >>= (·.play ⟨⟨6, 4⟩, ⟨6, 6⟩, none⟩) with
  | .ok q => q.status == .stalemate
  | .error _ => false

end Chess.Tests
