import ChessKingRookKing.CornerFinish

namespace Chess.KRK

/-- Orient a corner pattern by exchanging its axes and reflecting either coordinate. -/
def orientSquare (swap mirrorFile mirrorRank : Bool) (s : Square) : Square :=
  let a := if swap then s.rank else s.file
  let b := if swap then s.file else s.rank
  ⟨if mirrorFile then a.rev else a, if mirrorRank then b.rev else b⟩

private theorem corner_geometry (a b c : Bool) (origin : Square)
    (ok : admissible origin (square "g6") (square "h7") = true)
    (step : (Piece.mk .white .king).attacksOnEmptyBoard origin (square "f7") = true) :
    let f := orientSquare a b c
    let w := f origin
    let r := f (square "g6")
    let k := f (square "h7")
    admissible w r k = true ∧ cornerFinish (startPosition w r k 0 1) w r k
      (f (square "f7")) (f (square "h8")) (f (square "h6")) = true := by
  have origins : ∀ w : Square, admissible w (square "g6") (square "h7") = true →
      (Piece.mk .white .king).attacksOnEmptyBoard w (square "f7") = true →
      w ∈ [square "e6",square "e7",square "e8",square "f6",square "f8"] := by
    intro ⟨x,y⟩
    revert x y
    decide +kernel
  have member := origins origin ok step
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl <;>
    cases a <;> cases b <;> cases c <;> decide +kernel

/-- With Rg6 against Kh7 and White's king one step from f7 on an
admissible board, Kf7 leaves only ...Kh8 and Rh6 mates.
The complete strategy forces board-level mate within two White moves in
all eight orientations and at every locally admissible clock setting. -/
theorem cornerMate_in_two (swap mirrorFile mirrorRank : Bool) (origin : Square)
    (ok : admissible origin (square "g6") (square "h7") = true)
    (step : (Piece.mk .white .king).attacksOnEmptyBoard origin (square "f7") = true)
    (fallback : Position → Move)
    (half full : Nat) (positive : 0 < full) (elapsed : half ≤ 2 * (full - 1)) :
    let f := orientSquare swap mirrorFile mirrorRank
    RoundProgress .white (strategy fallback) (fun _ => False) 2
      (startPosition (f origin) (f (square "g6")) (f (square "h7")) half full) := by
  intro f
  obtain ⟨oriented,line⟩ := corner_geometry swap mirrorFile mirrorRank origin ok step
  have place := placement_startPosition oriented 0 1
  have start : Start _ := (start_iff_admissible place rfl rfl rfl).mpr ⟨oriented,Nat.zero_lt_one,Nat.zero_le _⟩
  obtain ⟨q,played,ready⟩ := cornerFinish_prepares place rfl rfl line
  have late := start.whiteMove_withClocks played half full positive elapsed
  obtain ⟨black,ep,rights,w',r',post⟩ := place.after_whiteMove rfl rfl played
  have stillReady := post.readyToMate_withClocks black rights ep
    (Position.play_preserves_localConsistency played) (half+1) full positive (by omega)
  apply mateInTwoFirst_progress _ rfl
  exact .inr ⟨_,_,late,stillReady.trans ready⟩

end Chess.KRK
