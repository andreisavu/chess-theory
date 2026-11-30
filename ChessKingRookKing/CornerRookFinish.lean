import ChessKingRookKing.CornerMate
import ChessKingRookKing.RookTempo
import ChessKingRookKing.SmallRoomContinuation

namespace Chess.KRK

private theorem direct_check (a b c : Bool) :
    let f := orientSquare a b c
    let p := startPosition (f (square "f7")) (f (square "g6")) (f (square "h8")) 0 1
    let w := f (square "f7")
    let d := f (square "h6")
    let k := f (square "h8")
    (Piece.mk .black .king).attacksOnEmptyBoard k d = false ∧
      (Square.all.any fun x => (Piece.mk .black .king).attacksOnEmptyBoard k x && admissible w d x) = false ∧
      (p.play ⟨f (square "g6"),d,none⟩).toOption.any (fun q => q.inCheck .black) = true := by
  cases a <;> cases b <;> cases c <;> decide +kernel

private theorem tempo_check (a b c : Bool) :
    let f := orientSquare a b c
    let w := f (square "f7")
    let r := f (square "g6")
    let k := f (square "h7")
    rookTempo (startPosition w r k 0 1) w r k (f (square "a6")) (f (square "h8")) (f (square "h6")) = true := by
  cases a <;> cases b <;> cases c <;> decide +kernel

/-- When Black occupies the corner, the rook can give immediate mate on
the edge file. Covers all eight orientations and every admissible clock. -/
theorem cornerRook_mate_in_one (a b c : Bool) {p : Position} (s : Start p)
    (place : let f := orientSquare a b c
      Placement p.board (f (square "f7")) (f (square "g6")) (f (square "h8")))
    (fallback : Position → Move) : RoundProgress .white (strategy fallback) (fun _ => False) 1 p := by
  obtain ⟨ok,pos,bound⟩ := (start_iff_admissible place s.whiteTurn s.noCastling s.noEnPassant).mp s
  have canon := placement_startPosition ok 0 1
  have base : Start _ := (start_iff_admissible canon rfl rfl rfl).mpr ⟨ok,Nat.zero_lt_one,Nat.zero_le _⟩
  let f := orientSquare a b c
  let m : Move := ⟨f (square "g6"),f (square "h6"),none⟩
  obtain ⟨safe,stuck,finish⟩ := direct_check a b c
  change ((startPosition (f (square "f7")) (f (square "g6")) (f (square "h8")) 0 1).play m).toOption.any _ = true at finish
  cases played : (startPosition (f (square "f7")) (f (square "g6")) (f (square "h8")) 0 1).play m with
  | error _ => simp [played,Except.toOption] at finish
  | ok q =>
    have checked : q.inCheck .black = true := by simpa [played,Except.toOption] using finish
    obtain ⟨post,black,rights⟩ := canon.after_whiteRook rfl rfl rfl played
    have ending := post.mate_of_no_flight black rights (Position.play_preserves_localConsistency played)
      (.inl safe) stuck checked
    have late := base.whiteMove_withClocks played p.halfmove p.fullmove pos bound
    change (startPosition _ _ _ p.halfmove p.fullmove).play m = _ at late
    rw [← s.eq_of_placement place] at late
    cases found : immediateMate? p with
    | none =>
      exact False.elim ((immediateMate_none_iff s.whiteTurn).mp found _ _ late
        ((base.successorStatus_withClocks played _ _ pos bound).trans ending))
    | some entry =>
      obtain ⟨turn,chosen,mate⟩ := immediateMate_sound found
      exact .mate turn (by simpa [strategy,kingManeuverFirst,squeezeFirst,mateInTwoFirst,mateFirst,found] using chosen) mate

/-- One square short of the corner, a waiting rook slide forces Black into
it. The complete strategy mates within two White moves in every orientation. -/
theorem cornerRook_mate_in_two (a b c : Bool) {p : Position} (s : Start p)
    (place : let f := orientSquare a b c
      Placement p.board (f (square "f7")) (f (square "g6")) (f (square "h7")))
    (fallback : Position → Move) : RoundProgress .white (strategy fallback) (fun _ => False) 2 p := by
  have ok := ((start_iff_admissible place s.whiteTurn s.noCastling s.noEnPassant).mp s).1
  exact s.mateInTwo_of_canonical_preparation place
    (rookTempo_prepares (placement_startPosition ok 0 1) rfl rfl (tempo_check a b c)) fallback

end Chess.KRK
