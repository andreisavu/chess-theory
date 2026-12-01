import ChessKingRookKing.EscapeLandingGeometry
import ChessKingRookKing.RecoveryRound

namespace Chess.KRK

/-- After a selected edge escape and any legal reply, White can resume
basic play or the rook selector offers a home move. The rook may have
been protected before the escape. -/
theorem selectSafe_landing_options {p q next m reply} (start : Start p)
    (found : selectRookManeuver? p = some (.safe,m,q)) (legal : q.play reply = .ok next) :
    (selectSqueeze? next).isSome = true ∨ (selectKingManeuver? next).isSome = true ∨
      ∃ home after, selectRookManeuver? next = some (.home,home,after) := by
  obtain ⟨w,r,k,h⟩ := start.pieces
  have noHome : hasRookHome w r k = false := by
    cases test : hasRookHome w r k with
    | false => rfl
    | true =>
      obtain ⟨_,_,chosen⟩ := selectHome_of_geometry h start test
      simp [found] at chosen
  have ok := ((start_iff_admissible h start.whiteTurn start.noCastling start.noEnPassant).mp start).1
  obtain ⟨edge,all⟩ := selectSafe_after_reply h start.whiteTurn start.noCastling found
  obtain ⟨valid,kept,safe⟩ := all reply next legal
  have lands := ((start_iff_admissible kept valid.whiteTurn valid.noCastling valid.noEnPassant).mp valid).1
  obtain ⟨ray,step⟩ := selectRook_slide_and_flight h start found legal
  have forward := (mem_neighbors_iff_kingStep .black k reply.to).mpr step
  have reverse : k ∈ reply.to.neighbors := by
    simpa [Square.neighbors,Square.mem_all,Square.kingDistance,fileGap,rankGap,Nat.add_comm] using forward
  obtain home | basic := home_or_basic_after_escape ok noHome ray edge reverse lands safe
  · exact .inr (.inr (selectHome_of_geometry kept valid home))
  simp only [hasBasicWitness,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at basic
  obtain ⟨large,king⟩ | slide := basic
  · exact .inr (.inl (king_available_of_dividing_step valid kept large king))
  · exact .inl (squeeze_available_of_slide valid kept slide)

/-- Black cannot force consecutive edge escapes. If the next White turn
is still a recovery round, the strategy plays a rook-home move. -/
theorem RecoveryRound.home_after_escape {p mid next rule}
    (escape : RecoveryRound p .safe mid) (later : RecoveryRound mid rule next) : rule = .home := by
  obtain ⟨_,_,_,found,legal⟩ := escape.moves
  obtain sq | king | ⟨_,_,home⟩ := selectSafe_landing_options escape.start found legal
  · simp [later.noSqueeze] at sq
  · simp [later.noKing] at king
  obtain ⟨_,_,_,selected,_⟩ := later.moves
  rw [home] at selected
  exact (congrArg Prod.fst (Option.some.inj selected)).symm

end Chess.KRK
