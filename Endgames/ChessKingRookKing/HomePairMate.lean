import ChessKingRookKing.HomePairGeometry
import ChessKingRookKing.HomeSelection
import ChessKingRookKing.BasicMate

namespace Chess.KRK

/-- A selected rook-home round supplies one step of backward geometric evidence. -/
theorem predecessor_of_home {p q next w r k m reply} {prior : Square → Square → Bool}
    (s : Start p) (h : Placement p.board w r k)
    (found : selectRookManeuver? p = some (.home,m,q)) (legal : q.play reply = .ok next)
    (past : prior r k = true) : hasHomePredecessor w m.to reply.to prior = true := by
  have ok := ((start_iff_admissible h s.whiteTurn s.noCastling s.noEnPassant).mp s).1
  obtain ⟨ray,step⟩ := selectRook_slide_and_flight h s found legal
  have forward := (mem_neighbors_iff_kingStep .black k reply.to).mpr step
  have reverse : k ∈ reply.to.neighbors := by
    simpa [Square.neighbors,Square.mem_all,Square.kingDistance,fileGap,rankGap,Nat.add_comm] using forward
  apply hasHomePredecessor_of_slide ok ray _ reverse past
  have classified := (selectRookManeuver_priority h s.whiteTurn found).2.1
  cases home : rookHomeSquare w r k m.to with
  | true => rfl
  | false =>
    simp [rookRule?, rookRuleForStatus?,guard,home] at classified
    repeat' split at classified
    all_goals contradiction

/-- Following two selected rook-home slides, any legal pair of Black
replies ending in a large room leaves a basic move and forced board mate.
No tie-breaking, starting alignment, or initial rook protection is assumed. -/
theorem two_home_rounds_large_mate {p q mid after last : Position} {m n reply defense : Move}
    (s : Start p) (first : selectRookManeuver? p = some (.home,m,q))
    (one : q.play reply = .ok mid) (second : selectRookManeuver? mid = some (.home,n,after))
    (two : after.play defense = .ok last) (large : 3 < progressRank last / 15) :
    ((selectSqueeze? last).isSome = true ∨ (selectKingManeuver? last).isSome = true) ∧
      ∀ fallback, ForcesMate .white (strategy fallback) last := by
  obtain ⟨w,r,k,h⟩ := s.pieces
  obtain ⟨valid,midPlace⟩ := (selectRookManeuver_survival h s.whiteTurn s.noCastling first).2.2 reply mid one
  obtain ⟨finish,lastPlace⟩ :=
    (selectRookManeuver_survival midPlace valid.whiteTurn valid.noCastling second).2.2 defense last two
  have past := predecessor_of_home (prior := fun _ _ => true) s h first one rfl
  have pair := predecessor_of_home (prior := fun r k => hasHomePredecessor w r k fun _ _ => true)
    valid midPlace second two past
  rw [lastPlace.progressRank_div] at large
  have ok := ((start_iff_admissible lastPlace finish.whiteTurn finish.noCastling finish.noEnPassant).mp finish).1
  have basic : (selectSqueeze? last).isSome = true ∨ (selectKingManeuver? last).isSome = true := by
    obtain king | slide := basic_after_home_pair ok large pair
    · exact .inr (king_available_of_dividing_step finish lastPlace large king)
    · exact .inl (squeeze_available_of_slide finish lastPlace slide)
  exact ⟨basic,finish.forcesMate_of_basic_available basic⟩

end Chess.KRK
