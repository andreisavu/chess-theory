import ChessKingRookKing.HomeCoverage
import ChessKingRookKing.SafeEscape

namespace Chess.KRK

/-- A certified home candidate takes precedence over all emergency escapes,
even if several home moves tie in the rook selector. -/
theorem selectHome_of_geometry {p : Position} {w r k : Square} (h : Placement p.board w r k)
    (s : Start p) (home : hasRookHome w r k = true) :
    ∃ m q, selectRookManeuver? p = some (.home,m,q) := by
  obtain ⟨move,afterMove,played,eligible⟩ := home_candidate_of_geometry h s home
  cases found : selectRookManeuver? p with
  | none =>
    have absent := (selectRookManeuver_none_iff h s.whiteTurn).mp found move afterMove played
    simp [eligible] at absent
  | some entry =>
    obtain ⟨rule,m,q⟩ := entry
    cases rule with
    | home => exact ⟨m,q,rfl⟩
    | safe => exact False.elim (selectSafe_noHome h s.whiteTurn found move afterMove played eligible)

/-- A selected rook maneuver slides along a rook line and every legal Black
reply is an adjacent king step. -/
theorem selectRook_slide_and_flight {p q next : Position} {w r k rule m reply}
    (h : Placement p.board w r k) (s : Start p) (found : selectRookManeuver? p = some (rule,m,q))
    (legal : q.play reply = .ok next) :
    (r.file = m.to.file ∨ r.rank = m.to.rank) ∧
      (Piece.mk .black .king).attacksOnEmptyBoard k reply.to = true := by
  obtain ⟨played,classified,_⟩ := selectRookManeuver_priority h s.whiteTurn found
  have origin : m.source = r := by
    apply Classical.byContradiction
    intro different
    simp [rookRule?, rookRuleForStatus?,guard,different] at classified
    contradiction
  obtain ⟨post,black,rights⟩ := h.after_whiteRook s.whiteTurn s.noCastling origin played
  have step := Position.loneKing_step (fun _ _ occ side => post.onlyBlack occ (side.trans black))
    (fun wing => by cases wing <;> simp [black,rights,CastlingRights.has]) legal
  refine ⟨?_,black ▸ step.step⟩
  apply Classical.byContradiction
  intro diagonal
  have geom : (Piece.mk .white .rook).attacksOnEmptyBoard r m.to = false := by
    simp [Piece.attacksOnEmptyBoard,fileGap,rankGap]
    omega
  have core := Position.moveCore_of_play played
  have turn := s.whiteTurn
  cases target : (p.board m.to).any (fun pc => pc.color == .white || pc.kind == .king) <;>
    cases promo : m.promotion <;>
    simp [Position.moveCore,origin,h.whiteRook,turn,target,promo,geom,bind,Except.bind,pure,Except.pure] at core
  contradiction

end Chess.KRK
