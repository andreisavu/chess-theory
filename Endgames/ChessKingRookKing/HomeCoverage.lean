import ChessKingRookKing.EdgeEscapeCoverage

namespace Chess.KRK

/-- Find an unobstructed home move that keeps the rook safe and leaves Black
a legal flight. All tests concern at most one move by each side. -/
def hasRookHome (w r k : Square) : Bool :=
  Square.all.any fun d =>
    (r.file == d.file || r.rank == d.rank) && r != d && d != w && d != k &&
    rookHomeSquare w r k d && (!(Piece.mk .black .king).attacksOnEmptyBoard k d ||
      (Piece.mk .white .king).attacksOnEmptyBoard w d) &&
    !(r.between d).contains w && !(r.between d).contains k &&
    Square.all.any fun t => (Piece.mk .black .king).attacksOnEmptyBoard k t && admissible w d t

/-- A positive home-square test supplies a legal strategy candidate for any
starting board with these coordinates and any admissible clocks. -/
theorem home_candidate_of_geometry {p : Position} {w r k} (h : Placement p.board w r k)
    (start : Start p) (home : hasRookHome w r k = true) :
    ∃ m q, p.play m = .ok q ∧ rookRule? w r k m q = some .home := by
  obtain ⟨d,_,checks⟩ := List.any_eq_true.mp home
  simp only [Bool.and_eq_true, bne_iff_ne, List.any_eq_true] at checks
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨aligned,moved⟩,dw⟩,dk⟩,dest⟩,safe⟩,cw⟩,ck⟩,t,_,flight,lands⟩ := checks
  have line : ∃ l : RookLine, l.coord r = l.coord d := by
    simp only [Bool.or_eq_true,beq_iff_eq] at aligned
    rcases aligned with file | rank
    · exact ⟨.file,file⟩
    · exact ⟨.rank,rank⟩
  obtain ⟨l,align⟩ := line
  have played := h.play_rook_slide start l align moved dw dk (by simpa using cw) (by simpa using ck)
  let q := candidateAfterQuietWhiteRookSlide p r d
  have post : Placement q.board w d k := h.rookStep dw dk
  have live := post.playable_of_flight rfl start.noCastling (Position.play_preserves_localConsistency played) flight lands
  exact ⟨_,q,played,by simp [rookRule?, rookRuleForStatus?,dest,safe,live,guard]⟩

/-- A certified rook-home candidate suffices for strategy coverage. -/
theorem coverage_of_rookHome {p : Position} {w r k} (h : Placement p.board w r k)
    (start : Start p) (home : hasRookHome w r k = true) : hasStrategyMove p = true := by
  obtain ⟨m,q,played,classified⟩ := home_candidate_of_geometry h start home
  cases found : selectRookManeuver? p with
  | some entry => simp [hasStrategyMove,found]
  | none =>
    have missing := (selectRookManeuver_none_iff h start.whiteTurn).mp found m q played
    simp [classified] at missing

end Chess.KRK
