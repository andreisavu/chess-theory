import ChessKingRookKing.BasicCandidates
import ChessKingRookKing.EdgeEscapeCoverage

namespace Chess.KRK

/-- A square in the neighbor list is exactly a legal empty-board king step. -/
theorem mem_neighbors_iff_kingStep (c : Color) (a b : Square) :
    b ∈ a.neighbors ↔ (Piece.mk c .king).attacksOnEmptyBoard a b = true := by
  simp [Square.neighbors,Square.mem_all,Square.kingDistance,Piece.attacksOnEmptyBoard]
  omega

/-- A geometric flight witnesses playability on the actual Black turn. -/
theorem Placement.playable_of_hasFlight {q : Position} {w r k : Square} (place : Placement q.board w r k)
    (black : q.turn = .black) (rights : q.castling = {}) (valid : q.LocallyConsistent)
    (flight : hasFlight w r k = true) : q.status = .playable := by
  obtain ⟨t,neighbor,lands⟩ := List.any_eq_true.mp flight
  exact place.playable_of_flight black rights valid ((mem_neighbors_iff_kingStep .black k t).mp neighbor) lands

/-- An admissible king destination with a flight gives an actual playable successor. -/
theorem king_step_live {p : Position} {w r k d : Square} (s : Start p)
    (place : Placement p.board w r k) (step : (Piece.mk .white .king).attacksOnEmptyBoard w d = true)
    (ok : admissible d r k = true) (flight : hasFlight d r k = true) :
    ∃ q, p.play ⟨w,d,none⟩ = .ok q ∧ q.status = .playable := by
  simp only [admissible,Bool.and_eq_true,bne_iff_ne,Bool.not_eq_true'] at ok
  have dw : d ≠ w := by rintro rfl; simp [Piece.attacksOnEmptyBoard,fileGap,rankGap] at step
  let q : Position := {p with board := (p.board.place w none).place d (some ⟨.white,.king⟩)
                              turn := .black, enPassant := none, halfmove := p.halfmove+1}
  have post : Placement q.board d r k := place.whiteStep ok.1.1.1.1 ok.1.1.1.2
  have turn := s.whiteTurn
  obtain ⟨pos,clock⟩ := s.consistent.clockBounds
  simp [turn] at clock
  have valid := post.valid_of_safe s.noCastling rfl pos (by change p.halfmove+1 ≤ 2*(p.fullmove-1)+1; omega)
    (post.whiteSafe ok.1.2)
  have play := p.play_quiet_king w d s.noCastling (turn ▸ place.whiteKing)
    (place.empty d dw ok.1.1.1.1 ok.1.1.1.2) (turn ▸ step) s.consistent
  simp only [turn,Color.opponent] at play
  exact ⟨q,play valid,post.playable_of_hasFlight rfl s.noCastling valid flight⟩

/-- A dividing king-step certificate makes at least one of the four
king rules available on every admitted board with that placement. -/
theorem king_available_of_dividing_step {p : Position} {w r k} (s : Start p) (h : Placement p.board w r k)
    (large : 3 < room r k) (hasStep : hasDividingKingStep w r k = true) :
    (selectKingManeuver? p).isSome = true := by
  obtain ⟨d,neighbor,checks⟩ := List.any_eq_true.mp hasStep
  simp only [Bool.and_eq_true,Bool.not_eq_true',decide_eq_false_iff_not,decide_eq_true_eq] at checks
  obtain ⟨⟨⟨⟨ok,divides⟩,safe⟩,distance⟩,flight⟩ := checks
  obtain ⟨q,played,live⟩ := king_step_live s h ((mem_neighbors_iff_kingStep .white w d).mp neighbor) ok flight
  cases selected : selectKingManeuver? p with
  | some => rfl
  | none =>
    have missing := (selectKingManeuver_none_iff h s.whiteTurn).mp selected _ _ played
    simp [kingRule?, kingRuleForStatus?,guard,smallRoomKingStep,large,divides,safe,live,distance] at missing
    split at missing <;> contradiction

/-- A geometric squeeze certificate supplies a legal, qualifying squeeze,
whether or not that particular slide wins the selector's tie-break. -/
theorem squeeze_available_of_slide {p : Position} {w r k} (s : Start p) (h : Placement p.board w r k)
    (slide : hasSqueezeSlide w r k = true) : (selectSqueeze? p).isSome = true := by
  obtain ⟨d,_,checks⟩ := List.any_eq_true.mp slide
  simp only [Bool.and_eq_true,bne_iff_ne,Bool.not_eq_true',decide_eq_false_iff_not,decide_eq_true_eq] at checks
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨axis,dr⟩,dw⟩,dk⟩,small⟩,divides⟩,safe⟩,cw⟩,ck⟩,flight⟩ := checks
  have line : ∃ l : RookLine, l.coord r = l.coord d := by
    simp only [Bool.or_eq_true,beq_iff_eq] at axis
    rcases axis with x | y
    · exact ⟨.file,x⟩
    · exact ⟨.rank,y⟩
  obtain ⟨l,aligned⟩ := line
  have played := h.play_rook_slide s l aligned dr.symm dw dk (by simpa using cw) (by simpa using ck)
  let q := candidateAfterQuietWhiteRookSlide p r d
  have post : Placement q.board w d k := h.rookStep dw dk
  have live := post.playable_of_hasFlight rfl s.noCastling (Position.play_preserves_localConsistency played) flight
  cases selected : selectSqueeze? p with
  | some => rfl
  | none =>
    have missing := (selectSqueeze_none_iff h s.whiteTurn).mp selected _ _ played
    change squeezeCondition w r k ⟨r,d,none⟩ q = false at missing
    simp [squeezeCondition, squeezeConditionForStatus,small,divides,safe,live] at missing

end Chess.KRK
