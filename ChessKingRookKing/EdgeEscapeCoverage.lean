import ChessKingRookKing.StrategyClocks
import ChessKingRookKing.Squeeze

namespace Chess.KRK

/-- Separated kings leave the white king safe on an exact KRK board. -/
theorem Placement.whiteSafe {p : Position} {w r k} (h : Placement p.board w r k)
    (apart : (Piece.mk .white .king).attacksOnEmptyBoard w k = false) :
    p.inCheck .white = false := by
  have dx : fileGap k w = fileGap w k := Nat.add_comm _ _
  have dy : rankGap k w = rankGap w k := Nat.add_comm _ _
  have reverse : (Piece.mk .black .king).attacksOnEmptyBoard k w = false := by
    simpa [Piece.attacksOnEmptyBoard, dx, dy] using apart
  apply List.any_eq_false.mpr
  intro s _
  by_cases sw : s = w
  · subst s
    suffices quiet : p.board.attacked .black w = false by simp [h.whiteKing, Color.opponent, quiet]
    apply List.any_eq_false.mpr
    intro t _
    change ¬((p.board t).any (·.color == .black) && p.board.attacksFrom t w) = true
    by_cases tw : t = w <;> by_cases tr : t = r <;> by_cases tk : t = k <;>
      simp_all [h.whiteKing,h.whiteRook,h.blackKing,h.empty,Board.attacksFrom]
  · by_cases sr : s = r <;> by_cases sk : s = k <;>
      simp_all [h.whiteRook,h.blackKing,h.empty]

/-- A clear rook slide to an empty square is legal from any admissible
White turn. Black may be in check after the move. -/
theorem Placement.play_rook_slide {p : Position} {w r k d} (h : Placement p.board w r k)
    (start : Start p) (line : RookLine) (aligned : line.coord r = line.coord d)
    (moved : r ≠ d) (dw : d ≠ w) (dk : d ≠ k)
    (clearW : w ∉ r.between d) (clearK : k ∉ r.between d) :
    p.play ⟨r,d,none⟩ = .ok (candidateAfterQuietWhiteRookSlide p r d) := by
  have ray := p.board.rook_attacks_on_segment .white line r d moved aligned h.whiteRook (by
    intro s mem
    have inside := line.segment_interior r d aligned s mem
    exact h.empty s (fun e => clearW (e ▸ mem)) inside.2.1 (fun e => clearK (e ▸ mem)))
  simp [Board.attacksFrom, h.whiteRook, PieceKind.isSlider] at ray
  apply Position.play_quiet_white_rook p r d start.whiteTurn start.noCastling h.whiteRook
    (h.empty d dw moved.symm dk) ray.1 ray.2 start.consistent
  let q := candidateAfterQuietWhiteRookSlide p r d
  have post : Placement q.board w d k := h.rookStep dw dk
  obtain ⟨pos,bound,kings,_⟩ := (start_iff_of_placement h start.whiteTurn start.noCastling start.noEnPassant).mp start
  have apart : (Piece.mk .white .king).attacksOnEmptyBoard w k = false := by
    simpa [Board.attacksFrom,h.whiteKing,PieceKind.isSlider] using kings
  exact post.valid_of_safe start.noCastling rfl pos (by change p.halfmove+1 ≤ 2*(p.fullmove-1)+1; omega)
    (post.whiteSafe apart)

/-- An adjacent flight to an admissible three-piece placement is a legal
Black reply, including when the white king screens its own rook. -/
theorem Placement.playable_of_flight {q : Position} {w r k t} (h : Placement q.board w r k)
    (black : q.turn = .black) (rights : q.castling = {}) (valid : q.LocallyConsistent)
    (flight : (Piece.mk .black .king).attacksOnEmptyBoard k t = true)
    (lands : admissible w r t = true) : q.status = .playable := by
  have distinct := lands
  simp only [admissible, Bool.and_eq_true, bne_iff_ne] at distinct
  have tw := distinct.1.1.1.2.symm
  have tr := distinct.1.1.2.symm
  have tk : t ≠ k := by rintro rfl; simp [Piece.attacksOnEmptyBoard,fileGap,rankGap] at flight
  let z : Position := {q with board := (q.board.place k none).place t (some ⟨.black,.king⟩)
                              turn := .white, enPassant := none, halfmove := q.halfmove+1, fullmove := q.fullmove+1}
  have placed : Placement z.board w r t := h.blackStep tw tr
  obtain ⟨pos,bound⟩ := valid.clockBounds
  simp [black] at bound
  have startZ := (start_iff_admissible placed rfl rights rfl).mpr
    ⟨lands, by change 0 < q.fullmove+1; omega, by change q.halfmove+1 ≤ 2*(q.fullmove+1-1); omega⟩
  have play := q.play_quiet_king k t rights (black ▸ h.blackKing) (h.empty t tw tr tk) (black ▸ flight) valid
  simp only [black, Color.opponent] at play
  have live := (Position.locallyConsistent_and_hasLegalMove_of_play (play startZ.consistent)).2
  simp [Position.status, show q.validate = .ok () from valid, live]
  rfl

/-- A qualifying rook slide with a legal Black flight supplies a strategy move. -/
theorem coverage_of_rook_slide {p : Position} {w r k d t} (h : Placement p.board w r k)
    (start : Start p) (line : RookLine) (aligned : line.coord r = line.coord d)
    (moved : r ≠ d) (dw : d ≠ w) (dk : d ≠ k) (clearW : w ∉ r.between d)
    (clearK : k ∉ r.between d)
    (flight : (Piece.mk .black .king).attacksOnEmptyBoard k t = true)
    (lands : admissible w d t = true)
    (qualifies : ∀ q : Position, q.status = .playable → (rookRule? w r k ⟨r,d,none⟩ q).isSome = true) : hasStrategyMove p = true := by
  have played := h.play_rook_slide start line aligned moved dw dk clearW clearK
  let q := candidateAfterQuietWhiteRookSlide p r d
  have post : Placement q.board w d k := h.rookStep dw dk
  have live := post.playable_of_flight rfl start.noCastling (Position.play_preserves_localConsistency played) flight lands
  have eligible := qualifies q live
  cases found : selectRookManeuver? p with
  | some entry => simp [hasStrategyMove, found]
  | none =>
    have absent := (selectRookManeuver_none_iff h start.whiteTurn).mp found _ _ played
    rw [absent] at eligible
    contradiction

/-- Two geometric witnesses suffice for coverage: a clear rook slide to a
distant new edge, and a legal flight square for Black after the slide. -/
theorem coverage_of_edge_escape {p : Position} {w r k d t} (h : Placement p.board w r k)
    (start : Start p) (line : RookLine) (aligned : line.coord r = line.coord d)
    (moved : r ≠ d) (dw : d ≠ w) (dk : d ≠ k) (clearW : w ∉ r.between d)
    (clearK : k ∉ r.between d) (edge : newEdge r d = true) (far : 2 < k.kingDistance d)
    (flight : (Piece.mk .black .king).attacksOnEmptyBoard k t = true)
    (lands : admissible w d t = true) : hasStrategyMove p = true := by
  exact coverage_of_rook_slide h start line aligned moved dw dk clearW clearK flight lands
    (fun _ live => rookRule_isSome_of_farEdge edge far live)

/-- Look along the four rook rays for a distant edge with a clear path
and at least one safe king step for Black. Operates on coordinates alone. -/
def hasFarEdgeEscape (w r k : Square) : Bool :=
  let ends : List Square := [⟨0,r.rank⟩, ⟨7,r.rank⟩, ⟨r.file,0⟩, ⟨r.file,7⟩]
  ends.any fun d =>
    newEdge r d && d != w && 2 < k.kingDistance d &&
    !(r.between d).contains w && !(r.between d).contains k &&
    Square.all.any fun t => (Piece.mk .black .king).attacksOnEmptyBoard k t && admissible w d t

/-- A positive coordinate check discharges strategy coverage at every
admissible start realizing those three squares. -/
theorem coverage_of_farEdgeEscape {p : Position} {w r k} (h : Placement p.board w r k)
    (start : Start p) (escape : hasFarEdgeEscape w r k = true) : hasStrategyMove p = true := by
  obtain ⟨d,endpoint,checks⟩ := List.any_eq_true.mp escape
  simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq, Bool.not_eq_true',
    List.any_eq_true] at checks
  obtain ⟨⟨⟨⟨⟨edge,dw⟩,far⟩,clearW⟩,clearK⟩,t,_,flight,lands⟩ := checks
  have moved : r ≠ d := by rintro rfl; simp [newEdge] at edge
  have dk : d ≠ k := by rintro rfl; simp [Square.kingDistance,fileGap,rankGap] at far
  have line : ∃ l : RookLine, l.coord r = l.coord d := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at endpoint
    rcases endpoint with rfl | rfl | rfl | rfl
    · exact ⟨.rank,rfl⟩
    · exact ⟨.rank,rfl⟩
    · exact ⟨.file,rfl⟩
    · exact ⟨.file,rfl⟩
  obtain ⟨l,aligned⟩ := line
  exact coverage_of_edge_escape h start l aligned moved dw dk (by simpa using clearW) (by simpa using clearK) edge far flight lands

/-- Only the triples without a far-edge witness remain to establish global coverage. -/
theorem coverage_of_remaining_triples
    (remaining : ∀ w r k, admissible w r k = true → hasFarEdgeEscape w r k = false →
      hasStrategyMove (startPosition w r k 0 1) = true) :
    ∀ p, Start p → hasStrategyMove p = true := by
  apply coverage_iff_coordinates.mpr
  intro w r k ok
  cases escape : hasFarEdgeEscape w r k with
  | false => exact remaining w r k ok escape
  | true =>
    exact coverage_of_farEdgeEscape (placement_startPosition ok 0 1)
      ((start_iff_coordinates _).mpr ⟨w,r,k,ok,Nat.zero_lt_one,Nat.zero_le _,rfl⟩) escape

end Chess.KRK
