import ChessKingRookKing.BasicCandidateSound
import ChessKingRookKing.CornerFinish

namespace Chess.KRK

private def clearSlide (w r k d : Square) :=
  (r.file == d.file || r.rank == d.rank) && r != d && d != k && d != w &&
    !(r.between d).contains w && !(r.between d).contains k

private def safeSquare (w d k : Square) :=
  !(Piece.mk .black .king).attacksOnEmptyBoard k d || (Piece.mk .white .king).attacksOnEmptyBoard w d

/-- Test the two intersections where a rook slide can give a direct check. -/
def hasRookMate (w r k : Square) : Bool :=
  [⟨k.file,r.rank⟩,⟨r.file,k.rank⟩].any fun d =>
    clearSlide w r k d && !(d.between k).contains w && safeSquare w d k && !hasFlight w d k

/-- A safe rook slide leaving at least one legal flight and a mating rook
slide after each flight. -/
def hasRookPreparation (w r k : Square) : Bool :=
  Square.all.any fun d => clearSlide w r k d && safeSquare w d k && hasFlight w d k &&
    k.neighbors.all fun t => !(admissible w d t) || hasRookMate w d t

private theorem slide_play {p w r k d} (s : Start p) (h : Placement p.board w r k)
    (clear : clearSlide w r k d = true) :
    ∃ q, p.play ⟨r,d,none⟩ = .ok q ∧ Placement q.board w d k ∧ q.turn = .black ∧ q.castling = {} := by
  simp only [clearSlide,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,bne_iff_ne,
    Bool.not_eq_true'] at clear
  obtain ⟨⟨⟨⟨⟨axis,rd⟩,dk⟩,dw⟩,cw⟩,ck⟩ := clear
  have line : ∃ l : RookLine, l.coord r = l.coord d := by
    rcases axis with f | a
    · exact ⟨.file,f⟩
    · exact ⟨.rank,a⟩
  obtain ⟨l,e⟩ := line
  have played := h.play_rook_slide s l e rd dw dk (by simpa using cw) (by simpa using ck)
  exact ⟨_,played,h.after_whiteRook s.whiteTurn s.noCastling rfl played⟩

private theorem rookMate_play {p w r k} (s : Start p) (h : Placement p.board w r k)
    (mate : hasRookMate w r k = true) : ∃ m q, p.play m = .ok q ∧ q.status = .checkmate .white := by
  obtain ⟨d,member,checks⟩ := List.any_eq_true.mp mate
  simp only [Bool.and_eq_true,Bool.not_eq_true',safeSquare,Bool.or_eq_true] at checks
  obtain ⟨⟨⟨clear,ray⟩,safe⟩,stuck⟩ := checks
  obtain ⟨q,played,post,black,rights⟩ := slide_play s h clear
  have line : ∃ l : RookLine, l.coord d = l.coord k := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl | rfl
    · exact ⟨.file,rfl⟩
    · exact ⟨.rank,rfl⟩
  obtain ⟨l,aligned⟩ := line
  have dk : d ≠ k := by rintro rfl; simpa [post.blackKing] using post.whiteRook
  have attack := q.board.rook_attacks_on_segment .white l d k dk aligned post.whiteRook (by
    intro x mem
    have between := l.segment_interior d k aligned x mem
    have unobstructed : w ∉ d.between k := by simpa using ray
    exact post.empty x (fun e => unobstructed (e ▸ mem)) between.2.1 between.2.2)
  refine ⟨_,_,played,post.mate_of_no_flight black rights (Position.play_preserves_localConsistency played) safe ?_
    (Position.inCheck_of_attacksFrom post.blackKing post.whiteRook attack)⟩
  apply List.any_eq_false.mpr
  intro t _
  simp only [Bool.and_eq_true,not_and]
  intro step
  have no := List.any_eq_false.mp stuck t ((mem_neighbors_iff_kingStep .black k t).mpr step)
  exact no

/-- The coordinate preparation is accepted by the higher-priority mate-in-two rule. -/
theorem prepare_available_of_rook_preparation {p w r k} (s : Start p) (h : Placement p.board w r k)
    (prep : hasRookPreparation w r k = true) : (prepareMate? p).isSome = true := by
  obtain ⟨d,_,checks⟩ := List.any_eq_true.mp prep
  simp only [Bool.and_eq_true,safeSquare,Bool.or_eq_true,Bool.not_eq_true'] at checks
  obtain ⟨⟨⟨clear,safe⟩,flight⟩,all⟩ := checks
  obtain ⟨q,played,post,black,rights⟩ := slide_play s h clear
  have denied (wing : CastlingSide) : q.castling.has .black wing = false := by
    cases wing <;> simp [rights,CastlingRights.has]
  have kept := post.no_rook_capture black denied safe
  have ready : readyToMate q = true := by
    refine readyToMate_iff.mpr ⟨black,post.playable_of_hasFlight black rights
      (Position.play_preserves_localConsistency played) flight,?_⟩
    intro reply next legal
    obtain ⟨start,place⟩ := post.start_after_safe_reply black rights kept legal
    have ok := ((start_iff_admissible place start.whiteTurn start.noCastling start.noEnPassant).mp start).1
    have flightStep := Position.loneKing_step (fun _ _ occ side => post.onlyBlack occ (side.trans black))
      (black ▸ denied) legal
    have check := List.all_eq_true.mp all reply.to ((mem_neighbors_iff_kingStep .black k reply.to).mpr (black ▸ flightStep.step))
    have mate : hasRookMate w d reply.to = true := by simpa [ok] using check
    obtain ⟨m,z,moves,finish⟩ := rookMate_play start place mate
    cases chosen : immediateMate? next with
    | none => exact False.elim ((immediateMate_none_iff start.whiteTurn).mp chosen m z moves finish)
    | some entry => exact ⟨entry.1,entry.2,rfl⟩
  cases found : prepareMate? p with
  | some => rfl
  | none => have absent := (prepareMate_none_iff s.whiteTurn).mp found _ _ played
            simp [ready] at absent

end Chess.KRK
