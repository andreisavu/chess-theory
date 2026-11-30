import ChessKingRookKing.ApproachGeometry
import ChessKingRookKing.PlacementValidation
import ChessKingRookKing.KingReply
import ChessKingRookKing.Barrier
import Chess.Outcome

namespace Chess.KRK

private theorem Placement.whiteStep {b w r k d} (h : Placement b w r k) (dr : d ≠ r) (dk : d ≠ k) :
    Placement ((b.place w none).place d (some ⟨.white,.king⟩)) d r k := by
  have rw : r ≠ w := by rintro rfl; simpa [h.whiteKing] using h.whiteRook
  have kw : k ≠ w := by rintro rfl; simpa [h.whiteKing] using h.blackKing
  refine ⟨Board.place_same .., ?_, ?_, ?_⟩
  · simp [Board.place, dr.symm,rw,h.whiteRook]
  · simp [Board.place, dk.symm,kw,h.blackKing]
  · intro s sd sr sk
    by_cases sw : s = w <;> simp [Board.place, sd, sw, h.empty, sr, sk]; grind

private theorem Placement.blackStep {b w r k t} (h : Placement b w r k) (tw : t ≠ w) (tr : t ≠ r) :
    Placement ((b.place k none).place t (some ⟨.black,.king⟩)) w r t := by
  have wk : w ≠ k := by rintro rfl; simpa [h.blackKing] using h.whiteKing
  have rk : r ≠ k := by rintro rfl; simpa [h.blackKing] using h.whiteRook
  refine ⟨?_, ?_, Board.place_same .., ?_⟩
  · simp [Board.place, tw.symm,wk,h.whiteKing]
  · simp [Board.place, tr.symm,rk,h.whiteRook]
  · intro s sw sr st
    by_cases sk : s = k <;> simp [Board.place, st, sk, h.empty, sr, sw]; grind

/-- The next White-to-move checkpoint after Black plays to `target`. -/
structure ApproachReply (next : Position) (d rook bk target : Square) : Prop where
  /-- All three pieces survive at their specified squares. -/
  placement : Placement next.board d rook target
  /-- White still defends the rook. -/
  guarded : next.board.attacksFrom d rook = true
  /-- Black stays inside both rook barriers. -/
  sameRoom : SameRoom rook bk target
  /-- The target of the king approach stays fixed. -/
  sameCorner : criticalSquare rook target = criticalSquare rook bk
  /-- White now needs two empty-board king steps to reach the corner. -/
  distance : d.kingDistance (criticalSquare rook target) = 2
  /-- White has the move at the checkpoint. -/
  whiteTurn : next.turn = .white
  /-- Neither side has castling rights. -/
  noCastling : next.castling = {}
  /-- The checkpoint passes position validation. -/
  consistent : next.LocallyConsistent

/-- One diagonal king approach guards the rook and makes the distance to the
near corner drop from three to two, through every legal Black reply. A second
square in the box suffices for mobility; no legal-move witness is required. -/
theorem kingApproach_progress {p : Position} {w r k : Square}
    (place : Placement p.board w r k) (turn : p.turn = .white)
    (rights : p.castling = {}) (valid : p.LocallyConsistent)
    (x : BehindOnAxis w.file r.file k.file) (y : BehindOnAxis w.rank r.rank k.rank)
    (space : ∃ other, SameRoom r k other ∧ other ≠ k) :
    let d := approachSquare w r
    ∃ q, p.play ⟨w,d,none⟩ = .ok q ∧ q.status = .playable ∧
      w.kingDistance (criticalSquare r k) = 3 ∧
      ∀ m next, q.play m = .ok next →
        ApproachReply next d r k m.to := by
  intro d
  obtain ⟨step,guarded,far,df,dr,kf,kr,startDist,endDist⟩ := approach_geometry x y
  have dw : d ≠ w := by
    intro e
    change d.kingDistance _ = 2 at endDist
    rw [e, startDist] at endDist
    contradiction
  have dk : d ≠ k := by intro e; change 1 < fileGap d k at far; simp [e,fileGap] at far
  let q : Position := {p with board := (p.board.place w none).place d (some ⟨.white,.king⟩)
                              turn := .black, enPassant := none, halfmove := p.halfmove+1}
  have post : Placement q.board d r k := place.whiteStep (fun e => df (congrArg Square.file e)) dk
  obtain ⟨pos, clock⟩ := valid.clockBounds
  simp [turn] at clock
  have qvalid := post.valid_off_lines far kf.symm kr.symm rights rfl pos (by
    change p.halfmove+1 ≤ 2*(p.fullmove-1)+1; omega)
  have play := Position.play_quiet_king p w d rights (turn ▸ place.whiteKing)
    (place.empty d dw (fun e => df (congrArg Square.file e)) dk) (turn ▸ step) valid
  simp only [turn, Color.opponent] at play
  refine ⟨q, play qvalid, ?_, startDist, ?_⟩
  · obtain ⟨other, inside, ne⟩ := space
    obtain ⟨t, same, flight⟩ := adjacentFlight inside ne
    have transfer {a b c z : Fin 8} (h : BehindOnAxis a b c) (s : SameSide b c z) : BehindOnAxis a b z := by
      unfold BehindOnAxis SameSide at *; omega
    obtain ⟨_,_,farT,_,_,tf,tr,_,_⟩ := approach_geometry (transfer x same.1) (transfer y same.2)
    have td : t ≠ d := by intro e; change 1 < fileGap d t at farT; simp [e,fileGap] at farT
    have tk : t ≠ k := by intro e; simp [e,Piece.attacksOnEmptyBoard,fileGap,rankGap] at flight
    let z : Position := {q with board := (q.board.place k none).place t (some ⟨.black,.king⟩)
                                turn := .white, enPassant := none, halfmove := q.halfmove+1
                                fullmove := q.fullmove+1}
    have zp : Placement z.board d r t := post.blackStep td (fun e => tf (congrArg Square.file e))
    have zv := zp.valid_off_lines farT tf.symm tr.symm rights rfl (by change 0 < p.fullmove+1; omega)
      (by change p.halfmove+1+1 ≤ 2*(p.fullmove+1-1)+0; omega)
    have escape : q.play ⟨k,t,none⟩ = .ok z := Position.play_quiet_king q k t rights post.blackKing
      (post.empty t td (fun e => tf (congrArg Square.file e)) tk) flight qvalid zv
    have live := (Position.locallyConsistent_and_hasLegalMove_of_play escape).2
    simp [Position.status, show q.validate = .ok () from qvalid, live]
    rfl
  · intro m next reply
    have noRights (wing : CastlingSide) : q.castling.has .black wing = false := by
      cases wing <;> simp [q, rights, CastlingRights.has]
    have noCapture := post.no_rook_capture rfl noRights (.inr guarded)
    have barrier (line : RookLine) (off : line.coord k ≠ line.coord r)
        (whiteOff : line.coord d ≠ line.coord r) := rook_barrier line k r (p := q) rfl
      (fun _ _ => post.onlyBlack) noRights post.whiteRook off
      (fun s eq sr => post.empty s (fun e => whiteOff (e ▸ eq)) sr (fun e => off (e ▸ eq)))
      noCapture reply
    obtain ⟨_,_,fileSide⟩ := barrier .file kf df
    obtain ⟨_,_,rankSide⟩ := barrier .rank kr dr
    have inside : SameRoom r k m.to := ⟨fileSide,rankSide⟩
    have corner := criticalSquare_eq_of_sameRoom inside
    have transition := Position.loneKing_step (pos := q) (king := k) (fun _ _ => post.onlyBlack) noRights reply
    have kept : Placement next.board d r m.to := by
      rw [transition.board]
      apply post.blackStep
      · intro e; exact Position.play_target_ne_king reply (e ▸ post.whiteKing)
      · intro e; rw [e] at fileSide; rcases fileSide with h | h <;> omega
    exact ⟨kept, kept.rook_defended guarded, inside, corner, corner ▸ endDist,
      transition.turn, transition.preservesEmptyCastling rights, Position.play_preserves_localConsistency reply⟩

end Chess.KRK
