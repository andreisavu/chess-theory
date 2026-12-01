import ChessKingRookKing.KingReply
import Chess.Outcome

namespace Chess.KRK

/-- Changing valid clocks preserves each legal Black reply, including a rook
capture. Its successor has exactly the adjusted clocks of the corresponding move. -/
theorem Placement.blackReply_withClocks {p q : Position} {w r k m}
    (h : Placement p.board w r k) (turn : p.turn = .black) (rights : p.castling = {})
    (ep : p.enPassant = none) (played : p.play m = .ok q) (half full : Nat)
    (positive : 0 < full) (elapsed : half ≤ 2 * (full - 1) + 1) :
    ({p with halfmove := half, fullmove := full} : Position).play m =
      .ok {q with halfmove := if (p.board m.to).isSome then 0 else half + 1, fullmove := full + 1} := by
  obtain ⟨valid,_⟩ := Position.locallyConsistent_and_hasLegalMove_of_play played
  let p' := {p with halfmove := half, fullmove := full}
  have valid' : p'.LocallyConsistent := valid.withClocks ep half full positive (by simpa [turn] using elapsed)
  have tr := Position.loneKing_step (fun _ _ occ side => h.onlyBlack occ (side.trans turn))
    (fun wing => by cases wing <;> simp [turn, rights, CastlingRights.has]) played
  obtain ⟨origin,promo,step,board,_,nextTurn,nextRights,nextEP⟩ := tr
  have move : m = ⟨k,m.to,none⟩ := by cases m; simp_all
  have target : (p.board m.to).any (fun pc => pc.color == .black || pc.kind == .king) = false := by
    cases occ : p.board m.to with
    | none => rfl
    | some pc =>
      have notKing : pc.kind ≠ .king := by
        intro eq
        exact Position.play_target_ne_king (c := pc.color) played (occ.trans (by cases pc; cases eq; rfl))
      have notBlack : pc.color ≠ .black := fun side => notKing (h.onlyBlack occ side).2
      simp [notKing, notBlack]
  let q' := {q with halfmove := if (p.board m.to).isSome then 0 else half + 1, fullmove := full + 1}
  have validQ : q'.LocallyConsistent := (Position.play_preserves_localConsistency played).withClocks
    nextEP _ _ (by omega) (by simp [nextTurn, turn, Color.opponent]; split <;> omega)
  have eq : ({p' with board := (p'.board.place k none).place m.to (some ⟨p'.turn,.king⟩)
                      turn := p'.turn.opponent, enPassant := none
                      halfmove := if (p'.board m.to).isSome then 0 else half + 1
                      fullmove := full + (if p'.turn == .black then 1 else 0)} : Position) = q' := by
    have kept := nextRights rights
    cases q
    clear move
    simp_all [q', p', Color.opponent]
  have result := p'.play_king_step k m.to rights (turn ▸ h.blackKing)
    (by simpa [p',turn] using target) step valid'
  rw [← eq] at validQ
  change p'.play m = .ok q'
  rw [← eq]
  simpa only [← move] using result validQ

/-- Changing valid clocks preserves Black's board status. Both directions
of move availability include captures, so mate and stalemate transfer too. -/
theorem Placement.blackStatus_withClocks {p : Position} {w r k}
    (h : Placement p.board w r k) (turn : p.turn = .black) (rights : p.castling = {})
    (ep : p.enPassant = none) (valid : p.LocallyConsistent) (half full : Nat)
    (positive : 0 < full) (elapsed : half ≤ 2 * (full - 1) + 1) :
    ({p with halfmove := half, fullmove := full} : Position).status = p.status := by
  let p' := {p with halfmove := half, fullmove := full}
  have valid' : p'.LocallyConsistent := valid.withClocks ep half full positive (by simpa [turn] using elapsed)
  have available : p'.hasLegalMove = p.hasLegalMove := by
    apply Bool.eq_iff_iff.mpr
    constructor
    · intro live
      obtain ⟨m,q,played⟩ := Position.exists_play_of_hasLegalMove live
      obtain ⟨pos,bound⟩ := valid.clockBounds
      have h' : Placement p'.board w r k := h
      have transferred := h'.blackReply_withClocks turn rights ep played p.halfmove p.fullmove
        pos (by simpa [turn] using bound)
      exact (Position.locallyConsistent_and_hasLegalMove_of_play transferred).2
    · intro live
      obtain ⟨m,q,played⟩ := Position.exists_play_of_hasLegalMove live
      exact (Position.locallyConsistent_and_hasLegalMove_of_play
        (h.blackReply_withClocks turn rights ep played half full positive elapsed)).2
  change p'.status = p.status
  simp only [Position.status, show p'.validate = .ok () from valid',
    show p.validate = .ok () from valid, available]
  rfl

end Chess.KRK
