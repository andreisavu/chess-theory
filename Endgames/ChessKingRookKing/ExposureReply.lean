import ChessKingRookKing.RookSafety

namespace Chess.KRK

/-- One black king step can shorten its distance to any square by at most one. -/
theorem kingDistance_le_after_step {k t d : Square}
    (step : (Piece.mk .black .king).attacksOnEmptyBoard k t = true) :
    k.kingDistance d ≤ t.kingDistance d + 1 := by
  simp only [Piece.attacksOnEmptyBoard, Bool.and_eq_true, decide_eq_true_eq] at step
  obtain ⟨⟨dx,dy⟩,_⟩ := step
  have fx : fileGap k d ≤ fileGap t d + 1 := by unfold fileGap at *; omega
  have ry : rankGap k d ≤ rankGap t d + 1 := by unfold rankGap at *; omega
  unfold Square.kingDistance
  omega

/-- If White can reach the rook at least as fast as Black before Black
moves, White still has time to protect it when the turn passes back. -/
theorem Placement.nonExposed_after_reply {p next : Position} {w r k : Square} {m : Move}
    (h : Placement p.board w r k) (black : p.turn = .black) (rights : p.castling = {})
    (safe : ¬rookExposed .black w r k) (reply : p.play m = .ok next) :
    ¬rookExposed .white w r m.to := by
  have step := Position.loneKing_step (fun _ _ occ side => h.onlyBlack occ (side.trans black))
    (fun wing => by cases wing <;> simp [black,rights,CastlingRights.has]) reply
  have bound := kingDistance_le_after_step (d := r) (black ▸ step.step)
  simp [rookExposed] at safe ⊢
  omega

end Chess.KRK
