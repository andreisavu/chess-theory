import ChessKingRookKing.Placement
import Chess.Move

namespace Chess.KRK

theorem Placement.no_rook_capture {q : Position} {wk rook bk : Square}
    (place : Placement q.board wk rook bk) (turn : q.turn = .black)
    (rights : ∀ wing, q.castling.has .black wing = false)
    (rookSafe : (Piece.mk .black .king).attacksOnEmptyBoard bk rook = false ∨
      (Piece.mk .white .king).attacksOnEmptyBoard wk rook = true) :
    (q.play ⟨bk, rook, none⟩).isOk = false := by
  cases capture : q.play ⟨bk, rook, none⟩ with
  | error msg => rfl
  | ok next =>
    obtain ⟨_, _, step, board, safe, _, _⟩ := Position.loneKing_step
      (king := bk) (fun _ _ h side => place.onlyBlack h (side.trans turn))
      (turn ▸ rights) capture
    rw [turn] at step board safe
    rcases rookSafe with far | defended
    · simp [far] at step
    have kings : wk ≠ bk := by intro h; simpa [h, place.blackKing] using place.whiteKing
    have separate : wk ≠ rook := by intro h; simpa [h, place.whiteRook] using place.whiteKing
    have atWhite : next.board wk = some ⟨.white, .king⟩ := by
      simp [board, Board.place, kings, separate, place.whiteKing]
    have atBlack : next.board rook = some ⟨.black, .king⟩ := by simp [board]
    have check := Position.inCheck_of_attacksFrom atBlack atWhite (by
      simp [Board.attacksFrom, atWhite, PieceKind.isSlider, defended])
    simp [safe] at check

end Chess.KRK
