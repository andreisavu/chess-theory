import ChessKingRookKing.Start
import ChessKingRookKing.KingReply

/-! Rook exposure and the return to the White-to-move strategy domain.
The turn-dependent distance comparison is from §3 of Marić, Janičić and
Maliković (2015), “Proving Correctness of a KRK Chess Endgame Strategy”. -/
namespace Chess.KRK

/-- White has one extra tempo to protect the rook when White moves first. -/
def rookExposed (turn : Color) (wk rook bk : Square) : Prop :=
  bk.kingDistance rook + (if turn = .white then 1 else 0) < wk.kingDistance rook

instance (turn wk rook bk) : Decidable (rookExposed turn wk rook bk) := by
  unfold rookExposed; infer_instance

/-- On Black's turn a non-exposed rook is beyond the king's reach or defended. -/
theorem rookSafe_of_not_exposed {w r k : Square} (separate : w ≠ r)
    (safe : ¬ rookExposed .black w r k) :
    (Piece.mk .black .king).attacksOnEmptyBoard k r = false ∨
    (Piece.mk .white .king).attacksOnEmptyBoard w r = true := by
  have distinct : w.file ≠ r.file ∨ w.rank ≠ r.rank := by
    cases w; cases r; simp_all; omega
  have le : w.kingDistance r ≤ k.kingDistance r := by simpa [rookExposed] using safe
  by_cases near : k.kingDistance r ≤ 1
  · right
    have both := Nat.max_le.mp (show max (fileGap w r) (rankGap w r) ≤ 1 from Nat.le_trans le near)
    have nonzero : fileGap w r + rankGap w r ≠ 0 := by unfold fileGap rankGap; omega
    simp [Piece.attacksOnEmptyBoard, both.1, both.2]
    omega
  · left
    change ¬ max (fileGap k r) (rankGap k r) ≤ 1 at near
    simp [Piece.attacksOnEmptyBoard]
    intro dx dy
    exact False.elim (near (Nat.max_le.mpr ⟨dx, dy⟩))

/-- Every legal reply to a safe rook position returns to the starting domain
with the same white pieces. Black may attack the rook on arrival. -/
theorem Placement.start_after_safe_reply {p next : Position} {w r k : Square} {m : Move}
    (h : Placement p.board w r k) (turn : p.turn = .black) (rights : p.castling = {})
    (noCapture : (p.play ⟨k,r,none⟩).isOk = false) (reply : p.play m = .ok next) :
    Start next ∧ Placement next.board w r m.to := by
  have blackRights (wing : CastlingSide) : p.castling.has .black wing = false := by
    cases wing <;> simp [rights, CastlingRights.has]
  have move := Position.loneKing_step (king := k) (turn ▸ (fun _ _ => h.onlyBlack)) (turn ▸ blackRights) reply
  have keepsRook : m.to ≠ r := by
    intro captured
    have eq : m = ⟨k,r,none⟩ := by
      have origin := move.origin
      have promo := move.noPromotion
      cases m; simp_all
    rw [← eq, reply] at noCapture
    contradiction
  have placed : Placement next.board w r m.to := by
    rw [move.board, turn]
    apply h.blackStep _ keepsRook
    intro taken
    exact Position.play_target_ne_king reply (taken ▸ h.whiteKing)
  exact ⟨⟨by simp [move.turn, turn, Color.opponent], move.preservesEmptyCastling rights,
    move.noEnPassant, Position.play_preserves_localConsistency reply, ⟨w,r,m.to,placed⟩⟩, placed⟩

/-- The paper's distance test discharges the rook-survival obligation in every
non-exposed Black-to-move position, including positions where Black gives chase. -/
theorem Placement.start_after_nonExposed_reply {p next : Position} {w r k : Square} {m : Move}
    (h : Placement p.board w r k) (turn : p.turn = .black) (rights : p.castling = {})
    (safe : ¬ rookExposed .black w r k) (reply : p.play m = .ok next) :
    Start next ∧ Placement next.board w r m.to := by
  have separate : w ≠ r := by rintro rfl; simpa [h.whiteRook] using h.whiteKing
  have noCapture := h.no_rook_capture turn (by intro wing; cases wing <;> simp [rights, CastlingRights.has])
    (rookSafe_of_not_exposed separate safe)
  exact h.start_after_safe_reply turn rights noCapture reply

/-- A legal White rook move changes exactly the rook square and passes the turn. -/
theorem Placement.after_whiteRook {p q : Position} {w src k : Square} {m : Move}
    (place : Placement p.board w src k) (turn : p.turn = .white) (rights : p.castling = {})
    (origin : m.source = src) (played : p.play m = .ok q) :
    Placement q.board w m.to k ∧ q.turn = .black ∧ q.castling = {} := by
  obtain ⟨board, black, noRights⟩ := Position.whiteRook_transition played turn rights
    (origin ▸ place.whiteRook)
  rw [origin] at board
  have post : Placement q.board w m.to k := by
    have ws : w ≠ src := by rintro rfl; simpa [place.whiteKing] using place.whiteRook
    have ks : k ≠ src := by rintro rfl; simpa [place.blackKing] using place.whiteRook
    have wd : w ≠ m.to := by
      intro e
      exact Position.play_target_ne_king played (e ▸ place.whiteKing)
    have kd : k ≠ m.to := fun e => Position.play_target_ne_king played (e ▸ place.blackKing)
    rw [board]
    refine ⟨?_, Board.place_same .., ?_, ?_⟩
    · simp [Board.place, ws, wd, place.whiteKing]
    · simp [Board.place, ks, kd, place.blackKing]
    · intro s sw sd sk
      by_cases old : s = src <;> simp [Board.place, sd, old, place.empty, sw, sk]; grind
  exact ⟨post, black, noRights⟩

end Chess.KRK
