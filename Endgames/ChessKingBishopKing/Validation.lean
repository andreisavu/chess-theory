import ChessKingBishopKing.Placement

namespace Chess.KBK

private theorem inventory {b : Board} {w r k side} (layout : b = board side w k (some r))
    (rw : r ≠ w) (kw : k ≠ w) (kr : k ≠ r) (c : Color) :
    (Square.all.filterMap fun s => (b s).filter (·.color == c)).Perm
      (([⟨side,.king⟩, ⟨side,.bishop⟩, ⟨side.opponent,.king⟩] : List Piece).filter (·.color == c)) := by
  have wk : b w = some ⟨side,.king⟩ := by simp [layout,board]
  have kn : b r = some ⟨side,.bishop⟩ := by simp [layout,board,rw,kr.symm]
  have bk : b k = some ⟨side.opponent,.king⟩ := by simp [layout,board,kw]
  have empty (s) (sw : s ≠ w) (sr : s ≠ r) (sk : s ≠ k) : b s = none := by
    simp [layout,board,sw,sk,Ne.symm sr]
  have unw : Square.all.Nodup := by decide
  let ws := Square.all.erase w
  let rs := ws.erase r
  let rest := rs.erase k
  have hr : r ∈ ws := (List.mem_erase_of_ne rw).2 (Square.mem_all _)
  have hk : k ∈ rs := (List.mem_erase_of_ne kr).2 ((List.mem_erase_of_ne kw).2 (Square.mem_all _))
  have perm : Square.all.Perm (w :: r :: k :: rest) :=
    (List.perm_cons_erase (Square.mem_all w)).trans (.cons w ((List.perm_cons_erase hr).trans
      (.cons r (List.perm_cons_erase hk))))
  let f := fun s => (b s).filter (·.color == c)
  have empty : rest.filterMap f = [] := by
    apply List.filterMap_eq_nil_iff.mpr
    intro s mem
    have mr := List.mem_of_mem_erase mem
    have mw := List.mem_of_mem_erase mr
    have off := empty s (by rintro rfl; exact unw.not_mem_erase mw)
      (by rintro rfl; exact (unw.erase w).not_mem_erase mr)
      (by rintro rfl; exact ((unw.erase w).erase r).not_mem_erase mem)
    simp [f, off]
  have result := perm.filterMap f
  simp only [List.filterMap_cons, empty] at result
  cases side <;> cases c <;> simpa +decide [f,wk,kn,bk,Option.filter,List.filter,
    Color.opponent,show (Color.black == .white) = false by decide,
    show (Color.white == .black) = false by decide] using result

/-- The king's escape keeps the same three pieces. Validate its successor
using the material inventory, the clocks and the moving king's safety. -/
theorem validFlight {p : Position} {w r k side} (layout : p.board = board side w k (some r))
    (rw : r ≠ w) (kw : k ≠ w) (kr : k ≠ r) (rights : p.castling = {}) (ep : p.enPassant = none)
    (positive : 0 < p.fullmove)
    (elapsed : p.halfmove ≤ 2 * (p.fullmove - 1) + (if p.turn == .black then 1 else 0))
    (safe : p.inCheck p.turn.opponent = false) : p.LocallyConsistent := by
  apply Position.locallyConsistent_of_pawnless rights ep positive elapsed
  · intro c
    have inv := inventory layout rw kw kr c
    have kings := (inv.filter (·.kind == .king)).length_eq
    have pawns := (inv.filter (·.kind == .pawn)).length_eq
    have total := inv.length_eq
    cases side <;> cases c <;> exact ⟨kings, pawns, total ▸ by decide⟩
  · intro s
    rw [layout]
    simp only [board]
    repeat' split
    all_goals rfl
  · exact safe

end Chess.KBK
