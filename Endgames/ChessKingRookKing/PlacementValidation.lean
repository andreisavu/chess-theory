import ChessKingRookKing.Placement
import Chess.Validation

namespace Chess.KRK

private theorem Placement.inventory {b w r k} (h : Placement b w r k) (c : Color) :
    (Square.all.filterMap fun s => (b s).filter (·.color == c)).Perm
      (([⟨.white,.king⟩, ⟨.white,.rook⟩, ⟨.black,.king⟩] : List Piece).filter (·.color == c)) := by
  have rw : r ≠ w := by rintro rfl; simpa [h.whiteKing] using h.whiteRook
  have kw : k ≠ w := by rintro rfl; simpa [h.whiteKing] using h.blackKing
  have kr : k ≠ r := by rintro rfl; simpa [h.whiteRook] using h.blackKing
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
    have off := h.empty s (by rintro rfl; exact unw.not_mem_erase mw)
      (by rintro rfl; exact (unw.erase w).not_mem_erase mr)
      (by rintro rfl; exact ((unw.erase w).erase r).not_mem_erase mem)
    simp [f, off]
  have result := perm.filterMap f
  simp only [List.filterMap_cons, empty] at result
  cases c <;> simpa +decide [f, h.whiteKing, h.whiteRook, h.blackKing,
    Option.filter, List.filter, show (Color.black == .white) = false by decide,
    show (Color.white == .black) = false by decide] using result

/-- For exact KRK material and ordinary metadata, only the previous mover's
king safety remains to be checked by the local validator. -/
theorem Placement.valid_of_safe {p : Position} {w r k} (h : Placement p.board w r k)
    (rights : p.castling = {}) (ep : p.enPassant = none) (positive : 0 < p.fullmove)
    (elapsed : p.halfmove ≤ 2 * (p.fullmove - 1) + (if p.turn == .black then 1 else 0))
    (safe : p.inCheck p.turn.opponent = false) : p.LocallyConsistent := by
  have occupants (s : Square) := h.empty s
  apply Position.locallyConsistent_of_pawnless rights ep positive elapsed
  · intro c
    have inv := h.inventory c
    have kings := (inv.filter (·.kind == .king)).length_eq
    have pawns := (inv.filter (·.kind == .pawn)).length_eq
    have total := inv.length_eq
    cases c <;> exact ⟨kings, pawns, total ▸ by decide⟩
  · intro s
    by_cases sw : s = w <;> by_cases sr : s = r <;> by_cases sk : s = k <;>
      simp_all [h.whiteKing, h.whiteRook, h.blackKing]
  · exact safe

/-- Neither king is in check when their files are at least two apart and Black
is off both rook lines. The white king may occupy any square satisfying those gaps. -/
theorem Placement.valid_off_lines {p : Position} {w r k} (h : Placement p.board w r k)
    (far : 1 < fileGap w k) (file : r.file ≠ k.file) (rank : r.rank ≠ k.rank)
    (rights : p.castling = {}) (ep : p.enPassant = none) (positive : 0 < p.fullmove)
    (elapsed : p.halfmove ≤ 2 * (p.fullmove - 1) + (if p.turn == .black then 1 else 0)) :
    p.LocallyConsistent := by
  have occupants (s : Square) := h.empty s
  apply h.valid_of_safe rights ep positive elapsed
  have gaps : fileGap r k ≠ 0 ∧ rankGap r k ≠ 0 := by
      unfold fileGap rankGap; constructor <;> omega
  have rev : 1 < fileGap k w := by unfold fileGap at *; omega
  have wk : w ≠ k := by rintro rfl; simp [fileGap] at far
  have wr : w ≠ r := by rintro rfl; simpa [h.whiteKing] using h.whiteRook
  have rk : r ≠ k := fun e => file (congrArg Square.file e)
  cases turn : p.turn <;>
    apply List.any_eq_false.mpr <;> intro king _ <;>
    by_cases kw : king = w <;> by_cases kk : king = k <;> by_cases kr : king = r <;>
    simp_all [h.whiteKing, h.whiteRook, h.blackKing, Board.attacked, Color.opponent] <;>
    intro s _ <;>
    change ((_ && p.board.attacksFrom s _) = false) <;>
    by_cases sw : s = w <;> by_cases sr : s = r <;> by_cases sk : s = k <;>
    simp_all [Board.attacksFrom, h.whiteKing, h.whiteRook, h.blackKing, Piece.attacksOnEmptyBoard] <;> omega

end Chess.KRK
