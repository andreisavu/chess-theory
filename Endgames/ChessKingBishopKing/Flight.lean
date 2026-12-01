import ChessKingBishopKing.Placement

namespace Chess.KBK

/-- King and bishop geometry is independent of piece color. -/
abbrev kingStep := (Piece.mk .white .king).attacksOnEmptyBoard
/-- A bishop attack on an empty board. -/
abbrev diagonal := (Piece.mk .white .bishop).attacksOnEmptyBoard

private def escapes (b n a : Square) := !diagonal n b || kingStep a b || a == b ||
  b.neighbors.any fun d => kingStep b d && d != b && d != n && d != a && !kingStep a d && !diagonal n d

private def checked (b : Square) := Square.all.all fun n =>
  !diagonal n b || Square.all.all (escapes b n)

set_option maxHeartbeats 8000000 in
private theorem allChecked : Square.all.all checked = true := by decide +kernel

/-- A bishop checking a separated king leaves an empty neighboring square
outside both attackers' ranges. This checks local geometry only. -/
theorem flight {a b n : Square} (apart : kingStep a b = false) (ab : a ≠ b)
    (check : diagonal n b = true) :
    ∃ d, kingStep b d = true ∧ d ≠ b ∧ d ≠ n ∧ d ≠ a ∧
      kingStep a d = false ∧ diagonal n d = false := by
  have row := List.all_eq_true.mp allChecked b (Square.mem_all _)
  have col := List.all_eq_true.mp row n (Square.mem_all _)
  simp [check] at col
  have found := col a (Square.mem_all _)
  simp [escapes,check,apart,ab,List.any_eq_true] at found
  grind

end Chess.KBK
