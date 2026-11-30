import ChessKingRookKing.WhiteClocks
import ChessKingRookKing.ReplyClocks
import ChessKingRookKing.ImmediateMate

namespace Chess.KRK

/-- Every legal White candidate retains its board status under a valid change
of starting clocks. This includes checks with an escape, stalemates and mates. -/
theorem Start.successorStatus_withClocks {p q : Position} {m} (start : Start p)
    (played : p.play m = .ok q) (half full : Nat) (positive : 0 < full)
    (elapsed : half ≤ 2 * (full - 1)) :
    ({q with halfmove := half + 1, fullmove := full} : Position).status = q.status := by
  obtain ⟨w,r,k,h⟩ := start.pieces
  obtain ⟨black,ep,rights,w',r',post⟩ := h.after_whiteMove start.whiteTurn start.noCastling played
  exact post.blackStatus_withClocks black rights ep (Position.play_preserves_localConsistency played)
    _ _ positive (by omega)

private theorem find_congr_on {xs : List α} {p q : α → Bool} (agree : ∀ x ∈ xs, p x = q x) :
    xs.find? p = xs.find? q := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.find?_cons, agree x (by simp)]
    rw [ih (fun y mem => agree y (by simp [mem]))]

/-- The immediate-mate selector chooses the same move and corresponding
successor at any valid clock setting. Absence of mate in one transfers as well. -/
theorem Start.immediateMate_withClocks {p : Position} (start : Start p)
    (half full : Nat) (positive : 0 < full) (elapsed : half ≤ 2 * (full - 1)) :
    immediateMate? {p with halfmove := half, fullmove := full} =
      (immediateMate? p).map (fun (m,q) => (m,{q with halfmove := half + 1, fullmove := full})) := by
  let late := {p with halfmove := half, fullmove := full}
  have turn : late.turn = .white := start.whiteTurn
  change immediateMate? late = _
  simp only [immediateMate?, turn, start.whiteTurn, ↓reduceIte]
  rw [start.whiteLegalMoves_withClocks half full positive elapsed, List.find?_map]
  congr 1
  apply find_congr_on
  rintro ⟨m,q⟩ mem
  simp [start.successorStatus_withClocks (Position.mem_legalMoves_iff.mp mem)
    half full positive elapsed]

end Chess.KRK
