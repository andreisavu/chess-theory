import ChessKingRookKing.WhiteClocks
import ChessKingRookKing.ReplyClocks
import ChessKingRookKing.RookCapture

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

private theorem ready_transfer {p : Position} {w r k} (h : Placement p.board w r k)
    (black : p.turn = .black) (rights : p.castling = {}) (ep : p.enPassant = none)
    (valid : p.LocallyConsistent) (half full : Nat) (positive : 0 < full)
    (elapsed : half ≤ 2 * (full - 1) + 1) (ready : readyToMate p = true) :
    readyToMate {p with halfmove := half, fullmove := full} = true := by
  let late := {p with halfmove := half, fullmove := full}
  have latePlace : Placement late.board w r k := h
  have noCapture : (p.play ⟨k,r,none⟩).isOk = false := by
    cases result : p.play ⟨k,r,none⟩ with
    | error => rfl
    | ok next =>
      have failed := h.not_readyToMate_of_rookCapture black rights result rfl
      simp [ready] at failed
  obtain ⟨_,live,allReplies⟩ := readyToMate_iff.mp ready
  apply readyToMate_iff.mpr
  refine ⟨black, (h.blackStatus_withClocks black rights ep valid half full positive elapsed).trans live, ?_⟩
  intro m next reply
  obtain ⟨pos,bound⟩ := valid.clockBounds
  have original := latePlace.blackReply_withClocks black rights ep reply p.halfmove p.fullmove pos
    (by simpa [black] using bound)
  obtain ⟨start,_⟩ := h.start_after_safe_reply black rights noCapture original
  obtain ⟨finish,endPos,found⟩ := allReplies _ _ original
  obtain ⟨nextPos,nextBound⟩ := (Position.play_preserves_localConsistency reply).clockBounds
  have white : next.turn = .white := start.whiteTurn
  have same := start.immediateMate_withClocks next.halfmove next.fullmove nextPos (by simpa [white] using nextBound)
  rw [found] at same
  exact ⟨finish,_,same⟩

/-- Every Black reply permits mate in one at one valid clock setting exactly
when every reply permits it at the other setting. -/
theorem Placement.readyToMate_withClocks {p : Position} {w r k} (h : Placement p.board w r k)
    (black : p.turn = .black) (rights : p.castling = {}) (ep : p.enPassant = none)
    (valid : p.LocallyConsistent) (half full : Nat) (positive : 0 < full)
    (elapsed : half ≤ 2 * (full - 1) + 1) :
    readyToMate {p with halfmove := half, fullmove := full} = readyToMate p := by
  apply Bool.eq_iff_iff.mpr
  constructor
  · let late := {p with halfmove := half, fullmove := full}
    have latePlace : Placement late.board w r k := h
    have ok : late.LocallyConsistent := valid.withClocks ep _ _ positive (by simpa [black] using elapsed)
    obtain ⟨pos,bound⟩ := valid.clockBounds
    exact ready_transfer latePlace black rights ep ok _ _ pos (by simpa [black] using bound)
  · exact ready_transfer h black rights ep valid half full positive elapsed

/-- Changing valid clocks preserves the first legal mate-in-two preparation,
including its absence when Black has a defense to each candidate. -/
theorem Start.prepareMate_withClocks {p : Position} (start : Start p)
    (half full : Nat) (positive : 0 < full) (elapsed : half ≤ 2 * (full - 1)) :
    prepareMate? {p with halfmove := half, fullmove := full} =
      (prepareMate? p).map (fun (m,q) => (m,{q with halfmove := half + 1, fullmove := full})) := by
  let late := {p with halfmove := half, fullmove := full}
  have turn : late.turn = .white := start.whiteTurn
  change prepareMate? late = _
  simp only [prepareMate?, turn, start.whiteTurn, ↓reduceIte]
  rw [start.whiteLegalMoves_withClocks half full positive elapsed, List.find?_map]
  congr 1
  apply find_congr_on
  rintro ⟨m,q⟩ mem
  have played := Position.mem_legalMoves_iff.mp mem
  obtain ⟨w,r,k,h⟩ := start.pieces
  obtain ⟨black,ep,rights,w',r',post⟩ := h.after_whiteMove start.whiteTurn start.noCastling played
  exact post.readyToMate_withClocks black rights ep (Position.play_preserves_localConsistency played)
    _ _ positive (by omega)

end Chess.KRK
