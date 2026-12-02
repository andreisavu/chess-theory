import ChessKingRookKing.BasicSmallRoom
import ChessKingRookKing.BasicCandidateSound
import ChessKingRookKing.LargeRoomCandidates

namespace Chess.KRK

private theorem available_at_landing {p : Position} {w r k : Square} (s : Start p)
    (h : Placement p.board w r k) (large : 3 < progressRank p / 15)
    (file : k.file ≠ r.file) (rank : k.rank ≠ r.rank) (safe : ¬rookExposed .white w r k)
    (shape : rookDivides w r k = true ∨ k.neighbors.any (lPattern w r) = true) :
    (selectSqueeze? p).isSome = true ∨ (selectKingManeuver? p).isSome = true := by
  rw [h.progressRank_div] at large
  have ok := ((start_iff_admissible h s.whiteTurn s.noCastling s.noEnPassant).mp s).1
  rcases largeRoom_basic_candidate large file.symm rank.symm safe ok shape with king | rook
  · exact .inr (king_available_of_dividing_step s h large king)
  · exact .inl (squeeze_available_of_slide s h rook)

/-- After a basic round in a larger room there is always another basic
move available. Neither rook recovery rule can displace that move in the
full strategy. The strategy still checks its two mating rules first. -/
theorem BasicRound.large_landing_available {p next kind} (round : BasicRound p kind next)
    (large : 3 < progressRank next / 15) :
    (selectSqueeze? next).isSome = true ∨ (selectKingManeuver? next).isSome = true := by
  obtain ⟨w,r,k,h⟩ := round.start.pieces
  obtain ⟨m,q,reply,choice,legal⟩ := round.moves
  have turn := round.start.whiteTurn
  have rights := round.start.noCastling
  cases choice with
  | squeeze found =>
    have result := (selectSqueeze_progress h turn rights found).2.2.2 reply next legal
    obtain ⟨divides,safe⟩ := selectSqueeze_divides_nonExposed h turn rights found reply next legal
    have off {a b c : Fin 8} (side : SameSide a b c) : c ≠ a := by
      rcases side with h | h <;> omega
    have valid := (round.strategy_round (fun _ => m)).1
    exact available_at_landing valid result.placement large
      (off result.sameRoom.1) (off result.sameRoom.2) safe (.inl divides)
  | king _ found =>
    obtain ⟨valid,kept⟩ := (selectKingManeuver_survival h turn rights found).2.2 reply next legal
    obtain ⟨file,rank⟩ := selectKingManeuver_offLines_after_reply h turn rights found reply next legal
    have safe := (selectKingManeuver_replyGeometry h turn rights found reply next legal).1
    apply available_at_landing valid kept large file rank safe
    obtain ⟨played,classified,_⟩ := selectKingManeuver_priority h turn found
    obtain ⟨origin,before,small,live⟩ := kingRule_guards classified
    obtain ⟨post,black,keptRights⟩ := h.after_whiteKing turn rights origin played
    cases divides : rookDivides m.to r k with
    | true => exact .inl (post.divides_after_reply black keptRights divides before legal)
    | false =>
      right
      have pattern : lPattern m.to r k = true := by
        cases pat : lPattern m.to r k with
        | true => rfl
        | false =>
          simp [kingRule?, kingRuleForStatus?,guard,origin,before,small,live,divides,pat] at classified
          contradiction
      have trans := Position.loneKing_step (fun _ _ occ side => post.onlyBlack occ (side.trans black))
        (fun wing => by cases wing <;> simp [black,keptRights,CastlingRights.has]) legal
      have forward := (mem_neighbors_iff_kingStep .black k reply.to).mpr (black ▸ trans.step)
      have reverse : k ∈ reply.to.neighbors := by
        simpa [Square.neighbors,Square.mem_all,Square.kingDistance,fileGap,rankGap,Nat.add_comm] using forward
      exact List.any_eq_true.mpr ⟨k,reverse,pattern⟩

end Chess.KRK
