import ChessKingRookKing.BasicCandidateSound
import ChessKingRookKing.BasicRun
import ChessKingRookKing.KingBlockGeometry

namespace Chess.KRK

private theorem classify_large {w r k m} {q : Position} (large : 3 < room r k)
    (origin : m.source = w) (live : q.status = .playable) :
    kingRule? w r k m q = largeKingRule w r k m.to := by
  simp [kingRule?, kingRuleForStatus?,largeKingRule,smallRoomKingStep,large,origin,live]

private theorem candidate_iff {w r k d rule} : (rule,d) ∈ largeKingCandidates w r k ↔
    d ∈ w.neighbors ∧ largeKingRule w r k d = some rule ∧ admissible d r k = true ∧
      hasFlight d r k = true := by
  simp [largeKingCandidates,List.mem_filterMap,Option.bind_eq_some_iff,guard]
  grind

private theorem best_of_minimal {w r k d rule} (mem : (rule,d) ∈ largeKingCandidates w r k)
    (minimal : ∀ e ∈ largeKingCandidates w r k, rule.priority ≤ e.1.priority) :
    d ∈ bestLargeKingSteps w r k := by
  let f := fun e : KingRule × Square => e.1.priority
  have present := List.isSome_minOn?_of_mem (f := f) mem
  obtain ⟨best,found⟩ := Option.isSome_iff_exists.mp present
  have lower := List.apply_get_minOn?_le_of_mem (f := f) mem
  have upper := minimal best (List.minOn?_mem found)
  have eq : rule.priority = best.1.priority := Nat.le_antisymm upper (by simpa [found,f] using lower)
  dsimp [f] at found
  simp only [bestLargeKingSteps,found,List.mem_map,List.mem_filter]
  exact ⟨(rule,d),⟨mem,beq_iff_eq.mpr eq⟩,rfl⟩

private theorem admissible_after_king {q : Position} {d r k : Square} (post : Placement q.board d r k)
    (valid : q.LocallyConsistent) (black : q.turn = .black) (file : r.file ≠ k.file)
    (rank : r.rank ≠ k.rank) : admissible d r k = true := by
  have safe := valid.previousMover_not_inCheck
  rw [black] at safe
  change q.inCheck .white = false at safe
  have quiet : q.board.attacksFrom k d = false := by
    cases atk : q.board.attacksFrom k d with
    | false => rfl
    | true => have hit := Position.inCheck_of_attacksFrom post.whiteKing post.blackKing atk
              simp_all
  have apart : (Piece.mk .white .king).attacksOnEmptyBoard d k = false := by
    have rev : (Piece.mk .black .king).attacksOnEmptyBoard k d = false := by
      simpa [Board.attacksFrom,post.blackKing,PieceKind.isSlider] using quiet
    have dx : fileGap d k = fileGap k d := Nat.add_comm _ _
    have dy : rankGap d k = rankGap k d := Nat.add_comm _ _
    simpa only [Piece.attacksOnEmptyBoard,dx,dy] using rev
  have dr : d ≠ r := by rintro rfl; simpa [post.whiteRook] using post.whiteKing
  have dk : d ≠ k := by rintro rfl; simpa [post.blackKing] using post.whiteKing
  have rk : r ≠ k := by rintro rfl; exact file rfl
  simp [admissible,dr,dk,rk,apart,file,rank]

/-- Consume one real king round from a checked block. The legal Black
reply witnesses playability and is included among the tested flights. -/
theorem BasicRound.kingBlock_step {p next rule w r k n limit} (round : BasicRound p (.king rule) next)
    (h : Placement p.board w r k) (large : 3 < progressRank p / 15)
    (file : r.file ≠ k.file) (rank : r.rank ≠ k.rank)
    (check : kingBlockBelow limit r (n+1) w k = true) :
    ∃ d t, Placement next.board d r t ∧ r.file ≠ t.file ∧ r.rank ≠ t.rank ∧
      kingBlockBelow limit r n d t = true := by
  rw [h.progressRank_div] at large
  obtain ⟨m,q,reply,choice,legal⟩ := round.moves
  cases choice with
  | king noSq selected =>
    have s := round.start
    obtain ⟨played,classified,priority⟩ := selectKingManeuver_priority h s.whiteTurn selected
    obtain ⟨origin,step⟩ := selected_king_step h s.whiteTurn s.noCastling selected
    obtain ⟨post,black,rights⟩ := h.after_whiteKing s.whiteTurn s.noCastling origin played
    obtain ⟨valid,kept⟩ := (selectKingManeuver_survival h s.whiteTurn s.noCastling selected).2.2 reply next legal
    have lands := ((start_iff_admissible kept valid.whiteTurn valid.noCastling valid.noEnPassant).mp valid).1
    have flight := Position.loneKing_step (fun _ _ occ side => post.onlyBlack occ (side.trans black))
      (fun wing => by cases wing <;> simp [black,rights,CastlingRights.has]) legal
    have neighbor := (mem_neighbors_iff_kingStep .black k reply.to).mpr (black ▸ flight.step)
    have live := (kingRule_guards classified).2.2.2
    rw [classify_large large origin live] at classified
    have mem := candidate_iff.mpr ⟨(mem_neighbors_iff_kingStep .white w m.to).mpr step,classified,
      admissible_after_king post (Position.play_preserves_localConsistency played) black file rank,
      List.any_eq_true.mpr ⟨reply.to,neighbor,lands⟩⟩
    have best := best_of_minimal mem (by
      rintro ⟨other,d⟩ member
      obtain ⟨near,cls,ok,canFly⟩ := candidate_iff.mp member
      obtain ⟨after,play,live'⟩ := king_step_live s h ((mem_neighbors_iff_kingStep .white w d).mp near) ok canFly
      exact priority _ _ _ play ((classify_large large rfl live').trans cls))
    have noSlide : hasSqueezeSlide w r k = false := by
      cases slide : hasSqueezeSlide w r k with
      | false => rfl
      | true => have someSq := squeeze_available_of_slide s h slide
                simp [noSq] at someSq
    simp only [kingBlockBelow,Nat.not_le_of_lt large,decide_false,noSlide,Bool.false_or] at check
    have nextCheck := List.all_eq_true.mp (List.all_eq_true.mp check m.to best) reply.to neighbor
    obtain ⟨offF,offR⟩ := selectKingManeuver_offLines_after_reply h s.whiteTurn s.noCastling selected reply next legal
    exact ⟨m.to,reply.to,kept,offF.symm,offR.symm,by simpa [lands] using nextCheck⟩

end Chess.KRK
