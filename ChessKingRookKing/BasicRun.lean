import ChessKingRookKing.WaitingRank

namespace Chess.KRK

/-- The basic moves in the published progress argument: a squeeze, an
approach, or a king move that keeps the room. -/
inductive BasicKind where
  /-- A rook move chosen by the squeeze selector. -/
  | squeeze
  /-- One of the four selected king maneuvers. -/
  | king (rule : KingRule)
  deriving DecidableEq

/-- A basic selector and the particular White move and board it returned.
A king move has priority only after the squeeze selector declines. -/
inductive BasicChoice (p : Position) : BasicKind → Move → Position → Prop where
  /-- A qualifying squeeze was found. -/
  | squeeze {m q} (selected : selectSqueeze? p = some (m,q)) : BasicChoice p .squeeze m q
  /-- With no squeeze available, the selector chose this king maneuver. -/
  | king {rule m q} (noSqueeze : selectSqueeze? p = none)
      (selected : selectKingManeuver? p = some (rule,m,q)) : BasicChoice p (.king rule) m q

/-- One round of the fixed strategy's basic phase, including one arbitrary
legal Black defense. The two mating priorities have both declined. -/
structure BasicRound (p : Position) (kind : BasicKind) (next : Position) : Prop where
  /-- The round starts at an admitted White board. -/
  start : Start p
  /-- There is no immediately mating move. -/
  noMate : immediateMate? p = none
  /-- There is no forced mating preparation. -/
  noPrep : prepareMate? p = none
  /-- The selected basic move was followed by a legal reply. -/
  moves : ∃ m q reply, BasicChoice p kind m q ∧ q.play reply = .ok next

/-- The basic round actually plays the composite strategy, through a live
Black position, and its endpoint is again in the starting domain. -/
theorem BasicRound.strategy_round {p next kind} (round : BasicRound p kind next)
    (fallback : Position → Move) :
    Start next ∧ ∃ q reply, p.play (strategy fallback p) = .ok q ∧
      q.turn = .black ∧ q.status = .playable ∧ q.play reply = .ok next := by
  obtain ⟨w,r,k,h⟩ := round.start.pieces
  obtain ⟨m,q,reply,choice,legal⟩ := round.moves
  obtain ⟨_,_,first,chosen,ending⟩ := round.start.strategyRound
  have played : p.play (strategy fallback p) = .ok q := by
    cases choice with
    | squeeze selected =>
      simpa [strategy,kingManeuverFirst,squeezeFirst,mateInTwoFirst,mateFirst,round.noMate,round.noPrep,selected]
        using (selectSqueeze_optimal h round.start.whiteTurn selected).1
    | king noSq selected =>
      simpa [strategy,kingManeuverFirst,squeezeFirst,mateInTwoFirst,mateFirst,round.noMate,round.noPrep,noSq,selected]
        using (selectKingManeuver_priority h round.start.whiteTurn selected).1
  rw [← chosen fallback,played] at first
  cases first
  rcases ending with mate | ⟨black,live,all⟩
  · have moves := (Position.locallyConsistent_and_hasLegalMove_of_play legal).2
    simp [Position.status,moves] at mate
    split at mate <;> contradiction
  · exact ⟨all reply next legal,q,reply,played,black,live,legal⟩

/-- Every basic round preserves or reduces the room. A squeeze reduces it
strictly, regardless of which defense Black chose. -/
theorem BasicRound.room_bound {p next kind} (round : BasicRound p kind next) :
    progressRank next / 15 ≤ progressRank p / 15 ∧
    (kind = .squeeze → progressRank next / 15 < progressRank p / 15) := by
  obtain ⟨w,r,k,h⟩ := round.start.pieces
  obtain ⟨m,q,reply,choice,legal⟩ := round.moves
  cases choice with
  | squeeze selected =>
    have res := (selectSqueeze_progress h round.start.whiteTurn round.start.noCastling selected).2.2.2 reply next legal
    rw [res.placement.progressRank_div,h.progressRank_div]
    exact ⟨Nat.le_of_lt res.smaller,fun _ => res.smaller⟩
  | king _ selected =>
    exact ⟨(selectKingManeuver_waitBound h round.start.whiteTurn round.start.noCastling selected reply next legal).1,
      fun impossible => nomatch impossible⟩

/-- A finite sequence of basic rounds, recorded in play order. -/
inductive BasicRun : Position → List BasicKind → Position → Prop where
  /-- Zero rounds return the initial board. -/
  | nil (p : Position) : BasicRun p [] p
  /-- Play one certified round, then the rest. -/
  | cons {p mid last kind rest} (round : BasicRound p kind mid) (tail : BasicRun mid rest last) :
      BasicRun p (kind :: rest) last

/-- A squeeze anywhere in a basic run permanently reduces the room for
the rest of that run, including through subsequent waiting maneuvers. -/
theorem BasicRun.room_bound {p last kinds} (run : BasicRun p kinds last) :
    progressRank last / 15 ≤ progressRank p / 15 ∧
    (.squeeze ∈ kinds → progressRank last / 15 < progressRank p / 15) := by
  induction run with
  | nil => exact ⟨Nat.le_refl _,by simp⟩
  | cons round _ ih =>
    obtain ⟨weak,strict⟩ := round.room_bound
    refine ⟨Nat.le_trans ih.1 weak,?_⟩
    intro hit
    rcases List.mem_cons.mp hit with first | later
    · exact Nat.lt_of_le_of_lt ih.1 (strict first.symm)
    · exact Nat.lt_of_lt_of_le (ih.2 later) weak

/-- Even if the king finishes farther from the critical square, one
squeeze anywhere in the run gives a strict gain over the starting rank. -/
theorem BasicRun.rank_lt_of_squeeze {p last kinds} (run : BasicRun p kinds last)
    (hit : .squeeze ∈ kinds) : progressRank last < progressRank p := by
  have smaller := run.room_bound.2 hit
  omega

end Chess.KRK
