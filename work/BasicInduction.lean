import ChessKingRookKing.BasicContinuation
import ChessKingRookKing.BasicKingRank

namespace Chess.KRK

/-- From a basic checkpoint, a small room or a mating priority finishes
the game. In all remaining cases the actual strategy plays another basic
round and only continuations after legal replies need to be won. -/
theorem BasicRound.forcesMate_of_basic_continuations {before p prior} (prev : BasicRound before prior p)
    (fallback : Position → Move)
    (continue : ∀ {kind next}, 3 < progressRank p / 15 → BasicRound p kind next →
      ForcesMate .white (strategy fallback) next) : ForcesMate .white (strategy fallback) p := by
  by_cases small : progressRank p / 15 ≤ 3
  · exact (prev.mate_from_small_landing small fallback).forcesMate (fun _ => False.elim)
  have large : 3 < progressRank p / 15 := by omega
  obtain ⟨start,_⟩ := prev.strategy_round fallback
  have earlier (win : (∃ m q, p.play m = .ok q ∧ q.status = .checkmate .white) ∨
      (∃ m q, p.play m = .ok q ∧ readyToMate q = true)) : ForcesMate .white (strategy fallback) p :=
    (mateInTwoFirst_progress _ start.whiteTurn win).forcesMate (fun _ => False.elim)
  cases mate : immediateMate? p
  case some entry =>
    obtain ⟨_,played,ending⟩ := immediateMate_sound mate
    exact earlier (.inl ⟨_,_,played,ending⟩)
  cases prep : prepareMate? p
  case some entry =>
    simp only [prepareMate?,start.whiteTurn,↓reduceIte] at prep
    exact earlier (.inr ⟨_,_,Position.mem_legalMoves_iff.mp (List.mem_of_find?_eq_some prep),
      List.find?_some (p := fun e : Move × Position => readyToMate e.2) prep⟩)
  obtain ⟨w,r,k,h⟩ := start.pieces
  have basic {kind m q} (chosen : BasicChoice p kind m q) (actual : strategy fallback p = m)
      (played : p.play m = .ok q) (live : q.status = .playable) : ForcesMate .white (strategy fallback) p := by
    have black := (h.after_whiteMove start.whiteTurn start.noCastling played).1
    apply ForcesMate.attack start.whiteTurn (actual ▸ played)
    apply ForcesMate.defend black live
    intro reply next legal
    exact continue large ⟨start,mate,prep,m,q,reply,chosen,legal⟩
  cases sq : selectSqueeze? p with
  | some entry =>
    obtain ⟨m,q⟩ := entry
    obtain ⟨played,_,live,_⟩ := selectSqueeze_progress h start.whiteTurn start.noCastling sq
    exact basic (.squeeze sq) (by simp [strategy,kingManeuverFirst,squeezeFirst,mateInTwoFirst,mateFirst,mate,prep,sq]) played live
  | none =>
    obtain king | king := prev.large_landing_available large
    · simp [sq] at king
    obtain ⟨⟨rule,m,q⟩,found⟩ := Option.isSome_iff_exists.mp king
    obtain ⟨played,live,_⟩ := selectKingManeuver_survival h start.whiteTurn start.noCastling found
    exact basic (.king sq found) (by simp [strategy,kingManeuverFirst,squeezeFirst,mateInTwoFirst,mateFirst,mate,prep,sq,found]) played live

/-- For induction after entering the basic phase, only three-round blocks
of king moves with nonpositive guaranteed gain still require a geometric
progress proof. Every squeeze and every positive-gain block is covered. -/
theorem forcesMate_after_basic_of_three_king_progress
    (remaining : ∀ {p mid next last a b c},
      3 < progressRank p / 15 → BasicRound p (.king a) mid →
      3 < progressRank mid / 15 → BasicRound mid (.king b) next →
      3 < progressRank next / 15 → BasicRound next (.king c) last →
      ([.king a,.king b,.king c].map BasicKind.distanceGain).sum ≤ 0 →
      progressRank last < progressRank p)
    {base p kind} (prior : BasicRound base kind p) (fallback : Position → Move) :
    ForcesMate .white (strategy fallback) p := by
  apply prior.forcesMate_of_basic_continuations fallback
  intro a mid large one
  apply one.forcesMate_of_basic_continuations fallback
  intro b next large' two
  apply two.forcesMate_of_basic_continuations fallback
  intro c last large'' three
  have run : BasicRun p [a,b,c] last := .cons one (.cons two (.cons three (.nil last)))
  have smaller : progressRank last < progressRank p := by
    by_cases sq : .squeeze ∈ [a,b,c]
    · exact run.rank_lt_of_squeeze sq
    by_cases gain : 0 < ([a,b,c].map BasicKind.distanceGain).sum
    · exact run.rank_lt_of_progress (.inr gain)
    cases a <;> cases b <;> cases c <;> simp_all only [List.mem_cons,or_true,true_or,not_true_eq_false,not_false_eq_true]
    exact remaining large one large' two large'' three (by omega)
  exact forcesMate_after_basic_of_three_king_progress remaining three fallback
termination_by progressRank p

end Chess.KRK
