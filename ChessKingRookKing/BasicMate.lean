import ChessKingRookKing.BasicContinuation
import ChessKingRookKing.ThreeRoundRank

namespace Chess.KRK

private theorem forcesMate_of_next_basic {p : Position} (start : Start p)
    (available : (selectSqueeze? p).isSome = true ∨ (selectKingManeuver? p).isSome = true)
    (fallback : Position → Move)
    (winAfter : ∀ {kind next}, BasicRound p kind next → ForcesMate .white (strategy fallback) next) :
    ForcesMate .white (strategy fallback) p := by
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
    exact winAfter ⟨start,mate,prep,m,q,reply,chosen,legal⟩
  cases sq : selectSqueeze? p with
  | some entry =>
    obtain ⟨m,q⟩ := entry
    obtain ⟨played,_,live,_⟩ := selectSqueeze_progress h start.whiteTurn start.noCastling sq
    exact basic (.squeeze sq) (by simp [strategy,kingManeuverFirst,squeezeFirst,mateInTwoFirst,mateFirst,mate,prep,sq]) played live
  | none =>
    obtain king | king := available
    · simp [sq] at king
    obtain ⟨⟨rule,m,q⟩,found⟩ := Option.isSome_iff_exists.mp king
    obtain ⟨played,live,_⟩ := selectKingManeuver_survival h start.whiteTurn start.noCastling found
    exact basic (.king sq found) (by simp [strategy,kingManeuverFirst,squeezeFirst,mateInTwoFirst,mateFirst,mate,prep,sq,found]) played live

/-- From a basic checkpoint, a small room finishes by the corner theorem.
In a large room only continuations after actual basic rounds need to be won. -/
private theorem BasicRound.forcesMate_of_basic_continuations {before p prior} (prev : BasicRound before prior p)
    (fallback : Position → Move)
    (winAfter : ∀ {kind next}, 3 < progressRank p / 15 → BasicRound p kind next →
      ForcesMate .white (strategy fallback) next) : ForcesMate .white (strategy fallback) p := by
  by_cases small : progressRank p / 15 ≤ 3
  · exact (prev.mate_from_small_landing small fallback).forcesMate (fun _ => False.elim)
  have large : 3 < progressRank p / 15 := by omega
  exact forcesMate_of_next_basic (prev.strategy_round fallback).1 (prev.large_landing_available large)
    fallback (fun round => winAfter large round)

/-- Once an actual basic round has been played, the fixed strategy forces
board-level mate against every defense. Three large-room rounds lower a
natural number; a small-room landing or either mating rule finishes. -/
theorem BasicRound.forcesMate_from_landing {base p kind} (prior : BasicRound base kind p)
    (fallback : Position → Move) : ForcesMate .white (strategy fallback) p := by
  apply prior.forcesMate_of_basic_continuations fallback
  intro a mid large one
  apply one.forcesMate_of_basic_continuations fallback
  intro b next large' two
  apply two.forcesMate_of_basic_continuations fallback
  intro c last large'' three
  have smaller := three_basic_rounds_rank_lt one two three large large' large''
  exact three.forcesMate_from_landing fallback
termination_by progressRank p
decreasing_by exact smaller

/-- Entry into the basic phase suffices: as soon as a squeeze or king
maneuver is available on an admitted White turn, the strategy forces mate. -/
theorem Start.forcesMate_of_basic_available {p : Position} (start : Start p)
    (available : (selectSqueeze? p).isSome = true ∨ (selectKingManeuver? p).isSome = true)
    (fallback : Position → Move) : ForcesMate .white (strategy fallback) p :=
  forcesMate_of_next_basic start available fallback (fun round => round.forcesMate_from_landing fallback)

end Chess.KRK
