import ChessKingRookKing.SmallRoomContinuation
import ChessKingRookKing.RookTempo

namespace Chess.KRK

private theorem first_approach :
    (selectKingManeuver? (startPosition (square "f5") (square "g6") (square "h7") 0 1)).any
      (fun (_,m,_) => m.to == square "f6") = true := by decide +kernel

private theorem second_approach :
    (selectKingManeuver? (startPosition (square "f6") (square "g6") (square "h8") 0 1)).any
      (fun (_,m,_) => m.to == square "f7") = true := by decide +kernel

/-- White forces mate from Kf5/Rg6 against Kh7. Unless a higher priority
mates earlier, Kf6 and Kf7 induce opposite Black king steps and Ra6 then
leaves only ...Kh8, allowing Rh6#. Applies at any admissible clocks. -/
theorem cornerShuttle_mate_in_four {p : Position} (start : Start p)
    (place : Placement p.board (square "f5") (square "g6") (square "h7"))
    (fallback : Position → Move) : RoundProgress .white (strategy fallback) (fun _ => False) 4 p := by
  apply canonical_king_continuation start place (by decide) first_approach
    (t := square "h8") (by unfold SameRoom SameSide; decide) (by decide) fallback
  intro mid s h
  apply canonical_king_continuation s h (by decide) second_approach
    (t := square "h7") (by unfold SameRoom SameSide; decide) (by decide) fallback
  intro last reached kept
  apply reached.mateInTwo_of_canonical_preparation kept (m := ⟨square "g6",square "a6",none⟩) _ fallback
  apply rookTempo_prepares (placement_startPosition (by decide) 0 1) rfl rfl
    (t := square "h8") (s := square "h6")
  decide +kernel

end Chess.KRK
