import ChessKingRookKing.SmallRoomMate

namespace Chess.KRK

/-- White forces mate from Kf5/Rg6 against Kh7. Unless a higher priority
mates earlier, Kf6 and Kf7 induce opposite Black king steps and Ra6 then
leaves only ...Kh8, allowing Rh6#. Applies at any admissible clocks. -/
theorem cornerShuttle_mate_in_four {p : Position} (start : Start p)
    (place : Placement p.board (square "f5") (square "g6") (square "h7"))
    (fallback : Position → Move) : RoundProgress .white (strategy fallback) (fun _ => False) 4 p := by
  exact cornerPlacements_mate_in_four false false false false (w := square "f5") (by decide) fallback start place

end Chess.KRK
