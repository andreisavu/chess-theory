import ChessKingRookKing.KingDestination
import ChessKingRookKing.CornerRookFinish

namespace Chess.KRK

/-- King steps from the corner placements reached by a squeeze or king
maneuver toward a one- or two-move finish. The Boolean says Black is on h8. -/
inductive CornerApproach : Square → Bool → Square → Prop where
  /-- Ke4–f5 with Black on h7. -/
  | e4Kh7 : CornerApproach (square "e4") false (square "f5")
  /-- Ke5–f6 with Black on h7. -/
  | e5Kh7 : CornerApproach (square "e5") false (square "f6")
  /-- Kf4–g5 with Black on h7. -/
  | f4Kh7 : CornerApproach (square "f4") false (square "g5")
  /-- Kf5–f6 with Black on h7. -/
  | f5Kh7 : CornerApproach (square "f5") false (square "f6")
  /-- Kg4–g5 with Black on h7. -/
  | g4Kh7 : CornerApproach (square "g4") false (square "g5")
  /-- Kg5–f6 with Black on h7. -/
  | g5Kh7 : CornerApproach (square "g5") false (square "f6")
  /-- Kf5–f6 with Black on h8. -/
  | f5Kh8 : CornerApproach (square "f5") true (square "f6")
  /-- Kf6–f7 with Black on h8. -/
  | f6Kh8 : CornerApproach (square "f6") true (square "f7")
  /-- Kg5–f6 with Black on h8. -/
  | g5Kh8 : CornerApproach (square "g5") true (square "f6")
  /-- Kh4–g5 with Black on h7. -/
  | h4Kh7 : CornerApproach (square "h4") false (square "g5")
  /-- Kh5–g5 with Black on h7. -/
  | h5Kh7 : CornerApproach (square "h5") false (square "g5")
  /-- Kh5–g5 with Black on h8. -/
  | h5Kh8 : CornerApproach (square "h5") true (square "g5")

/-- The two endpoints of Black's shuttle in the standard orientation. -/
def cornerKing (atCorner : Bool) : Square := if atCorner then square "h8" else square "h7"

private abbrev ChecksStep (a b c : Bool) (w d : Square) (k : Bool) : Prop :=
    let f := orientSquare a b c
    let r := f (square "g6")
    let bk := f (cornerKing k)
    uniqueKingDestination (startPosition (f w) r bk 0 1) (f w) r bk (f d)
      ⟨bk,f (cornerKing (!k)),none⟩ = true

private theorem corner_certificate (a b c : Bool) {w d} (step : CornerApproach w true d) :
    ChecksStep a b c w d true := by
  cases step <;> cases a <;> cases b <;> cases c <;> decide +kernel

private theorem edge_certificate (a b c : Bool) {w d} (step : CornerApproach w false d) :
    ChecksStep a b c w d false := by
  cases step <;> cases a <;> cases b <;> cases c <;> decide +kernel

private theorem approach_certificate (a b c : Bool) {w d k} (step : CornerApproach w k d) :
    ChecksStep a b c w d k := by
  cases k
  · exact edge_certificate a b c step
  · exact corner_certificate a b c step

/-- Each listed king step advances to the opposite end of the shuttle.
Any higher-priority strategy branch already guarantees a finish within two. -/
theorem CornerApproach.continue {w d k} (step : CornerApproach w k d) (a b c : Bool)
    {p : Position} (s : Start p) (place : let f := orientSquare a b c
      Placement p.board (f w) (f (square "g6")) (f (cornerKing k)))
    (fallback : Position → Move) {n : Nat}
    (finish : ∀ next, Start next → (let f := orientSquare a b c
      Placement next.board (f d) (f (square "g6")) (f (cornerKing (!k)))) →
      RoundProgress .white (strategy fallback) (fun _ => False) (n+1) next) :
    RoundProgress .white (strategy fallback) (fun _ => False) (n+2) p := by
  let f := orientSquare a b c
  have ok := ((start_iff_admissible place s.whiteTurn s.noCastling s.noEnPassant).mp s).1
  have chosen := uniqueKingDestination_selected (placement_startPosition ok 0 1) rfl (approach_certificate a b c step)
  apply canonical_king_continuation s place _ chosen (t := f (cornerKing (!k))) _ _ fallback finish
  all_goals cases k <;> cases a <;> cases b <;> cases c <;> first | (unfold SameRoom SameSide; decide) | decide

end Chess.KRK
