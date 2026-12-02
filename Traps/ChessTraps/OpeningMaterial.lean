import ChessTraps.Fork
import Chess.Material

namespace Chess.Traps

/-- Pawn units for opening material comparisons. -/
def openingValue : PieceKind → Int
  | .pawn => 1
  | .knight | .bishop => 3
  | .rook => 5
  | .queen => 9
  | .king => 0

/-- A checkpoint is reached with the defender to move. The board must remain
playable and above the threshold through every legal reply, including recaptures. -/
def liveMaterial (side : Color) (threshold : Int) (p : Position) : Bool :=
  let enough := fun (q : Position) => q.board.materialBalance side openingValue ≥ threshold
  p.turn != side && decide (enough p) && p.status == .playable &&
    p.analysisMoves.all fun (_, q) => decide (enough q) && q.status == .playable

/-- The material checkpoint implies one full ply of consolidation. -/
theorem liveMaterial_holds {side : Color} {threshold : Int} {p : Position}
    (accepted : liveMaterial side threshold p = true) :
    HoldsFor side (fun q => q.board.materialBalance side openingValue ≥ threshold ∧
      q.status = .playable) 1 p := by
  simp [liveMaterial, List.all_eq_true] at accepted
  obtain ⟨⟨⟨turn, enough⟩, live⟩, replies⟩ := accepted
  refine ⟨⟨enough, live⟩, fun _ => ?_⟩
  simp only [ite_eq_right turn]
  exact fun m q played => replies m q (Position.mem_analysisMoves_iff.mpr played)

/-- Require a positive lead and a swing of at least the requested number of pawn units. -/
def openingThreshold (start : Position) (gain : Nat) : Int :=
  max 1 (start.board.materialBalance start.turn openingValue + gain)

end Chess.Traps
