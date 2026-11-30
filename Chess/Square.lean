import Chess.PieceGeometry

namespace Chess

/-- All squares, in rank-major order from a1. -/
def Square.all : List Square :=
  (List.finRange 8).flatMap fun r => (List.finRange 8).map fun f => ⟨f, r⟩

/-- Every bounded square occurs in board order. -/
theorem Square.mem_all (s : Square) : s ∈ Square.all := by
  cases s
  simp [Square.all]

/-- Algebraic square name. -/
def Square.algebraic (s : Square) : String :=
  String.ofList [Char.ofNat ('a'.toNat + s.file.val), Char.ofNat ('1'.toNat + s.rank.val)]

/-- Parse a two-character algebraic square. -/
def Square.fromAlgebraic (s : String) : Option Square := do
  let [f, r] := s.toList | none
  guard (f ≥ 'a' && f ≤ 'h' && r ≥ '1' && r ≤ '8')
  return ⟨Fin.ofNat 8 (f.toNat - 'a'.toNat), Fin.ofNat 8 (r.toNat - '1'.toNat)⟩

/-- Minimum number of king steps between two squares on an empty board. -/
def Square.kingDistance (a b : Square) : Nat := max (fileGap a b) (rankGap a b)

/-- Squares one king step away, in board order. -/
def Square.neighbors (s : Square) : List Square :=
  Square.all.filter fun t => s.kingDistance t == 1

/-- A checked algebraic square literal. -/
def square (text : String) (valid : (Square.fromAlgebraic text).isSome := by decide) : Square :=
  (Square.fromAlgebraic text).get valid

end Chess
