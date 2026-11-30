import ChessTheory.Basic

/-! Position state for orthodox chess. -/
namespace ChessTheory

/-- The four castling permissions. True means the right is still held. -/
structure CastlingRights where
  /-- White may castle kingside. -/
  wk : Bool := false
  /-- White may castle queenside. -/
  wq : Bool := false
  /-- Black may castle kingside. -/
  bk : Bool := false
  /-- Black may castle queenside. -/
  bq : Bool := false
  deriving Repr, DecidableEq

/-- Query a castling permission by color and wing. -/
def CastlingRights.has (r : CastlingRights) (c : Color) (kingside : Bool) : Bool :=
  match c, kingside with
  | .white, true => r.wk
  | .white, false => r.wq
  | .black, true => r.bk
  | .black, false => r.bq

/-- Clear a castling permission. -/
def CastlingRights.clear (r : CastlingRights) (c : Color) (kingside : Bool) : CastlingRights :=
  match c, kingside with
  | .white, true => { r with wk := false }
  | .white, false => { r with wq := false }
  | .black, true => { r with bk := false }
  | .black, false => { r with bq := false }

/-- Board and the metadata needed to apply the next move. -/
structure Position where
  /-- Current piece placement. -/
  board : Board
  /-- Side to play. -/
  turn : Color := .white
  /-- Castling rights independent of temporary obstructions. -/
  castling : CastlingRights := {}
  /-- Square crossed by the last double pawn advance, if any. -/
  enPassant : Option Square := none
  /-- Plies since the most recent pawn move or capture. -/
  halfmove : Nat := 0
  /-- Move number, incremented after each black move. -/
  fullmove : Nat := 1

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

private def backPiece (f : Fin 8) : PieceKind :=
  match f.val with
  | 0 | 7 => .rook
  | 1 | 6 => .knight
  | 2 | 5 => .bishop
  | 3 => .queen
  | _ => .king

/-- The orthodox starting board and state. -/
def Position.initial : Position where
  board := fun s =>
    match s.rank.val with
    | 0 => some ⟨.white, backPiece s.file⟩
    | 1 => some ⟨.white, .pawn⟩
    | 6 => some ⟨.black, .pawn⟩
    | 7 => some ⟨.black, backPiece s.file⟩
    | _ => none
  castling := ⟨true, true, true, true⟩

end ChessTheory
