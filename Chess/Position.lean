import Chess.Square

/-! Position state for orthodox chess. -/
namespace Chess

/-- The wing a king castles toward. -/
inductive CastlingSide where
  /-- King side. -/
  | kingSide
  /-- Queen side. -/
  | queenSide
  deriving Repr, DecidableEq

/-- The four castling permissions. True means the right is still held. -/
structure CastlingRights where
  /-- White may castle kingside. -/
  whiteKingSide : Bool := false
  /-- White may castle queenside. -/
  whiteQueenSide : Bool := false
  /-- Black may castle kingside. -/
  blackKingSide : Bool := false
  /-- Black may castle queenside. -/
  blackQueenSide : Bool := false
  deriving Repr, DecidableEq

/-- Query a castling permission by color and wing. -/
def CastlingRights.has (r : CastlingRights) (c : Color) (wing : CastlingSide) : Bool :=
  match c, wing with
  | .white, .kingSide => r.whiteKingSide
  | .white, .queenSide => r.whiteQueenSide
  | .black, .kingSide => r.blackKingSide
  | .black, .queenSide => r.blackQueenSide

/-- Clear a castling permission. -/
def CastlingRights.clear (r : CastlingRights) (c : Color) (wing : CastlingSide) : CastlingRights :=
  match c, wing with
  | .white, .kingSide => { r with whiteKingSide := false }
  | .white, .queenSide => { r with whiteQueenSide := false }
  | .black, .kingSide => { r with blackKingSide := false }
  | .black, .queenSide => { r with blackQueenSide := false }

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

end Chess
