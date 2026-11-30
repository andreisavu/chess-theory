import Chess.Position

/-! Coordinate moves and the candidates considered by the move generator. -/
namespace Chess

/-- Pieces available on promotion. -/
inductive PromotionPiece where
  /-- Promote to a queen. -/
  | queen
  /-- Promote to a rook. -/
  | rook
  /-- Promote to a bishop. -/
  | bishop
  /-- Promote to a knight. -/
  | knight
  deriving Repr, DecidableEq

/-- The promoted piece kind. -/
def PromotionPiece.kind : PromotionPiece → PieceKind
  | .queen => .queen
  | .rook => .rook
  | .bishop => .bishop
  | .knight => .knight

/-- A coordinate move, with a promotion choice when required. -/
structure Move where
  /-- Origin square. -/
  source : Square
  /-- Destination square. -/
  to : Square
  /-- Piece chosen on promotion. -/
  promotion : Option PromotionPiece := none
  deriving Repr, DecidableEq

/-- All coordinate moves and promotion choices, before legality checks. -/
def Move.candidates : List Move :=
  Square.all.flatMap fun source =>
    Square.all.flatMap fun to =>
      [none, some .queen, some .rook, some .bishop, some .knight].map
        fun promotion => ⟨source, to, promotion⟩

/-- Every move occurs among the candidates examined by the move generator. -/
theorem Move.mem_candidates (m : Move) : m ∈ Move.candidates := by
  rcases m with ⟨source, to, promotion⟩
  apply List.mem_flatMap.mpr
  refine ⟨source, Square.mem_all source, List.mem_flatMap.mpr ⟨to, Square.mem_all to, ?_⟩⟩
  apply List.mem_map.mpr
  refine ⟨promotion, ?_, rfl⟩
  cases promotion with
  | none => simp
  | some kind => cases kind <;> simp

end Chess
