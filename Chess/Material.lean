import Chess.Square

/-! Material accounting and legal mobility. -/
namespace Chess

/-- Count pieces of the given side and kind. -/
def Board.pieceCount (board : Board) (color : Color) (kind : PieceKind) : Nat :=
  (Square.all.filter fun s => board s == some ⟨color, kind⟩).length

/-- Signed material from the given side's perspective.
The value function is applied to all pieces, including kings. -/
def Board.materialBalance (board : Board) (color : Color) (value : PieceKind → Int) : Int :=
  Square.all.foldl (fun total s =>
    match board s with
    | none => total
    | some piece =>
      if piece.color == color then total + value piece.kind else total - value piece.kind) 0

end Chess
