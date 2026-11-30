import Chess.Lines
import Chess.Position

/-! Attack queries on a piece placement. -/
namespace Chess

/-- Whether the piece needs a clear path to attack. -/
def PieceKind.isSlider (k : PieceKind) : Bool :=
  k == .rook || k == .bishop || k == .queen

/-- Whether the strict interior of an aligned rank, file, or diagonal is empty. -/
def Board.hasUnobstructedLine (board : Board) (a b : Square) : Bool :=
  (a.directionTo b).isSome && !(a.between b).any fun s => (board s).isSome

/-- Whether the piece on the source attacks the target, regardless of king safety. -/
def Board.attacksFrom (board : Board) (source target : Square) : Bool :=
  match board source with
  | none => false
  | some p => p.attacksOnEmptyBoard source target && (!p.kind.isSlider || board.hasUnobstructedLine source target)

private def attacksBy (board : Board) (color : Color) (target source : Square) : Bool :=
  (board source).any (·.color == color) && board.attacksFrom source target

/-- Squares from which the given side attacks the target, in board order. -/
def Board.attackers (board : Board) (color : Color) (target : Square) : List Square :=
  Square.all.filter (attacksBy board color target)

/-- Friendly attackers of the occupant's square, or an empty list if vacant. -/
def Board.defenders (board : Board) (target : Square) : List Square :=
  match board target with
  | none => []
  | some piece => board.attackers piece.color target

/-- Squares attacked by the piece on the source, including friendly occupied squares. -/
def Board.attackedSquares (board : Board) (source : Square) : List Square :=
  Square.all.filter (board.attacksFrom source)

/-- Number of attackers of the given color. -/
def Board.attackerCount (board : Board) (color : Color) (target : Square) : Nat :=
  (board.attackers color target).length

/-- Number of friendly pieces defending an occupied square. -/
def Board.defenderCount (board : Board) (target : Square) : Nat :=
  (board.defenders target).length

/-- Whether a side attacks a square, including defended pieces and attacks by pinned pieces. -/
def Board.attacked (board : Board) (color : Color) (target : Square) : Bool :=
  Square.all.any (attacksBy board color target)

private theorem any_eq_filter_nonempty (p : Square → Bool) (xs : List Square) :
    xs.any p = !(xs.filter p).isEmpty := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases h : p x <;> simp [List.any_cons, h, ih]

/-- The Boolean attack query agrees with the explanatory list of attackers. -/
theorem Board.attacked_eq_attackers_nonempty (board : Board) (color : Color) (target : Square) :
    board.attacked color target = !(board.attackers color target).isEmpty :=
  any_eq_filter_nonempty _ _

/-- Whether the specified side has a king under attack. -/
def Position.inCheck (pos : Position) (color : Color) : Bool :=
  Square.all.any fun s =>
    pos.board s == some ⟨color, .king⟩ && pos.board.attacked color.opponent s

/-- A board-aware attack on the occupied king square witnesses check. -/
theorem Position.inCheck_of_attacksFrom {p : Position} {side : Color} {king attacker : Square} {kind : PieceKind}
    (atKing : p.board king = some ⟨side, .king⟩)
    (atAttacker : p.board attacker = some ⟨side.opponent, kind⟩)
    (attack : p.board.attacksFrom attacker king = true) : p.inCheck side = true := by
  apply List.any_eq_true.mpr
  refine ⟨king, Square.mem_all _, ?_⟩
  suffices h : p.board.attacked side.opponent king = true by simpa [atKing]
  apply List.any_eq_true.mpr
  refine ⟨attacker, Square.mem_all _, ?_⟩
  change ((p.board attacker).any (·.color == side.opponent) && p.board.attacksFrom attacker king) = true
  simp [atAttacker, attack]

end Chess
