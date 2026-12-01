import ChessKingRookKing.Room
import Chess.Square

namespace Chess.KRK

/-- One coordinate step towards a target, holding still if already there. -/
private def toward (a b : Fin 8) : Fin 8 :=
  if h : a < b then ⟨a.val + 1, by omega⟩
  else if b < a then ⟨a.val - 1, by omega⟩ else a

private def towardSquare (a b : Square) : Square :=
  ⟨toward a.file b.file, toward a.rank b.rank⟩

/-- The box corner adjacent to the rook in the direction of Black's king. -/
def criticalSquare (rook bk : Square) : Square := towardSquare rook bk

/-- White starts two diagonal steps behind the rook, opposite Black on each axis. -/
def BehindOnAxis (w r k : Fin 8) : Prop :=
  (w.val + 2 = r.val ∧ r < k) ∨ (r.val + 2 = w.val ∧ k < r)

instance (w r k : Fin 8) : Decidable (BehindOnAxis w r k) := by unfold BehindOnAxis; infer_instance

/-- White's diagonal approach toward its rook. -/
def approachSquare (wk rook : Square) : Square := towardSquare wk rook

private def gap (a b : Fin 8) := (a.val - b.val) + (b.val - a.val)

private theorem axis {w r k : Fin 8} (h : BehindOnAxis w r k) :
    let d := toward w r
    gap w d = 1 ∧ gap d r = 1 ∧ 1 < gap d k ∧ d ≠ r ∧ k ≠ r ∧
    gap w (toward r k) = 3 ∧ gap d (toward r k) = 2 := by
  decide +revert

theorem approach_geometry {w r k : Square} (x : BehindOnAxis w.file r.file k.file)
    (y : BehindOnAxis w.rank r.rank k.rank) :
    let d := approachSquare w r
    (Piece.mk .white .king).attacksOnEmptyBoard w d = true ∧
    (Piece.mk .white .king).attacksOnEmptyBoard d r = true ∧
    1 < fileGap d k ∧ d.file ≠ r.file ∧ d.rank ≠ r.rank ∧
    k.file ≠ r.file ∧ k.rank ≠ r.rank ∧
    w.kingDistance (criticalSquare r k) = 3 ∧ d.kingDistance (criticalSquare r k) = 2 := by
  obtain ⟨a,b,c,e,f,g,h⟩ := axis x
  obtain ⟨i,j,_,l,m,n,o⟩ := axis y
  unfold gap at a b c g h i j n o
  simp only [Square.kingDistance, Piece.attacksOnEmptyBoard, fileGap, rankGap, approachSquare,
    criticalSquare, towardSquare, a,b,c,g,h,i,j,n,o]
  exact ⟨rfl,rfl,trivial,e,l,f,m,rfl,rfl⟩

/-- Replies inside the same open rectangle preserve its near corner. -/
theorem criticalSquare_eq_of_sameRoom {r k t} (inside : SameRoom r k t) :
    criticalSquare r t = criticalSquare r k := by
  have axisEq {a b c : Fin 8} (s : SameSide a b c) : toward a c = toward a b := by
    unfold SameSide at s
    decide +revert
  change Square.mk _ _ = Square.mk _ _
  rw [axisEq inside.1, axisEq inside.2]

/-- A second square in the same box gives an adjacent flight inside it. -/
theorem adjacentFlight {r k other : Square} (inside : SameRoom r k other) (ne : other ≠ k) :
    ∃ t, SameRoom r k t ∧ (Piece.mk .black .king).attacksOnEmptyBoard k t = true := by
  refine ⟨towardSquare k other, ?_, ?_⟩
  · have kept {a b c : Fin 8} (s : SameSide a b c) : SameSide a b (toward b c) := by
      unfold SameSide at *
      decide +revert
    exact ⟨kept inside.1, kept inside.2⟩
  · have dist (a b : Fin 8) : gap a (toward a b) ≤ 1 ∧ (gap a (toward a b) = 0 → a = b) := by
      decide +revert
    have dx := dist k.file other.file
    have dy := dist k.rank other.rank
    unfold gap at dx dy
    have neq : k.file ≠ other.file ∨ k.rank ≠ other.rank := by
      cases k; cases other; simp_all; omega
    simp only [Piece.attacksOnEmptyBoard, fileGap, rankGap, towardSquare,
      Bool.and_eq_true, bne_iff_ne]
    exact ⟨⟨decide_eq_true dx.1, decide_eq_true dy.1⟩, by omega⟩

end Chess.KRK
