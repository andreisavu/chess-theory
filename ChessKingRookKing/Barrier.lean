import Chess.Move
import Chess.RookLine

/-! Confinement of a lone king by a rook on a clear rank or file. -/
namespace Chess.KRK

/-- Guard each potential king landing on the line. Pieces behind the rook or
beyond the reachable landings may remain on the same rank or file. -/
theorem rook_barrier_of_clear_approaches {p q : Position} {m : Move} (line : RookLine) (king rook : Square)
    (turn : p.turn = .black)
    (onlyKing : ∀ s pc, p.board s = some pc → pc.color = .black → s = king ∧ pc.kind = .king)
    (rights : ∀ wing, p.castling.has .black wing = false)
    (atRook : p.board rook = some ⟨.white, .rook⟩)
    (offLine : line.coord king ≠ line.coord rook)
    (clear : ∀ target, (Piece.mk .black .king).attacksOnEmptyBoard king target = true →
      line.coord target = line.coord rook → ∀ s ∈ rook.between target, p.board s = none)
    (noCapture : (p.play ⟨king, rook, none⟩).isOk = false)
    (reply : p.play m = .ok q) :
    q.board m.to = some ⟨.black, .king⟩ ∧ q.board rook = some ⟨.white, .rook⟩ ∧
      ((line.coord king < line.coord rook ∧ line.coord m.to < line.coord rook) ∨
       (line.coord rook < line.coord king ∧ line.coord rook < line.coord m.to)) := by
  obtain ⟨origin, promotion, step, board, safe, _, _⟩ :=
    Position.loneKing_step (turn ▸ onlyKing) (turn ▸ rights) reply
  rw [turn] at board safe
  have survived : m.to ≠ rook := by
    intro capture
    have move : m = ⟨king, rook, none⟩ := by cases m; simp_all
    rw [← move, reply] at noCapture
    contradiction
  have distinct : rook ≠ king := fun h => offLine (congrArg line.coord h.symm)
  have kingAt : q.board m.to = some ⟨.black, .king⟩ := by simp [board]
  have rookAt : q.board rook = some ⟨.white, .rook⟩ := by
    simp [board, Board.place, survived.symm, distinct, atRook]
  have avoids : line.coord m.to ≠ line.coord rook := by
    intro onLine
    have attack := q.board.rook_attacks_on_segment .white line rook m.to survived.symm
      onLine.symm rookAt (by
        intro s hs
        have empty := clear m.to step onLine s hs
        have st := (line.segment_interior rook m.to onLine.symm s hs).2.2
        simp [board, Board.place, st, empty])
    have inCheck := Position.inCheck_of_attacksFrom kingAt rookAt attack
    simp [safe] at inCheck
  refine ⟨kingAt, rookAt, ?_⟩
  simp only [Piece.attacksOnEmptyBoard, Bool.and_eq_true, decide_eq_true_eq] at step
  obtain ⟨⟨dx, dy⟩, _⟩ := step
  cases line <;> simp only [RookLine.coord] at offLine avoids ⊢ <;>
    unfold fileGap at dx <;> unfold rankGap at dy <;> omega

/-- A legal lone-king reply stays strictly on its original side of the rook's line.
The king starts off the line, the rook is its only occupant, and the direct capture
of the rook is unavailable. The conclusion locates both pieces on the successor board. -/
theorem rook_barrier {p q : Position} {m : Move} (line : RookLine) (king rook : Square)
    (turn : p.turn = .black)
    (onlyKing : ∀ s pc, p.board s = some pc → pc.color = .black → s = king ∧ pc.kind = .king)
    (rights : ∀ wing, p.castling.has .black wing = false)
    (atRook : p.board rook = some ⟨.white, .rook⟩)
    (offLine : line.coord king ≠ line.coord rook)
    (clear : ∀ s, line.coord s = line.coord rook → s ≠ rook → p.board s = none)
    (noCapture : (p.play ⟨king, rook, none⟩).isOk = false)
    (reply : p.play m = .ok q) :
    q.board m.to = some ⟨.black, .king⟩ ∧ q.board rook = some ⟨.white, .rook⟩ ∧
      ((line.coord king < line.coord rook ∧ line.coord m.to < line.coord rook) ∨
       (line.coord rook < line.coord king ∧ line.coord rook < line.coord m.to)) := by
  apply rook_barrier_of_clear_approaches line king rook turn onlyKing rights atRook offLine _ noCapture reply
  intro target _ onLine s hs
  have interior := RookLine.segment_interior line rook target onLine.symm s hs
  exact clear s interior.1 interior.2.1

/-- With the rook on the seventh rank and Black on the eighth, every legal reply keeps
the king on the eighth rank. -/
theorem seventh_rank_barrier {p q : Position} {m : Move} (king rook : Square)
    (turn : p.turn = .black)
    (onlyKing : ∀ s pc, p.board s = some pc → pc.color = .black → s = king ∧ pc.kind = .king)
    (rights : ∀ wing, p.castling.has .black wing = false)
    (atRook : p.board rook = some ⟨.white, .rook⟩)
    (eighth : king.rank = 7) (seventh : rook.rank = 6)
    (clear : ∀ s, s.rank = rook.rank → s ≠ rook → p.board s = none)
    (noCapture : (p.play ⟨king, rook, none⟩).isOk = false)
    (reply : p.play m = .ok q) : q.board m.to = some ⟨.black, .king⟩ ∧ m.to.rank = 7 := by
  obtain ⟨atKing, _, side⟩ := rook_barrier .rank king rook turn onlyKing rights atRook
    (by simp [RookLine.coord, eighth, seventh]) clear noCapture reply
  refine ⟨atKing, ?_⟩
  simp only [RookLine.coord, eighth, seventh] at side
  omega

end Chess.KRK
