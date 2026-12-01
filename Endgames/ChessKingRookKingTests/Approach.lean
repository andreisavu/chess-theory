import Chess
import ChessKingRookKing

namespace Chess.Tests

/-- info: 'Chess.KRK.kingApproach_progress' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Chess.KRK.kingApproach_progress

private def start : Position where
  board s := if s = square "a3" then some ⟨.white,.king⟩
    else if s = square "c5" then some ⟨.white,.rook⟩
    else if s = square "d7" then some ⟨.black,.king⟩ else none
  fullmove := 47
  halfmove := 92

-- The theorem applies to the actual Kb4 transition, whichever legal reply follows.
example {q next : Position} {m : Move}
    (white : start.play ⟨square "a3", square "b4", none⟩ = .ok q)
    (black : q.play m = .ok next) :
    next.board (square "c5") = some ⟨.white,.rook⟩ ∧
    next.board.attacksFrom (square "b4") (square "c5") = true ∧
    KRK.criticalSquare (square "c5") m.to = square "d6" ∧
    (square "a3").kingDistance (square "d6") =
      (square "b4").kingDistance (KRK.criticalSquare (square "c5") m.to) + 1 := by
  have placed : KRK.Placement start.board (square "a3") (square "c5") (square "d7") := by
    refine ⟨rfl, rfl, rfl, ?_⟩
    intro s sw sr sk
    simp [start, sw, sr, sk]
  obtain ⟨q', played, _, _, replies⟩ := KRK.kingApproach_progress placed rfl rfl
    (by decide) (by decide) (by decide) ⟨square "d6", by unfold KRK.SameRoom KRK.SameSide; decide, by decide⟩
  change start.play ⟨square "a3", square "b4", none⟩ = .ok q' at played
  rw [white] at played
  cases played
  have progress := replies m next black
  exact ⟨progress.placement.whiteRook, progress.guarded, progress.sameCorner,
    by change 3 = (KRK.approachSquare (square "a3") (square "c5")).kingDistance _ + 1
       rw [progress.distance]⟩

#guard (start.play ⟨square "a3", square "b4", none⟩).toOption.any fun q =>
  (q.legalMoves.map (fun entry => entry.1.to.algebraic)) == ["d6","e6","e7","d8","e8"]

-- Reverse both axes. Ke3 already attacks Rf4; Kg5 takes away Kxf4.
#guard (FEN.parse "8/8/7K/8/5R2/4k3/8/8 w - - 0 1" >>=
  (·.play ⟨square "h6", square "g5", none⟩)).toOption.any fun q =>
    q.status == .playable && !(q.play ⟨square "e3", square "f4", none⟩).isOk &&
    q.legalMoves.all fun (m, next) =>
      next.board.attacksFrom (square "g5") (square "f4") &&
      KRK.criticalSquare (square "f4") m.to == square "e3" &&
      (square "g5").kingDistance (KRK.criticalSquare (square "f4") m.to) == 2

-- With only h8 inside the box, Kf6 protects Rg7 but leaves Black stalemated.
#guard (FEN.parse "7k/6R1/8/4K3/8/8/8/8 w - - 0 1" >>=
  (·.play ⟨square "e5", square "f6", none⟩)).toOption.any (fun q => q.status == .stalemate)

end Chess.Tests
