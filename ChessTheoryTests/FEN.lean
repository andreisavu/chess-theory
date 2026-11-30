import ChessTheory

/-! Starting position and malformed FEN records. -/
namespace ChessTheory.Tests

private def initialFEN := "rnbqkbnr/pppppppp/8/8/8/8/PPPPPPPP/RNBQKBNR w KQkq - 0 1"

#guard match FEN.parse initialFEN with
  | .ok p => Square.all.all (fun s => p.board s == Position.initial.board s) &&
      p.turn == .white && p.castling == Position.initial.castling &&
      p.enPassant.isNone && p.halfmove == 0 && p.fullmove == 1
  | .error _ => false

#guard (FEN.parse "8/8/8/8/8/8/8/8 w - - 0 1").isOk == false

#guard !(FEN.parse "4k3/44/8/8/8/8/8/4K3 w - - 0 1").isOk
#guard !(FEN.parse "8/8/8/8/8/8/4k3/4K3 w - - 0 1").isOk

#guard !(FEN.parse "7k/8/8/8/8/P7/PPPPPPPP/K7 w - - 0 12").isOk
#guard !(FEN.parse "7k/8/8/4p3/8/8/8/K7 w - e6 0 1").isOk

#guard !(FEN.parse "7k/8/8/8/8/8/8/KR6 w - - 150 1").isOk

-- The EP flag asserts a preceding double advance. Before ...d7-d5, the pawn
-- on d7 would already have checked Ke6, so White could not have just moved.
#guard !(FEN.parse "7k/8/4K3/3pP3/8/8/8/8 w - d6 0 40").isOk
-- Color-reversed counterpart: Pd2 would already have checked Black's king e3.
#guard !(FEN.parse "8/8/8/8/3Pp3/4k3/8/7K b - d3 0 40").isOk

-- Moving the king off that predecessor attack preserves legal EP captures.
#guard match FEN.parse "7k/8/5K2/3pP3/8/8/8/8 w - d6 0 40" with
  | .ok p => (p.play ⟨⟨4, 4⟩, ⟨3, 5⟩, none⟩).isOk
  | .error _ => false
#guard match FEN.parse "8/8/8/8/3Pp3/5k2/8/7K b - d3 0 40" with
  | .ok p => (p.play ⟨⟨4, 3⟩, ⟨3, 2⟩, none⟩).isOk
  | .error _ => false

-- The double advance may give check, and EP may be the evasion.
#guard match FEN.parse "7k/8/8/3pP3/4K3/8/8/8 w - d6 0 40" with
  | .ok p => p.inCheck .white && (p.play ⟨⟨4, 4⟩, ⟨3, 5⟩, none⟩).isOk
  | .error _ => false

-- Directly constructed positions must pass the same gate as FEN input.
#guard match FEN.parse "7k/8/4K3/3pP3/8/8/8/8 w - - 0 40" with
  | .ok p =>
    let bad := { p with enPassant := some ⟨3, 5⟩ }
    !bad.validate.isOk && !(bad.play ⟨⟨4, 4⟩, ⟨3, 5⟩, none⟩).isOk
  | .error _ => false

-- The advancing side may itself be in check: ...d5 blocks Ba2-g8, and EP
-- legally reopens that ray. Exercise generated metadata as well as FEN input.
#guard match FEN.parse "6k1/3p4/8/4P3/8/8/B7/K7 b - - 0 39" with
  | .ok p => p.inCheck .black &&
    (match p.play ⟨⟨3, 6⟩, ⟨3, 4⟩, none⟩ with
      | .ok q => q.enPassant == some ⟨3, 5⟩ &&
        (match q.play ⟨⟨4, 4⟩, ⟨3, 5⟩, none⟩ with
          | .ok r => r.inCheck .black
          | .error _ => false)
      | .error _ => false)
  | .error _ => false

example : Position.initial.LocallyConsistent := by decide

end ChessTheory.Tests
