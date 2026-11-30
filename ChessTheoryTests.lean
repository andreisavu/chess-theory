import ChessTheory

/-! Small executable regression checks, verified by Lean's kernel. -/
namespace ChessTheory.Tests

private def a1 : Square := ⟨0, 0⟩
private def h8 : Square := ⟨7, 7⟩
private def a2 : Square := ⟨0, 1⟩
private def h1 : Square := ⟨7, 0⟩
private def a8 : Square := ⟨0, 7⟩

example : BishopAligned a1 h8 := by decide
example : BishopAligned h1 a8 := by decide
example : ¬ BishopAligned a1 a1 := by decide
example : ¬ BishopAligned a1 a2 := by decide
example : a1.parity ≠ a2.parity := by decide
example : a1.parity = h8.parity := bishop_preserves_parity _ _ (by decide)
example : Board.empty a1 = none := rfl
example : (Board.empty.place a1 (some ⟨.white, .king⟩)) a1 =
    some ⟨.white, .king⟩ := by simp
example : (Board.empty.place a1 (some ⟨.white, .king⟩)) h8 = none := by
  exact Board.place_other _ _ _ _ (by decide)

end ChessTheory.Tests

/-- info: 'ChessTheory.bishop_preserves_parity' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ChessTheory.bishop_preserves_parity

/-- info: 'ChessTheory.bishop_not_aligned_of_different_parity' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ChessTheory.bishop_not_aligned_of_different_parity

namespace ChessTheory.Tests

private def sq (s : String) : Square := (Square.fromAlgebraic s).getD ⟨0, 0⟩

#guard Piece.attacks ⟨.white, .rook⟩ (sq "a1") (sq "a8")
#guard !Piece.attacks ⟨.white, .rook⟩ (sq "a1") (sq "b2")
#guard Piece.attacks ⟨.white, .queen⟩ (sq "d4") (sq "h8")
#guard !Piece.attacks ⟨.white, .queen⟩ (sq "d4") (sq "e6")
#guard Piece.attacks ⟨.white, .knight⟩ (sq "b1") (sq "c3")
#guard !Piece.attacks ⟨.white, .knight⟩ (sq "b1") (sq "b3")
#guard Piece.attacks ⟨.white, .king⟩ (sq "e1") (sq "f2")
#guard !Piece.attacks ⟨.white, .king⟩ (sq "e1") (sq "g1")
#guard Piece.attacks ⟨.white, .pawn⟩ (sq "e4") (sq "d5")
#guard Piece.attacks ⟨.black, .pawn⟩ (sq "e4") (sq "d3")
#guard !Piece.attacks ⟨.white, .pawn⟩ (sq "e4") (sq "e5")
#guard !Piece.attacks ⟨.black, .pawn⟩ (sq "e4") (sq "d5")
#guard pawnAdvance .white (sq "e2") (sq "e4") == some 2
#guard pawnAdvance .white (sq "e3") (sq "e5") == none
#guard !Position.initial.board.attacked .white (sq "h6")
#guard Position.initial.board.attacked .white (sq "c3")
#guard Position.initial.legalMoves.length == 20

private def initialFEN := "rnbqkbnr/pppppppp/8/8/8/8/PPPPPPPP/RNBQKBNR w KQkq - 0 1"

#guard match FEN.parse initialFEN with
  | .ok p => Square.all.all (fun s => p.board s == Position.initial.board s) &&
      p.turn == .white && p.castling == Position.initial.castling &&
      p.enPassant.isNone && p.halfmove == 0 && p.fullmove == 1
  | .error _ => false

#guard (FEN.parse "8/8/8/8/8/8/8/8 w - - 0 1").isOk == false

private def plays (fen : String) (moves : List String) : Except String Position := do
  let p ← FEN.parse fen
  moves.foldlM (fun pos san => (SAN.play pos san).map Prod.snd) p

#guard match plays "r3k2r/8/8/8/8/8/8/R3K2R w KQkq - 0 1" ["O-O", "O-O-O"] with
  | .ok p => p.board (sq "f1") == some ⟨.white, .rook⟩ &&
      p.board (sq "d8") == some ⟨.black, .rook⟩ &&
      p.castling == {} && p.fullmove == 2 && p.halfmove == 2
  | .error _ => false

#guard !(plays "4kr2/8/8/8/8/8/8/4K2R w K - 0 1" ["O-O"]).isOk
#guard !(plays "4r1k1/8/8/3pP3/8/8/8/4K3 w - d6 0 2" ["exd6"]).isOk

#guard match plays "4k3/8/8/3pP3/8/8/8/4K3 w - d6 0 2" ["exd6"] with
  | .ok p => p.board (sq "d5") == none && p.board (sq "d6") == some ⟨.white, .pawn⟩ &&
      p.enPassant.isNone && p.halfmove == 0
  | .error _ => false

#guard match plays "4k3/P7/8/8/8/8/8/4K3 w - - 0 1" ["a8=N"] with
  | .ok p => p.board (sq "a8") == some ⟨.white, .knight⟩
  | .error _ => false

#guard match PGN.load "[Result \"0-1\"]\n\n1.f3 (1. e4 e5) e5 {main} 2. g4?! Qh4# 0-1" >>= PGN.Replay.finish with
  | .ok r => r.ply == 4 && r.position.inCheck .white && r.position.legalMoves.isEmpty
  | .error _ => false

#guard match PGN.load "1. e4 e5 2. Qh8 *" with
  | .ok r => match r.step with
    | .ok (some (_, next)) => next.ply == 1 && next.position.enPassant == some (sq "e3") &&
        !next.finish.isOk
    | _ => false
  | .error _ => false

#guard (Position.initial.legalMoves.map (fun (_, p) => p.legalMoves.length)).sum == 400

#guard !(FEN.parse "4k3/44/8/8/8/8/8/4K3 w - - 0 1").isOk
#guard !(FEN.parse "8/8/8/8/8/8/4k3/4K3 w - - 0 1").isOk
#guard !(PGN.load "99.e4 *").isOk
#guard match PGN.load "% skipped\n[ Event \"Test\" ]\n1 . e4$1$14 e5*" >>= PGN.Replay.finish with
  | .ok r => r.ply == 2 && r.position.fullmove == 2 &&
      r.position.enPassant == some (sq "e6")
  | .error _ => false

#guard match PGN.load ("[SetUp \"1\"]\n[FEN \"4k3/8/8/8/8/8/8/4K3 b - - 5 42\"]\n" ++
    "42... Kf7 *") >>= PGN.Replay.finish with
  | .ok r => r.position.fullmove == 43 && r.position.halfmove == 6
  | .error _ => false

#guard !(plays "4k3/8/8/8/8/2N3N1/8/4K3 w - - 0 1" ["Ne4"]).isOk
#guard (plays "4k3/8/8/8/8/2N3N1/8/4K3 w - - 0 1" ["Nce4"]).isOk

end ChessTheory.Tests
