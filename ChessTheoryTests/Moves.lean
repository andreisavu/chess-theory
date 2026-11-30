import ChessTheory

/-! Attack detection, legal moves, and SAN resolution. -/
namespace ChessTheory.Tests

private def sq (s : String) : Square := (Square.fromAlgebraic s).getD ⟨0, 0⟩

#guard !Position.initial.board.attacked .white (sq "h6")
#guard Position.initial.board.attacked .white (sq "c3")
#guard Position.initial.legalMoves.length == 20

#guard (Position.initial.legalMoves.map (fun (_, p) => p.legalMoves.length)).sum == 400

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

#guard !(plays "4k3/8/8/8/8/2N3N1/8/4K3 w - - 0 1" ["Ne4"]).isOk
#guard (plays "4k3/8/8/8/8/2N3N1/8/4K3 w - - 0 1" ["Nce4"]).isOk

private def kingless : Position :=
  { board := Board.empty.place (sq "a1") (some ⟨.white, .rook⟩) }

#guard !(kingless.play ⟨sq "a1", sq "a2", none⟩).isOk
#guard kingless.legalMoves.isEmpty
#guard kingless.status == .invalid

end ChessTheory.Tests

/-- info: 'ChessTheory.Position.play_preserves_localConsistency' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ChessTheory.Position.play_preserves_localConsistency

/-- info: 'ChessTheory.Position.mem_legalMoves_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ChessTheory.Position.mem_legalMoves_iff
