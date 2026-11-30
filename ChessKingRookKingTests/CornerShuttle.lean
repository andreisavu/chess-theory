import Chess
import ChessKingRookKing

namespace Chess.Tests

/-- info: 'Chess.KRK.cornerShuttle_mate_in_four' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Chess.KRK.cornerShuttle_mate_in_four

-- Ra6 forces ...Kh8 and leaves Rh6#. A file move straight to g5 instead
-- allows both ...Kh6 and ...Kh8, so it fails the proposed forced line.
#guard (FEN.parse "8/5K1k/6R1/8/8/8/8/8 w - - 0 1").toOption.any fun p =>
  let test := KRK.rookTempo p (square "f7") (square "g6") (square "h7")
  test (square "a6") (square "h8") (square "h6") &&
    !test (square "g5") (square "h8") (square "h5") &&
    (p.play ⟨square "g6",square "g5",none⟩).toOption.any fun q =>
      (q.play ⟨square "h7",square "h6",none⟩).isOk && (q.play ⟨square "h7",square "h8",none⟩).isOk

/-- info: 'Chess.KRK.cornerRook_mate_in_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Chess.KRK.cornerRook_mate_in_one

/-- info: 'Chess.KRK.cornerRook_mate_in_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Chess.KRK.cornerRook_mate_in_two

-- Moving the black king one square changes Rh6 from mate to a lost rook.
#guard (FEN.parse "7k/5K2/6R1/8/8/8/8/8 w - - 0 1").toOption.any fun p =>
  (p.play ⟨square "g6",square "h6",none⟩).toOption.any fun q => q.status == .checkmate .white
#guard (FEN.parse "8/5K1k/6R1/8/8/8/8/8 w - - 0 1").toOption.any fun p =>
  (p.play ⟨square "g6",square "h6",none⟩).toOption.any fun q =>
    (q.play ⟨square "h7",square "h6",none⟩).isOk

end Chess.Tests
