import Chess
import ChessKingRookKing

namespace Chess.Tests

/-- info: 'Chess.KRK.two_home_rounds_guard' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Chess.KRK.two_home_rounds_guard

/-- info: 'Chess.KRK.three_home_rounds_guard' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Chess.KRK.three_home_rounds_guard

-- With Ka1 and Ra3 against Kb5 the home selector plays Rb3. After
-- ...Ka4 it chooses Rb2. Only the second slide puts the rook beside Ka1.
#guard (FEN.parse "8/8/8/1k6/8/R7/8/K7 w - - 0 1").toOption.any fun p =>
  let w := square "a1"
  (KRK.selectRookManeuver? p).any fun (rule,m,q) =>
    rule == .home && m.to == square "b3" && 1 < w.kingDistance m.to &&
      (q.play ⟨square "b5",square "a4",none⟩).toOption.any fun next =>
        (KRK.selectRookManeuver? next).any fun (other,n,_) =>
          other == .home && n.to == square "b2" && (Piece.mk .white .king).attacksOnEmptyBoard w n.to

-- When all three pieces share the e-file, the home-square rule allows
-- two sideways slides. They are legal candidates, even though the selector
-- can prefer a different move. The rook on f1 is still far from Ke4.
#guard (FEN.parse "8/4k3/8/8/4K3/8/8/4R3 w - - 0 1").toOption.any fun p =>
  let w := square "e4"
  let left : Move := ⟨square "e1",square "d1",none⟩
  let right : Move := ⟨square "d1",square "f1",none⟩
  (p.play left).toOption.any fun q =>
    KRK.rookRule? w left.source (square "e7") left q == some .home &&
      (q.play ⟨square "e7",square "f7",none⟩).toOption.any fun next =>
        (next.play right).toOption.any fun afterMove =>
          KRK.rookRule? w right.source (square "f7") right afterMove == some .home &&
            1 < w.kingDistance right.to

-- Direct protection alone does not end recovery. With Ka3 and Rb2
-- against Ka1, the full strategy still moves the rook to the edge.
#guard (FEN.parse "8/8/8/8/8/K7/1R6/k7 w - - 0 1").toOption.any fun p =>
  (Piece.mk .white .king).attacksOnEmptyBoard (square "a3") (square "b2") &&
    KRK.strategy (fun _ => ⟨square "a1",square "a1",none⟩) p == ⟨square "b2",square "a2",none⟩

end Chess.Tests
