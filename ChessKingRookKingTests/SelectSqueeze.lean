import Chess
import ChessKingRookKing

namespace Chess.Tests

/-- info: 'Chess.KRK.selectSqueeze_optimal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Chess.KRK.selectSqueeze_optimal

/-- info: 'Chess.KRK.selectSqueeze_none_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Chess.KRK.selectSqueeze_none_iff

-- Re3 and Rc5 leave room 8, while Rc6 leaves 7. The smaller room wins.
#guard (FEN.parse "8/5k2/8/8/3K4/2R5/8/8 w - - 0 1").toOption.any fun p =>
  let w := square "d4"
  let r := square "c3"
  let k := square "f7"
  let qualified := p.legalMoves.filter (fun (m,q) => KRK.squeezeCondition w r k m q)
  qualified.map (fun (m,_) => (m.to.algebraic, KRK.room m.to k)) ==
    [("e3",8), ("c5",8), ("c6",7)] &&
    (KRK.selectSqueeze? p).any fun (m,_) => m.source == r && m.to == square "c6"

-- Rc6 is the only inward slide, but ...Kxc6 would take the rook.
#guard (FEN.parse "8/3k4/8/2R5/8/K7/8/8 w - - 0 1").toOption.any fun p =>
  (KRK.selectSqueeze? p).isNone

-- Rg7 keeps the rook protected and separates the kings, but stalemates Kh8.
#guard (FEN.parse "7k/8/5K2/6R1/8/8/8/8 w - - 0 1").toOption.any fun p =>
  let m : Move := ⟨square "g5", square "g7", none⟩
  (p.play m).toOption.any fun q => q.status == .stalemate &&
    !KRK.squeezeCondition (square "f6") m.source (square "h8") m q

/-- info: 'Chess.KRK.squeezeFirst_roundProgress' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Chess.KRK.squeezeFirst_roundProgress

-- Rc5 is protected by Kc4, which blocks only the backward ray. Each reply
-- keeps the black king in the 5 by 3 rectangle, down from 7 by 3.
#guard (FEN.parse "8/8/3k4/R7/2K5/8/8/8 w - - 0 1").toOption.any fun p =>
  (KRK.selectSqueeze? p).any fun (m,q) =>
    m.to == square "c5" && q.status == .playable &&
    q.legalMoves.map (fun (n,_) => n.to.algebraic) == ["e6", "d7", "e7"] &&
    q.legalMoves.all fun (n,next) => KRK.room m.to n.to == 8 &&
      next.board m.to == some ⟨.white,.rook⟩ && next.board n.to == some ⟨.black,.king⟩

/-- info: 'Chess.KRK.selectSqueeze_divides_nonExposed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Chess.KRK.selectSqueeze_divides_nonExposed

-- Black steps out of check and attacks Rd4. White gets the turn in time
-- to defend it; giving Black a second turn would reverse the exposure test.
#guard (FEN.parse "8/8/8/8/1K1R1k2/8/8/8 b - - 0 1").toOption.any fun p =>
  let w := square "b4"
  let r := square "d4"
  let k := square "f4"
  let t := square "e5"
  p.inCheck .black && !decide (KRK.rookExposed .black w r k) &&
    (p.play ⟨k,t,none⟩).toOption.any fun next =>
      next.turn == .white && KRK.rookDivides w r t && !decide (KRK.rookExposed .white w r t) &&
        decide (KRK.rookExposed .black w r t)

end Chess.Tests
