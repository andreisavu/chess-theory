import Chess
import ChessKingRookKing

/-! Corner and interior mating nets, and the two ways the defender can escape. -/
namespace Chess.Tests

/-- info: 'Chess.KRK.edge_checkmate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Chess.KRK.edge_checkmate

/-- info: 'Chess.KRK.eighthRankLift_mate_in_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Chess.KRK.eighthRankLift_mate_in_one

/-- info: 'Chess.KRK.eighthRankLift_forcesMate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Chess.KRK.eighthRankLift_forcesMate

-- Every square accepted by the placement helper contains its promised rook.
example (k : Fin 8) (rook : { s : Square // s ≠ ⟨k, 7⟩ ∧ s ≠ ⟨k, 5⟩ }) :
    KRK.edgeBoard k rook rook.val = some ⟨.white, .rook⟩ := by
  simp [KRK.edgeBoard, rook.property.1, rook.property.2]

-- The theorem includes the corner and the minimum safe two-file separation.
example : ForcesMate .white (fun _ => KRK.firstRankToEighthRankLift 2) (KRK.edgeStart 0 2) :=
  KRK.eighthRankLift_forcesMate 0 2 (by decide) (by decide) (by decide) _ rfl

-- On move 47 the same lift mates, even at the largest locally consistent halfmove count.
example : ForcesMate .white (fun _ => KRK.firstRankToEighthRankLift 7) (KRK.edgeStart 3 7 92 47) :=
  KRK.eighthRankLift_forcesMate 3 7 (by decide) (by decide) (by decide) _ rfl

#guard match (KRK.edgeStart 3 7 92 47).play (KRK.firstRankToEighthRankLift 7) with
  | .ok q => q.fullmove == 47 && q.halfmove == 93 && q.status == .checkmate .white
  | .error _ => false

#guard !(KRK.edgeStart 3 7 93 47).validate.isOk

-- A rook on the other side of an interior king also mates.
#guard match (KRK.edgeStart 4 0).play (KRK.firstRankToEighthRankLift 0) with
  | .ok q => q.status == .checkmate .white
  | .error _ => false

-- If the rook lands only one file away, Black can capture it.
#guard match (KRK.edgeStart 6 7).play (KRK.firstRankToEighthRankLift 7) with
  | .ok q => q.status == .playable &&
      (q.play ⟨⟨6, 7⟩, ⟨7, 7⟩, none⟩).toOption.any (·.deadByMaterial)
  | .error _ => false

-- Moving the white king one rank back leaves an inward flight square.
#guard match FEN.parse "3k4/8/8/3K4/8/8/8/7R w - - 0 1" >>= (·.play (KRK.firstRankToEighthRankLift 7)) with
  | .ok q => q.status == .playable && (q.play ⟨⟨3, 7⟩, ⟨3, 6⟩, none⟩).isOk
  | .error _ => false

private def rookToEighth : Move := ⟨⟨7, 0⟩, ⟨7, 7⟩, none⟩

-- With the king on d6, Rh8 covers the back rank and mates.
#guard match FEN.parse "3k4/8/3K4/8/8/8/8/7R w - - 0 1" >>= (·.play rookToEighth) with
  | .ok p => p.status == .checkmate .white
  | .error _ => false

-- With the king on d5 instead, Black can answer the same check in several ways.
#guard match FEN.parse "3k4/8/8/3K4/8/8/8/7R w - - 0 1" >>= (·.play rookToEighth) with
  | .ok p => p.status == .playable &&
      [2, 3, 4].all fun f => (p.play ⟨⟨3, 7⟩, ⟨f, 6⟩, none⟩).isOk
  | .error _ => false

#guard match FEN.parse "k7/1RK5/8/8/8/8/8/8 b - - 0 1" with
  | .ok p => p.status == .stalemate
  | .error _ => false

/-- info: 'Chess.KRK.mateFirst_wins_eighthRank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Chess.KRK.mateFirst_wins_eighthRank

-- Even a fallback which tries to stand still cannot override a mating move.
#guard let p := KRK.edgeStart 3 7 92 47
       let chosen := KRK.mateFirst (fun _ => ⟨square "a1", square "a1", none⟩) p
       (p.play chosen).toOption.any (fun q => q.status == .checkmate .white)

-- Far from the edge, the approach position needs another rule.
#guard (FEN.parse "8/3k4/8/2R5/8/K7/8/8 w - - 0 1").toOption.any fun p =>
  (KRK.immediateMate? p).isNone &&
  KRK.mateFirst (fun _ => ⟨square "a3", square "b4", none⟩) p ==
    ⟨square "a3", square "b4", none⟩

end Chess.Tests
