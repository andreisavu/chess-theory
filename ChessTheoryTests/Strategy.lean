import ChessTheory

/-! Single-round and bounded multi-round progress, including rank zero and stalemate. -/
namespace ChessTheory.Tests

/-- info: 'ChessTheory.forcesMate_of_round_progress' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ChessTheory.forcesMate_of_round_progress

example (p q : Position) (choose : Position → Move) (turn : p.turn = .white)
    (played : p.play (choose p) = .ok q) (mate : q.status = .checkmate .white) :
    ForcesMate .white choose p :=
  forcesMate_of_round_progress (covered := fun r => r = p) (fun _ => 0)
    (fun _ h => h.symm ▸ turn) (fun _ h => h.symm ▸ ⟨q, played, Or.inl mate⟩) p rfl

example (p : Position) (choose : Position → Move) (turn : p.turn = .black)
    (stale : p.status = .stalemate) : ¬ ForcesMate .white choose p := by
  intro win
  cases win <;> simp_all

/-- info: 'ChessTheory.forcesMate_of_block_progress' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ChessTheory.forcesMate_of_block_progress

-- Zero budget cannot certify progress from the starting position to itself.
example (side : Color) (choose : Position → Move) (rank : Position → Nat) (p : Position) :
    ¬ RoundProgress side choose (fun r => rank r < rank p) 0 p := by
  intro block
  cases block with
  | reached done => exact Nat.lt_irrefl _ done

-- Some replies reach the lower checkpoint after one round. Other replies can leave the
-- covered region entirely, provided the strategy mates on its second move there.
example {side : Color} {choose : Position → Move} {covered : Position → Prop}
    (rank : Position → Nat)
    (maneuver : ∀ p, covered p → ∃ q, p.turn = side ∧ p.play (choose p) = .ok q ∧
      q.turn = side.opponent ∧ q.status = .playable ∧ ∀ m r, q.play m = .ok r →
        (covered r ∧ rank r < rank p) ∨
        (r.turn = side ∧ ∃ t, r.play (choose r) = .ok t ∧ t.status = .checkmate side))
    (p : Position) (hp : covered p) : ForcesMate side choose p := by
  apply forcesMate_of_block_progress rank 2 _ p hp
  intro start hs
  obtain ⟨q, turn, played, defender, live, replies⟩ := maneuver start hs
  apply RoundProgress.step turn played defender live
  intro m r reply
  obtain done | ⟨attacker, t, chosen, mate⟩ := replies m r reply
  · exact .reached done
  · exact .mate attacker chosen mate

end ChessTheory.Tests
