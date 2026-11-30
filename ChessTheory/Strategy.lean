import ChessTheory.Outcome

/-! Board-level checkmate by a fixed strategy against arbitrary legal replies. -/
namespace ChessTheory

/-- An inductive proof that following `choose` forces checkmate for `side`. -/
inductive ForcesMate (side : Color) (choose : Position → Move) : Position → Prop where
  /-- The desired checkmate has already been reached. -/
  | mate {p} (ending : p.status = .checkmate side) : ForcesMate side choose p
  /-- On its turn the attacking side plays the move specified by the strategy. -/
  | attack {p q} (turn : p.turn = side) (played : p.play (choose p) = .ok q)
      (next : ForcesMate side choose q) : ForcesMate side choose p
  /-- A playable defender position must win for the attacker after every legal reply. -/
  | defend {p} (turn : p.turn = side.opponent) (live : p.status = .playable)
      (replies : ∀ m q, p.play m = .ok q → ForcesMate side choose q) :
      ForcesMate side choose p

/-- A strategy forces board-level mate if every round from a covered attacker position
either mates immediately or leaves a playable defender whose every reply returns to a
covered position of smaller natural-number rank. -/
theorem forcesMate_of_round_progress {side : Color} {choose : Position → Move}
    {covered : Position → Prop} (rank : Position → Nat)
    (onTurn : ∀ p, covered p → p.turn = side)
    (progress : ∀ p, covered p → ∃ q, p.play (choose p) = .ok q ∧
      (q.status = .checkmate side ∨
        (q.turn = side.opponent ∧ q.status = .playable ∧
          ∀ m r, q.play m = .ok r → covered r ∧ rank r < rank p)))
    (p : Position) (hp : covered p) : ForcesMate side choose p := by
  obtain ⟨q, played, ending | ⟨turn, live, replies⟩⟩ := progress p hp
  · exact .attack (onTurn p hp) played (.mate ending)
  · apply ForcesMate.attack (onTurn p hp) played
    apply ForcesMate.defend turn live
    intro m r reply
    obtain ⟨hr, smaller⟩ := replies m r reply
    exact forcesMate_of_round_progress rank onTurn progress r hr
termination_by rank p

/-- Within the round budget, the fixed strategy mates or reaches a checkpoint.
A mating attacker move costs one round even though there is no defender reply. -/
inductive RoundProgress (side : Color) (choose : Position → Move)
    (checkpoint : Position → Prop) : Nat → Position → Prop where
  /-- A branch can finish at a checkpoint with any unused budget. -/
  | reached {n p} (done : checkpoint p) : RoundProgress side choose checkpoint n p
  /-- The chosen move mates immediately. -/
  | mate {n p q} (turn : p.turn = side) (played : p.play (choose p) = .ok q)
      (ending : q.status = .checkmate side) : RoundProgress side choose checkpoint (n + 1) p
  /-- After the chosen move, every legal reply must progress with one fewer round. -/
  | step {n p q} (turn : p.turn = side) (played : p.play (choose p) = .ok q)
      (defender : q.turn = side.opponent) (live : q.status = .playable)
      (replies : ∀ m r, q.play m = .ok r → RoundProgress side choose checkpoint n r) :
      RoundProgress side choose checkpoint (n + 1) p

/-- Finish each branch of a bounded maneuver with the winning proof at its checkpoint. -/
theorem RoundProgress.forcesMate {side choose checkpoint n p}
    (block : RoundProgress side choose checkpoint n p)
    (finish : ∀ r, checkpoint r → ForcesMate side choose r) : ForcesMate side choose p := by
  induction block with
  | reached done => exact finish _ done
  | mate turn played ending => exact .attack turn played (.mate ending)
  | step turn played defender live _ ih => exact .attack turn played (.defend defender live ih)

/-- Rank need only decrease between checkpoints. Intermediate positions may have any rank
and need not be covered. Each branch can reach its checkpoint in a different round. -/
theorem forcesMate_of_block_progress {side choose} {covered : Position → Prop}
    (rank : Position → Nat) (rounds : Nat)
    (progress : ∀ p, covered p →
      RoundProgress side choose (fun r => covered r ∧ rank r < rank p) rounds p)
    (p : Position) (hp : covered p) : ForcesMate side choose p := by
  apply (progress p hp).forcesMate
  intro r ⟨hr, smaller⟩
  exact forcesMate_of_block_progress rank rounds progress r hr
termination_by rank p

end ChessTheory
