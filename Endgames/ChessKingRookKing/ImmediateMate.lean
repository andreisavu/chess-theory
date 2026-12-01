import Chess.Strategy

/-! First priority of the KRK strategy: choose a move that mates immediately. -/
namespace Chess.KRK

/-- On White's turn, return the first legal move and successor giving board-level mate. -/
def immediateMate? (p : Position) : Option (Move × Position) :=
  if p.turn = .white then p.legalMoves.find? (fun entry => entry.2.status == .checkmate .white)
  else none

/-- Every successful selection is a legal White move delivering checkmate. -/
theorem immediateMate_sound {p q : Position} {m : Move} (found : immediateMate? p = some (m,q)) :
    p.turn = .white ∧ p.play m = .ok q ∧ q.status = .checkmate .white := by
  unfold immediateMate? at found
  split at found
  · refine ⟨‹_›, Position.mem_legalMoves_iff.mp (List.mem_of_find?_eq_some found), ?_⟩
    simpa using List.find?_some found
  · contradiction

/-- Continuing to the next strategy rule is justified exactly when there is no mate in one. -/
theorem immediateMate_none_iff {p : Position} (turn : p.turn = .white) :
    immediateMate? p = none ↔ ∀ m q, p.play m = .ok q → q.status ≠ .checkmate .white := by
  simp only [immediateMate?, turn, ↓reduceIte, List.find?_eq_none]
  constructor
  · intro missing m q played
    simpa using missing (m,q) (Position.mem_legalMoves_iff.mpr played)
  · rintro missing ⟨m,q⟩ mem
    simpa using missing m q (Position.mem_legalMoves_iff.mp mem)

/-- Give immediate mate priority over the remaining strategy rules. -/
def mateFirst (fallback : Position → Move) (p : Position) : Move :=
  match immediateMate? p with
  | some (m, _) => m
  | none => fallback p

/-- Every available mate in one is won by the fixed composite strategy, regardless
of its fallback or which mating move is encountered first. -/
theorem mateFirst_forcesMate (fallback : Position → Move) {p : Position}
    (turn : p.turn = .white) (available : ∃ m q, p.play m = .ok q ∧ q.status = .checkmate .white) :
    ForcesMate .white (mateFirst fallback) p := by
  cases found : immediateMate? p with
  | none =>
    obtain ⟨m,q,played,mate⟩ := available
    exact False.elim (immediateMate_none_iff turn |>.mp found m q played mate)
  | some entry =>
    obtain ⟨m,q⟩ := entry
    obtain ⟨_, played, mate⟩ := immediateMate_sound found
    exact .attack turn (by simpa [mateFirst, found] using played) (.mate mate)

end Chess.KRK
