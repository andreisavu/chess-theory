import ChessKingRookKing.ImmediateMate

/-! The ReadyToMate branch of the Bratko-style KRK strategy (§3 of
[Marić, Janičić and Maliković](https://poincare.matf.bg.ac.rs/~janicic/papers/2015-cade-krk.pdf)).
Check one defender reply and one mating move per branch. -/
namespace Chess.KRK

/-- A live Black turn where every legal reply gives White an immediate mate. -/
def readyToMate (q : Position) : Bool :=
  q.turn == .black && q.status == .playable &&
    q.legalMoves.all (fun reply => (immediateMate? reply.2).isSome)

/-- Inspect exactly the legal Black replies. Playability excludes stalemate. -/
theorem readyToMate_iff {q : Position} :
    readyToMate q = true ↔ q.turn = .black ∧ q.status = .playable ∧
      ∀ m r, q.play m = .ok r → ∃ finish endPos, immediateMate? r = some (finish, endPos) := by
  simp only [readyToMate, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, Option.isSome_iff_exists]
  constructor
  · rintro ⟨⟨turn,live⟩,all⟩
    refine ⟨turn,live,?_⟩
    intro m r reply
    obtain ⟨⟨finish,endPos⟩, found⟩ := all (m,r) (Position.mem_legalMoves_iff.mpr reply)
    exact ⟨finish,endPos,found⟩
  · rintro ⟨turn,live,all⟩
    refine ⟨⟨turn,live⟩,?_⟩
    rintro ⟨m,r⟩ mem
    obtain ⟨finish,endPos,found⟩ := all m r (Position.mem_legalMoves_iff.mp mem)
    exact ⟨(finish,endPos),found⟩

/-- First legal White move giving Black a ready-to-mate position. -/
def prepareMate? (p : Position) : Option (Move × Position) :=
  if p.turn = .white then p.legalMoves.find? (fun entry => readyToMate entry.2) else none

theorem prepareMate_none_iff {p : Position} (turn : p.turn = .white) :
    prepareMate? p = none ↔ ∀ m q, p.play m = .ok q → readyToMate q = false := by
  simp only [prepareMate?, turn, ↓reduceIte, List.find?_eq_none]
  constructor
  · intro missing m q played
    simpa using missing (m,q) (Position.mem_legalMoves_iff.mpr played)
  · rintro missing ⟨m,q⟩ mem
    simp [missing m q (Position.mem_legalMoves_iff.mp mem)]

/-- Play an immediate mate first, then try a preparation before continuing. -/
def mateInTwoFirst (fallback : Position → Move) : Position → Move :=
  mateFirst fun p => match prepareMate? p with
    | some (m, _) => m
    | none => fallback p

private theorem selectedMate {fallback : Position → Move} {p q : Position} {m : Move}
    (found : immediateMate? p = some (m,q)) (n : Nat) :
    RoundProgress .white (mateInTwoFirst fallback) (fun _ => False) (n+1) p := by
  obtain ⟨turn,played,ended⟩ := immediateMate_sound found
  exact .mate turn (by simpa [mateInTwoFirst, mateFirst, found] using played) ended

/-- Within two White moves the composite strategy mates on every branch whenever
White has an immediate mate or a legal preparation. -/
theorem mateInTwoFirst_progress (fallback : Position → Move) {p : Position}
    (turn : p.turn = .white)
    (available : (∃ m q, p.play m = .ok q ∧ q.status = .checkmate .white) ∨
      (∃ m q, p.play m = .ok q ∧ readyToMate q = true)) :
    RoundProgress .white (mateInTwoFirst fallback) (fun _ => False) 2 p := by
  cases immediate : immediateMate? p with
  | some entry => obtain ⟨m,q⟩ := entry; exact selectedMate immediate 1
  | none =>
    cases prep : prepareMate? p with
    | none =>
      rcases available with ⟨m,q,played,mate⟩ | ⟨m,q,played,ready⟩
      · exact False.elim ((immediateMate_none_iff turn).mp immediate m q played mate)
      · have failed := (prepareMate_none_iff turn).mp prep m q played
        simp [ready] at failed
    | some entry =>
      obtain ⟨m,q⟩ := entry
      simp only [prepareMate?, turn, ↓reduceIte] at prep
      have played := Position.mem_legalMoves_iff.mp (List.mem_of_find?_eq_some prep)
      obtain ⟨black, live, replies⟩ := readyToMate_iff.mp (List.find?_some (p := fun entry : Move × Position => readyToMate entry.2) prep)
      have chosen : mateInTwoFirst fallback p = m := by
        unfold mateInTwoFirst mateFirst
        simp [immediate, prepareMate?, turn, prep]
      apply RoundProgress.step turn (chosen ▸ played) black live
      intro move next reply
      obtain ⟨finish,endPos,found⟩ := replies move next reply
      exact selectedMate found 0

end Chess.KRK
