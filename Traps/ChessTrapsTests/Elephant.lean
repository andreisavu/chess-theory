import Chess
import ChessTraps

open Chess

private def prefixMoves : List Move := [
  ⟨square "d2", square "d4", none⟩, ⟨square "d7", square "d5", none⟩,
  ⟨square "c2", square "c4", none⟩, ⟨square "e7", square "e6", none⟩,
  ⟨square "b1", square "c3", none⟩, ⟨square "g8", square "f6", none⟩,
  ⟨square "c1", square "g5", none⟩, ⟨square "b8", square "d7", none⟩,
  ⟨square "c4", square "d5", none⟩]

private def beforeOffer : Option Position :=
  prefixMoves.foldlM (fun p m => (p.play m).toOption) Position.initial

private def offer : Move := ⟨square "e6", square "d5", none⟩
private def bait : Move := ⟨square "c3", square "d5", none⟩
private def decline : Move := ⟨square "e2", square "e3", none⟩

private def pieceValue : PieceKind → Int
  | .pawn => 1
  | .bishop | .knight => 3
  | .rook => 5
  | .queen => 9
  | .king => 0

private def balance (p : Position) : Int := p.board.materialBalance .black pieceValue

private def candidates (p : Position) : List Move :=
  if p.fullmove == 6 then [⟨square "f6", square "d5", none⟩]
  else Move.candidates.filter fun m =>
    (p.board m.source).any (fun piece => piece.color == .black) &&
      ((p.board m.to).any (fun piece => piece.color == .white) ||
        m == ⟨square "f8", square "b4", none⟩)

private def safe (p : Position) : Prop :=
  (p.status = .playable ∨ p.status = .checkmate .black) ∧ balance p ≥ 2

private def safe? (p : Position) : Bool :=
  decide (balance p ≥ 2) && (p.hasLegalMove || p.status == .checkmate .black)

private theorem safe_of_check {p : Position} (checked : safe? p = true) : safe p := by
  simp [safe?, Bool.and_eq_true, Bool.or_eq_true] at checked
  refine ⟨?_, checked.1⟩
  rcases checked.2 with moves | mate
  · left
    unfold Position.status
    cases valid : p.validate with
    | error _ => simp [Position.hasLegalMove, valid] at moves
    | ok _ => simp [moves, Except.isOk, Except.toBool]
  · exact Or.inr mate

private def secure (p : Position) : Bool :=
  decide (balance p ≥ 2) && (p.status == .checkmate .black ||
    (p.status == .playable && (if p.turn == .black then
      p.analysisMoves.any fun (_, q) => safe? q
    else p.analysisMoves.all fun (_, q) => safe? q)))

private theorem secure_of_check {p : Position} (checked : secure p = true) :
    HoldsFor .black safe 1 p := by
  simp [secure, Bool.and_eq_true, Bool.or_eq_true] at checked
  obtain ⟨balanceEnough, mate | ⟨live, replies⟩⟩ := checked
  · exact ⟨⟨Or.inr mate, balanceEnough⟩, fun live => by simp [mate] at live⟩
  · refine ⟨⟨Or.inl live, balanceEnough⟩, fun _ => ?_⟩
    by_cases turn : p.turn = .black
    · simp [turn] at replies
      obtain ⟨m, q, mem, good⟩ := replies
      simp only [ite_eq_left turn]
      exact ⟨m, q, Position.mem_analysisMoves_iff.mp mem, safe_of_check good⟩
    · simp [turn] at replies
      simp only [ite_eq_right turn]
      intro m q played
      exact safe_of_check (replies m q (Position.mem_analysisMoves_iff.mpr played))

private theorem safe_check {p : Position} (h : safe p) : safe? p = true := by
  simp [safe?, h.2]
  rcases h.1 with live | mate
  · left
    unfold Position.status at live
    split at live <;> try contradiction
    split at live <;> simp_all
    split at live <;> contradiction
  · exact Or.inr mate

private theorem secure_check {p : Position} (h : HoldsFor .black safe 1 p) :
    secure p = true := by
  obtain ⟨⟨live | mate, enough⟩, next⟩ := h
  · have next := next live
    simp [secure, enough, live]
    by_cases turn : p.turn = .black
    · simp [turn] at next ⊢
      obtain ⟨m, q, played, good⟩ := next
      exact ⟨m, q, Position.mem_analysisMoves_iff.mpr played, safe_check good⟩
    · simp [turn] at next ⊢
      intro m q mem
      exact safe_check (next m q (Position.mem_analysisMoves_iff.mp mem))
  · simp [secure, enough, mate]

private def defenseMoves (p : Position) : List (Move × Position) :=
  if p.turn == .black then p.analysisMoves
  else
    let score := fun (reply : Move × Position) =>
      ((p.board reply.1.to).map fun piece => pieceValue piece.kind).getD 0
    p.analysisMoves.mergeSort fun a b => score a ≥ score b

private theorem defenseMoves_covers {p : Position} {m : Move} {q : Position}
    (turn : p.turn = .black) (played : p.play m = .ok q) : (m, q) ∈ defenseMoves p := by
  simpa [defenseMoves, turn] using Position.mem_analysisMoves_iff.mpr played

private theorem defenseMoves_legal {p : Position} {m : Move} {q : Position}
    (turn : p.turn ≠ .black) (mem : (m, q) ∈ defenseMoves p) : p.play m = .ok q := by
  apply Position.mem_analysisMoves_iff.mp
  simpa [defenseMoves, turn, List.mem_mergeSort] using mem

private theorem defense_of_check {p : Position} {n : Nat}
    (checked : Traps.checkDefense .black secure defenseMoves n p = true) :
    ¬ ForcesWithin .black (HoldsFor .black safe 1) n p :=
  Traps.checkDefense_sound .black secure defenseMoves
    (fun _ _ _ => defenseMoves_covers) (fun _ _ _ => defenseMoves_legal)
    _ (fun _ => secure_check) n p checked

private theorem punishment_of_check {p : Position}
    (checked : Traps.checkTactic .black secure candidates 7 p = true) :
    ForcesWithin .black (HoldsFor .black safe 1) 7 p :=
  Traps.checkTactic_sound .black secure candidates _ (fun _ => secure_of_check) 7 p checked

private def target : Traps.MaterialTarget :=
  ⟨pieceValue, 3, by decide, 1⟩

private theorem secured_eq {p : Position} (baseline : balance p = -1) :
    target.secured .black p = HoldsFor .black safe 1 := by
  change HoldsFor .black (fun q =>
    (q.status = .playable ∨ q.status = .checkmate .black) ∧ balance q ≥ balance p + 3) 1 = _
  rw [baseline]
  rfl

private def checkOpeningDefense (p : Position) : Bool :=
  !secure p &&
    ((defenseMoves p).map fun (_, q) =>
      Task.spawn fun _ => Traps.checkDefense .black secure defenseMoves 6 q).all Task.get

private theorem checkOpeningDefense_eq (p : Position) (turn : p.turn = .black) :
    checkOpeningDefense p = Traps.checkDefense .black secure defenseMoves 7 p := by
  simp [checkOpeningDefense, Traps.checkDefense, turn, List.all_map, Function.comp_def, Task.spawn]

/-- Replay the opening and assemble all three bounded claims into one certificate. -/
private def elephantCertificate : Option (Σ p : Position, Traps.MaterialTrap p target 1 7) := do
  let p ← beforeOffer
  match offered : p.play offer with
  | .error _ => none
  | .ok choice =>
    match took : choice.play bait, declined : choice.play decline with
    | .ok triggered, .ok escaped =>
      if turn : p.turn = .black then
        if baseline : balance p = -1 then
          if delayed : Traps.checkDefense .black secure defenseMoves 1 triggered = true then
            if forced : Traps.checkTactic .black secure candidates 7 triggered = true then
              if escapeTurn : escaped.turn = .black then
                if avoids : checkOpeningDefense escaped = true then
                  some ⟨p, {
                    offer, bait, escape := decline, choice, triggered, escaped
                    offered, took, declined, depth := by decide
                    delayed := by simpa only [turn, secured_eq baseline] using
                      defense_of_check delayed
                    forced := by simpa only [turn, secured_eq baseline] using
                      punishment_of_check forced
                    avoids := by simpa only [turn, secured_eq baseline] using
                      defense_of_check ((checkOpeningDefense_eq escaped escapeTurn).symm.trans avoids)
                  }⟩
                else none
              else none
            else none
          else none
        else none
      else none
    | _, _ => none

#guard elephantCertificate.isSome
