import ChessKingRookKing.KingReply
import ChessKingRookKing.ReadyToMate

namespace Chess.KRK

-- With only a king to give check, any check on Black would also check White.
private theorem loneWhite_not_checking {p : Position} {w : Square}
    (only : ∀ s pc, p.board s = some pc → pc.color = .white → s = w ∧ pc.kind = .king)
    (safe : p.inCheck .white = false) : p.inCheck .black = false := by
  cases hit : p.inCheck .black with
  | false => rfl
  | true =>
    obtain ⟨k,_,target⟩ := List.any_eq_true.mp hit
    simp only [Bool.and_eq_true] at target
    obtain ⟨bk,attacked⟩ := target
    have black : p.board k = some ⟨.black,.king⟩ := by simpa using bk
    obtain ⟨s,_,src⟩ := List.any_eq_true.mp attacked
    change ((p.board s).any (·.color == .white) && p.board.attacksFrom s k) = true at src
    simp only [Bool.and_eq_true] at src
    obtain ⟨color,attack⟩ := src
    cases occ : p.board s with
    | none => simp [occ] at color
    | some pc =>
      have white : pc.color = .white := by simpa [occ] using color
      have kind := (only s pc occ white).2
      have wk : p.board s = some ⟨.white,.king⟩ := by cases pc; simp_all
      have reverse : p.board.attacksFrom k s = true := by
        have dx : fileGap k s = fileGap s k := Nat.add_comm _ _
        have dy : rankGap k s = rankGap s k := Nat.add_comm _ _
        simpa [Board.attacksFrom, wk, black, PieceKind.isSlider, Piece.attacksOnEmptyBoard, dx, dy] using attack
      have checked := Position.inCheck_of_attacksFrom wk black reverse
      simp [safe] at checked

/-- A legal Black reply taking the rook leaves White without mate in one. -/
theorem Placement.noImmediateMate_after_rookCapture {p next : Position} {w r k m}
    (h : Placement p.board w r k) (black : p.turn = .black) (rights : p.castling = {})
    (played : p.play m = .ok next) (taken : m.to = r) : immediateMate? next = none := by
  have tr := Position.loneKing_step (fun _ _ occ side => h.onlyBlack occ (side.trans black))
    (fun wing => by cases wing <;> simp [black, rights, CastlingRights.has]) played
  have white : next.turn = .white := by simp [tr.turn,black,Color.opponent]
  have emptyRights := tr.preservesEmptyCastling rights
  have only (s pc) (occ : next.board s = some pc) (side : pc.color = next.turn) :
      s = w ∧ pc.kind = .king := by
    rw [tr.board, taken, black] at occ
    by_cases sr : s = r
    · simp [Board.place,sr] at occ
      subst pc; simp [white] at side
    simp only [Board.place, sr, ↓reduceIte] at occ
    by_cases sk : s = k
    · simp [sk] at occ
    simp only [sk, ↓reduceIte] at occ
    by_cases sw : s = w
    · simp [sw,h.whiteKing] at occ
      subst pc; exact ⟨sw,rfl⟩
    · simp [h.empty s sw sr sk] at occ
  apply (immediateMate_none_iff white).2
  intro move q accepted
  have step := Position.loneKing_step only
    (fun wing => by cases wing <;> simp [white,emptyRights,CastlingRights.has]) accepted
  have onlyAfter (s pc) (occ : q.board s = some pc) (side : pc.color = .white) :
      s = move.to ∧ pc.kind = .king := by
    rw [step.board, white] at occ
    by_cases dst : s = move.to
    · simp [Board.place,dst] at occ
      subst pc; exact ⟨dst,rfl⟩
    simp only [Board.place, dst, ↓reduceIte] at occ
    by_cases old : s = w
    · simp [old] at occ
    · simp [old] at occ
      exact False.elim (old (only s pc occ (side.trans white.symm)).1)
  have noCheck := loneWhite_not_checking onlyAfter (white ▸ step.safe)
  simp [Position.status, step.turn, white, Color.opponent, noCheck]
  cases q.validate.isOk <;> cases q.hasLegalMove <;> decide

/-- A single available rook capture refutes a proposed mate-in-two preparation. -/
theorem Placement.not_readyToMate_of_rookCapture {p next : Position} {w r k m}
    (h : Placement p.board w r k) (black : p.turn = .black) (rights : p.castling = {})
    (played : p.play m = .ok next) (taken : m.to = r) : readyToMate p = false := by
  cases ready : readyToMate p with
  | false => rfl
  | true =>
    obtain ⟨move,q,found⟩ := (readyToMate_iff.mp ready).2.2 _ _ played
    rw [h.noImmediateMate_after_rookCapture black rights played taken] at found
    contradiction

end Chess.KRK
