import Chess.RetrogradeBoundary
import ChessKingPawnKing.PromotionTable
import ChessKingPawnKing.SeventhRankMove

namespace Chess.KPK.PromotionTable

private theorem sourceOfPlay {p q : Position} {m : Move} (played : p.play m = .ok q) :
    ∃ pc, p.board m.source = some pc ∧ pc.color = p.turn := by
  have core := Position.moveCore_of_play played
  cases occ : p.board m.source with
  | none => simp [Position.moveCore,occ] at core
  | some pc =>
    by_cases side : pc.color = p.turn
    · exact ⟨pc,rfl,side⟩
    · simp [Position.moveCore,occ,side,bind,Except.bind,throw,throwThe,MonadExceptOf.throw] at core

/-- Material invariant after Black takes the last pawn. -/
def KingsOnly (p : Position) := p.castling = {} ∧ ∀ s pc, p.board s = some pc → pc.kind = .king

private theorem bareNever (p : Position) (h : KingsOnly p) (n : Nat) :
    ¬ ForcesWithin .white (fun q => goal q = true) n p := by
  apply Retrograde.unreachable_of_invariant (safe := KingsOnly) _ _ n p h
  · intro t inv
    cases occ : t.board (square "b8") with
    | none => simp [goal,occ]
    | some pc => simp [goal,occ,inv.2 _ _ occ]
  · intro t m q inv played
    obtain ⟨pc,occ,side⟩ := sourceOfPlay played
    have piece : pc = ⟨t.turn,.king⟩ := by have pk := inv.2 _ _ occ; cases pc; simp_all
    have tr := Position.king_step_of_play (piece ▸ occ) inv.1 played
    refine ⟨tr.preservesEmptyCastling inv.1,?_⟩
    intro s a atS
    simp only [tr.board,Board.place] at atS
    split at atS
    · cases atS; rfl
    · split at atS <;> first | contradiction | exact inv.2 _ _ atS

private theorem decode (w k : Square) (b : Bool) :
    sq (key w k b / 128) = w ∧ sq (key w k b / 2) = k ∧
    key w k b % 2 = b.toNat ∧ key w k b < promoted := by
  rcases w with ⟨⟨x,hx⟩,⟨y,hy⟩⟩
  rcases k with ⟨⟨u,hu⟩,⟨v,hv⟩⟩
  cases b <;> simp [sq,key,number,promoted,Fin.ofNat,Square.mk.injEq,Fin.ext_iff] <;> omega

/-- Canonical KPK placement with arbitrary admissible clocks. -/
def Normal (i : Nat) (p : Position) :=
  i < promoted ∧ sq (i/128) ≠ sq (i/2) ∧ sq (i/128) ≠ pawn ∧ sq (i/2) ≠ pawn ∧
  SameState p (boardAt i) ∧ p.LocallyConsistent

private theorem canonical {i p} (h : Normal i p) : (boardAt i).LocallyConsistent :=
  h.2.2.2.2.1.valid h.2.2.2.2.2 h.2.2.2.2.1.2.2.2 (by exact Nat.zero_lt_one) (Nat.zero_le _)

/-- Semantic relation for the two exits and the ordinary placements. -/
inductive AtKey : Nat → Position → Prop where
  /-- A concrete valid three-piece board. -/
  | normal {i p} (h : Normal i p) : AtKey i p
  /-- The promoted piece already occupies b8. -/
  | win {p} (h : goal p = true) : AtKey promoted p
  /-- Only kings remain and castling is unavailable. -/
  | loss {p} (h : KingsOnly p) : AtKey captured p

private theorem origin {i p q m} (h : Normal i p) (played : p.play m = .ok q) :
    (m.source = sq (i/128) ∧ p.turn = .white ∧ p.board m.source = some ⟨p.turn,.king⟩) ∨
    (m.source = sq (i/2) ∧ p.turn = .black ∧ p.board m.source = some ⟨p.turn,.king⟩) ∨
    (m.source = pawn ∧ p.turn = .white) := by
  obtain ⟨pc,occ,side⟩ := sourceOfPlay played
  have original := occ
  rw [h.2.2.2.2.1.1] at occ
  change pieces _ _ _ = _ at occ
  unfold pieces at occ
  split at occ <;> try split at occ <;> try split at occ <;> try contradiction
  all_goals cases occ; simp_all [Eq.comm]

private theorem pawnMove {i p q m} (h : Normal i p) (src : m.source = pawn)
    (turn : p.turn = .white) (played : p.play m = .ok q) :
    ∃ kind, m = ⟨pawn,square "b8",some kind⟩ ∧ p.board (square "b8") = none ∧
      q = promotionResult p kind := by
  obtain ⟨_,_,wp,kp,same,_⟩ := h
  apply pawnCore turn src _ same.2.2.1 same.2.2.2 _ played
  · rw [same.1]; change pieces _ _ pawn = _
    simp [pieces,Ne.symm wp,Ne.symm kp]
  · intro pc occ
    rw [same.1] at occ
    change pieces _ _ _ = _ at occ
    unfold pieces at occ
    repeat' split at occ
    all_goals cases occ <;> decide

private theorem transfer {i p t m q} (h : Normal i p) (ht : Normal i t)
    (played : p.play m = .ok q) : ∃ u, t.play m = .ok u := by
  let same := h.2.2.2.2.1.trans ht.2.2.2.2.1.symm
  rcases origin h played with ⟨_,_,src⟩ | ⟨_,_,src⟩ | ⟨src,turn⟩
  · obtain ⟨u,legal,_⟩ := same.kingPlay ht.2.2.2.2.2 h.2.2.2.2.1.2.2.1 src played
    exact ⟨u,legal⟩
  · obtain ⟨u,legal,_⟩ := same.kingPlay ht.2.2.2.2.2 h.2.2.2.2.1.2.2.1 src played
    exact ⟨u,legal⟩
  · obtain ⟨kind,rfl,empty,rfl⟩ := pawnMove h src turn played
    have occ : p.board pawn = some ⟨.white,.pawn⟩ := by
      rw [h.2.2.2.2.1.1]; change pieces _ _ pawn = _
      simp [pieces,Ne.symm h.2.2.1,Ne.symm h.2.2.2.1]
    exact ⟨_,promotionPlay same ht.2.2.2.2.2 (Position.play_preserves_localConsistency played)
      turn h.2.2.2.2.1.2.2.1 occ empty⟩

/-- Relate a concrete KPK position to its key using only its placement and legal metadata. -/
theorem AtKey.ofPlacement {q w k b} (wk : w ≠ k) (wp : w ≠ pawn) (kp : k ≠ pawn)
    (board : q.board = pieces w k) (turn : q.turn = if b then .black else .white)
    (rights : q.castling = {}) (ep : q.enPassant = none) (valid : q.LocallyConsistent) :
    AtKey (key w k b) q := by
  obtain ⟨dw,dk,parity,lt⟩ := decode w k b
  apply AtKey.normal
  refine ⟨lt,by simpa only [dw,dk] using wk,by simpa only [dw] using wp,by simpa only [dk] using kp,⟨?_,?_,rights,ep⟩,valid⟩
  · simp [boardAt,dw,dk,board]
  · cases b <;> simp_all [boardAt]

private theorem classify {i p m q} (h : Normal i p) (played : p.play m = .ok q) :
    AtKey (nextKey i m) q := by
  obtain ⟨lt,wk,wp,kp,same,valid⟩ := h
  have board : p.board = pieces (sq (i/128)) (sq (i/2)) := same.1
  have color : p.turn = if i % 2 == 0 then .white else .black := same.2.1
  have rights : p.castling = {} := same.2.2.1
  have ownW : p.board (sq (i/128)) = some ⟨.white,.king⟩ := by simp [board,pieces]
  have ownK : p.board (sq (i/2)) = some ⟨.black,.king⟩ := by simp [board,pieces,Ne.symm wk]
  have ownP : p.board pawn = some ⟨.white,.pawn⟩ := by simp [board,pieces,Ne.symm wp,Ne.symm kp]
  have dw : m.to ≠ sq (i/128) := fun eq => p.play_target_ne_king played (eq ▸ ownW)
  have dk : m.to ≠ sq (i/2) := fun eq => p.play_target_ne_king played (eq ▸ ownK)
  have dom : Normal i p := ⟨lt,wk,wp,kp,same,valid⟩
  rcases origin dom played with ⟨src,turn,king⟩ | ⟨src,turn,king⟩ | ⟨src,turn⟩
  · have tr := Position.king_step_of_play king rights played
    have dp : m.to ≠ pawn := by
      intro eq
      have dst : p.board m.to = some ⟨.white,.pawn⟩ := eq ▸ ownP
      have core := Position.moveCore_of_play played
      simp [Position.moveCore,king,turn,dst,bind,Except.bind,throw,throwThe,MonadExceptOf.throw] at core
    have par : i % 2 = 0 := by split at color <;> simp_all
    simp [nextKey,tr.noPromotion,dp,par]
    apply AtKey.ofPlacement dk dp kp _ (by simp [tr.turn,turn,Color.opponent])
      (tr.preservesEmptyCastling rights) tr.noEnPassant (Position.play_preserves_localConsistency played)
    rw [tr.board,src,board,turn]
    funext s
    simp only [Board.place,pieces]
    grind
  · have tr := Position.king_step_of_play king rights played
    have par : i % 2 ≠ 0 := by split at color <;> simp_all
    by_cases dp : m.to = pawn
    · simp [nextKey,tr.noPromotion,dp]
      apply AtKey.loss
      refine ⟨tr.preservesEmptyCastling rights,?_⟩
      intro s pc occ
      simp only [tr.board,src,board,turn,dp,Board.place,pieces] at occ
      grind
    · simp [nextKey,tr.noPromotion,dp,par]
      apply AtKey.ofPlacement (Ne.symm dw) wp dp _ (by simp [tr.turn,turn,Color.opponent])
        (tr.preservesEmptyCastling rights) tr.noEnPassant (Position.play_preserves_localConsistency played)
      rw [tr.board,src,board,turn]
      funext s
      simp only [Board.place,pieces]
      grind
  · obtain ⟨kind,rfl,_,rfl⟩ := pawnMove dom src turn played
    apply AtKey.win
    cases kind <;> rfl

private theorem ordinaryEdges {i : Fin graph.edges.size} {p} (h : Normal i.val p) (m : Move) (j : Nat) :
    (m,j) ∈ graph.edges[i.val] ↔ (∃ q, p.play m = .ok q) ∧ j = nextKey i m := by
  have ⟨lt,wk,wp,kp,same,_⟩ := h
  have canon : Normal i (boardAt i) :=
    ⟨lt,wk,wp,kp,⟨rfl,rfl,rfl,rfl⟩,canonical h⟩
  simp [graph,moves,Nat.not_le.mpr lt,wk,wp,kp,List.mem_map,Prod.exists,
    Position.mem_analysisMoves_iff]
  constructor
  · rintro ⟨_,⟨q,played⟩,rfl,eq⟩
    exact ⟨transfer canon h played,eq.symm⟩
  · rintro ⟨⟨q,played⟩,rfl⟩
    exact ⟨m,@transfer i.val p (boardAt i.val) m q h canon played,rfl,rfl⟩

/-- The full b7 graph represents board-level promotion, including both exits. -/
theorem objectiveModel : Retrograde.ObjectiveModel graph .white (· == promoted) goal AtKey := by
  constructor
  · intro j q r
    simp only [graph,Array.size_ofFn]
    cases r with
    | normal h => have lt := h.1; unfold promoted at lt; omega
    | win _ => decide
    | loss _ => decide
  · intro i p rep
    generalize eq : i.val = j at rep
    cases rep with
    | win yes => exact .reached (by simp [eq]) yes
    | loss bare =>
      apply Retrograde.Row.unreachable (by rw [eq]; decide) _ (bareNever _ bare)
      rw [Fin.getElem_fin]
      simp only [graph,Array.getElem_ofFn,eq]
      rfl
    | normal h =>
      rw [← eq] at h
      have edges := @ordinaryEdges i p h
      have board := h.2.2.2.2.1.1
      have lt := h.1
      apply Retrograde.Row.ordinary
      · have ne : i.val ≠ promoted := Nat.ne_of_lt lt
        change (i.val == promoted) = goal p
        rw [beq_eq_false_iff_ne.mpr ne]
        simp only [goal,board,boardAt,pieces]
        by_cases w : square "b8" = sq (i.val/128) <;> by_cases k : square "b8" = sq (i.val/2) <;> simp [w,k,Ne.symm h.2.1]
        decide
      · have color := h.2.2.2.2.1.2.1
        change p.turn = (if i.val % 2 == 0 then .white else .black) at color
        simp [graph,color]; split <;> simp_all
      · apply Bool.eq_iff_iff.mpr
        simp [Retrograde.playable_iff_exists]
        constructor
        · intro nonempty
          obtain ⟨e,mem⟩ := List.exists_mem_of_ne_nil _ nonempty
          exact ⟨e.1,((edges e.1 e.2).mp mem).1⟩
        · rintro ⟨m,q,played⟩ empty
          have mem := (edges m _).mpr ⟨⟨q,played⟩,rfl⟩
          simp [empty] at mem
      · intro m j mem
        obtain ⟨⟨q,played⟩,rfl⟩ := (edges m j).mp mem
        exact ⟨q,played,classify h played⟩
      · intro m q played
        exact ⟨_,(edges m _).mpr ⟨⟨q,played⟩,rfl⟩,classify h played⟩

/-- Every represented b7 position and every ply budget agrees with ForcesWithin.
Ordinary positions may have any locally consistent move clocks. -/
theorem layers_iff_forcesWithin (n : Nat) (i : Fin graph.edges.size) (p : Position)
    (rep : AtKey i.val p) :
    (graph.layer (· == promoted) n)[i] = true ↔ ForcesWithin .white (fun q => goal q = true) n p :=
  objectiveModel.layers n i p rep

/-- Direct entry point for any distinct KPK placement with the pawn on b7,
either player to move, no special rights and any valid clocks. -/
theorem placement_layers (w k : Square) (black : Bool) (p : Position)
    (wk : w ≠ k) (wp : w ≠ pawn) (kp : k ≠ pawn) (board : p.board = pieces w k)
    (turn : p.turn = if black then .black else .white) (rights : p.castling = {})
    (ep : p.enPassant = none) (valid : p.LocallyConsistent) (n : Nat) :
    ∃ i : Fin graph.edges.size, i.val = key w k black ∧
      ((graph.layer (· == promoted) n)[i] = true ↔ ForcesWithin .white (fun q => goal q = true) n p) := by
  have rep := AtKey.ofPlacement wk wp kp board turn rights ep valid
  exact ⟨⟨_,objectiveModel.bounded _ _ rep⟩,rfl,layers_iff_forcesWithin n _ p rep⟩

/-- The entire b7 table solves successfully. The two absorbing keys and
every ordinary successor belong to the finite graph. -/
theorem solve_exists : ∃ s, graph.solve (· == promoted) = .ok s := by
  apply Retrograde.Graph.solve_exists
  simp only [Array.all_eq_true,List.all_eq_true]
  intro i bound e edge
  simp only [graph,Array.getElem_ofFn,moves] at edge
  split at edge
  · exact False.elim (List.not_mem_nil edge)
  · change e ∈ List.map _ _ at edge
    obtain ⟨⟨m,q⟩,_,rfl⟩ := List.mem_map.mp edge
    simp only [decide_eq_true_eq,graph,Array.size_ofFn,nextKey]
    repeat' split
    all_goals first | decide | exact Nat.lt_trans (decode _ _ _).2.2.2 (by decide : promoted < 8194)

/-- The public lookup for any represented key is the least sufficient ply budget,
or none precisely when White can never force the promotion objective. -/
theorem distance_spec {s : Retrograde.Solved} (ok : graph.solve (· == promoted) = .ok s)
    (i : Fin s.graph.edges.size) (p : Position) (rep : AtKey i.val p) :
    match s.distance i with
    | none => ∀ n, ¬ ForcesWithin .white (fun q => goal q = true) n p
    | some d => ForcesWithin .white (fun q => goal q = true) d p ∧
        ∀ k < d, ¬ ForcesWithin .white (fun q => goal q = true) k p := by
  let j : Fin graph.edges.size := ⟨i.val,objectiveModel.bounded _ _ rep⟩
  have spec := Retrograde.Graph.solve_firstEntry ok j
  have semantics : (fun n => (graph.layer (· == promoted) n)[j] = true) =
      fun n => ForcesWithin .white (fun q => goal q = true) n p :=
    funext fun n => propext (layers_iff_forcesWithin n j p rep)
  rw [semantics] at spec
  change Retrograde.FirstEntry _ s.encoded[i.val]! at spec
  cases d : s.encoded[i.val]! <;> rw [d] at spec <;>
    simpa only [Retrograde.Solved.distance,d,Retrograde.FirstEntry] using spec

end Chess.KPK.PromotionTable
