import ChessKingRookKing.StrategyClocks
import ChessKingRookKing.SmallRoom

namespace Chess.KRK

/-- Reconstruct an admitted position from its known pieces and its own clocks. -/
theorem Start.eq_of_placement {p : Position} {w r k} (s : Start p) (h : Placement p.board w r k) :
    p = startPosition w r k p.halfmove p.fullmove := by
  obtain ⟨a,b,c,ok,_,_,eq⟩ := (start_iff_coordinates p).mp s
  have realized := placement_startPosition ok p.halfmove p.fullmove
  rw [← eq] at realized
  have same := h.pieceSquares.symm.trans realized.pieceSquares
  obtain ⟨rfl,rfl,rfl⟩ := (by simpa using same : w = a ∧ r = b ∧ k = c)
  exact eq

/-- Unused rounds may be added to a proved upper bound. -/
theorem extend_budget {side choose checkpoint n p} (extra : Nat)
    (block : RoundProgress side choose checkpoint n p) : RoundProgress side choose checkpoint (extra+n) p := by
  induction block with
  | reached done => exact .reached done
  | mate turn played ending => exact .mate turn played ending
  | step turn played black live _ ih => exact .step turn played black live ih

/-- To establish a bound of at least two White moves, it suffices to
handle positions where neither of the first two mating priorities applies. -/
theorem matePriorities_or_continue {p : Position} (start : Start p) (fallback : Position → Move)
    (n : Nat) (rest : immediateMate? p = none → prepareMate? p = none →
      RoundProgress .white (strategy fallback) (fun _ => False) (n+2) p) :
    RoundProgress .white (strategy fallback) (fun _ => False) (n+2) p := by
  have earlier (available : (∃ move s, p.play move = .ok s ∧ s.status = .checkmate .white) ∨
      (∃ move s, p.play move = .ok s ∧ readyToMate s = true)) : RoundProgress .white (strategy fallback) (fun _ => False) (n+2) p := by
    have win : RoundProgress .white (strategy fallback) (fun _ => False) 2 p :=
      mateInTwoFirst_progress _ start.whiteTurn available
    exact extend_budget n win
  cases mate : immediateMate? p
  case some entry =>
    obtain ⟨_,played,ending⟩ := immediateMate_sound mate
    exact earlier (.inl ⟨_,_,played,ending⟩)
  cases prep : prepareMate? p
  case some entry =>
    simp only [prepareMate?,start.whiteTurn,↓reduceIte] at prep
    exact earlier (.inr ⟨_,_,Position.mem_legalMoves_iff.mp (List.mem_of_find?_eq_some prep),
      List.find?_some (p := fun e : Move × Position => readyToMate e.2) prep⟩)
  exact rest mate prep

/-- In a small room, reuse a winning bound proved after every reply to the
selected king move. Either earlier strategy branch delivers mate within two. -/
theorem smallRoom_selected_continuation {p q : Position} {w r k rule m} {n : Nat} (start : Start p)
    (place : Placement p.board w r k) (small : room r k ≤ 3)
    (found : selectKingManeuver? p = some (rule,m,q))
    (fallback : Position → Move)
    (continuation : ∀ reply next, q.play reply = .ok next → RoundProgress .white (strategy fallback) (fun _ => False) (n+1) next) :
    RoundProgress .white (strategy fallback) (fun _ => False) (n+2) p := by
  apply matePriorities_or_continue start fallback n
  intro mate prep
  have sq := selectSqueeze_none_of_smallRoom place start.whiteTurn start.noCastling small
  obtain ⟨played,live,_⟩ := selectKingManeuver_survival place start.whiteTurn start.noCastling found
  obtain ⟨black,_,_,_,_,_⟩ := place.after_whiteMove start.whiteTurn start.noCastling played
  have choice : strategy fallback p = m := by
    simp [strategy,kingManeuverFirst,squeezeFirst,mateInTwoFirst,mateFirst,mate,prep,sq,found]
  apply RoundProgress.step start.whiteTurn (choice ▸ played) black live
  exact continuation

/-- In a one-by-two room, a winning continuation at the other square suffices.
The higher mating priorities may finish earlier. -/
theorem smallRoom_king_continuation {p q : Position} {w r k rule m t} {n : Nat} (start : Start p)
    (place : Placement p.board w r k) (small : room r k ≤ 3)
    (found : selectKingManeuver? p = some (rule,m,q)) (other : SameRoom r k t) (moved : t ≠ k)
    (fallback : Position → Move)
    (continuation : ∀ next, Start next → Placement next.board m.to r t → RoundProgress .white (strategy fallback) (fun _ => False) (n+1) next) :
    RoundProgress .white (strategy fallback) (fun _ => False) (n+2) p := by
  apply smallRoom_selected_continuation start place small found fallback
  intro reply next accepted
  obtain ⟨played,_,all⟩ := selectKingManeuver_survival place start.whiteTurn start.noCastling found
  obtain ⟨black,_,rights,_,_,post⟩ := place.after_whiteMove start.whiteTurn start.noCastling played
  have off : ¬(r.file = k.file ∨ r.rank = k.rank) := by intro eq; simp [room,eq] at small
  have inside := selectKingManeuver_sameRoom place start.whiteTurn start.noCastling found
    (fun eq => off (.inl eq.symm)) (fun eq => off (.inr eq.symm)) reply next accepted
  have trans := Position.loneKing_step (fun _ _ occ side => post.onlyBlack occ (side.trans black))
    (fun wing => by cases wing <;> simp [black,rights,CastlingRights.has]) accepted
  have distinct : reply.to ≠ k := by intro eq; have st := trans.step; simp [eq,Piece.attacksOnEmptyBoard,fileGap,rankGap] at st
  have dst := smallRoom_destination_unique small inside other distinct moved
  obtain ⟨valid,kept⟩ := all reply next accepted
  exact continuation next valid (dst ▸ kept)

/-- A king selection checked at clocks zero and one supplies that same
continuation on any admitted position with the same three pieces. -/
theorem canonical_king_continuation {p : Position} {w r k d t : Square} {n : Nat} (start : Start p)
    (place : Placement p.board w r k) (small : room r k ≤ 3)
    (chosen : (selectKingManeuver? (startPosition w r k 0 1)).any (fun (_,m,_) => m.to == d) = true)
    (other : SameRoom r k t) (moved : t ≠ k) (fallback : Position → Move)
    (continuation : ∀ next, Start next → Placement next.board d r t → RoundProgress .white (strategy fallback) (fun _ => False) (n+1) next) :
    RoundProgress .white (strategy fallback) (fun _ => False) (n+2) p := by
  obtain ⟨ok,pos,bound⟩ := (start_iff_admissible place start.whiteTurn start.noCastling start.noEnPassant).mp start
  let base := startPosition w r k 0 1
  have canonical : Start base := (start_iff_admissible (placement_startPosition ok 0 1) rfl rfl rfl).mpr
    ⟨ok,Nat.zero_lt_one,Nat.zero_le _⟩
  have transport := canonical.kingManeuver_withClocks p.halfmove p.fullmove pos bound
  change selectKingManeuver? (startPosition w r k p.halfmove p.fullmove) = _ at transport
  rw [← start.eq_of_placement place] at transport
  cases found : selectKingManeuver? base with
  | none => change (selectKingManeuver? base).any _ = true at chosen; simp [found] at chosen
  | some entry =>
    obtain ⟨rule,m,q⟩ := entry
    change (selectKingManeuver? base).any _ = true at chosen
    have dst : m.to = d := by simpa [found] using chosen
    simp [found] at transport
    exact smallRoom_king_continuation start place small transport other moved fallback
      (fun next s h => continuation next s (dst ▸ h))

/-- A known mating preparation from the canonical board also wins with any
locally admissible clocks and the same placement. -/
theorem Start.mateInTwo_of_canonical_preparation {p : Position} {w r k : Square} {m : Move}
    (s : Start p) (place : Placement p.board w r k)
    (prepared : ∃ q, (startPosition w r k 0 1).play m = .ok q ∧ readyToMate q = true)
    (fallback : Position → Move) : RoundProgress .white (strategy fallback) (fun _ => False) 2 p := by
  obtain ⟨ok,pos,bound⟩ := (start_iff_admissible place s.whiteTurn s.noCastling s.noEnPassant).mp s
  have canonicalPlace := placement_startPosition ok 0 1
  have base : Start _ := (start_iff_admissible canonicalPlace rfl rfl rfl).mpr ⟨ok,Nat.zero_lt_one,Nat.zero_le _⟩
  obtain ⟨q,played,ready⟩ := prepared
  obtain ⟨black,ep,rights,_,_,post⟩ := canonicalPlace.after_whiteMove rfl rfl played
  have late := base.whiteMove_withClocks played p.halfmove p.fullmove pos bound
  change (startPosition w r k p.halfmove p.fullmove).play m = _ at late
  rw [← s.eq_of_placement place] at late
  have kept := post.readyToMate_withClocks black rights ep (Position.play_preserves_localConsistency played)
    (p.halfmove+1) p.fullmove pos (by omega)
  exact mateInTwoFirst_progress _ s.whiteTurn (.inr ⟨_,_,late,kept.trans ready⟩)

end Chess.KRK
