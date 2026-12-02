import ChessKingRookKing.HomePairMate
import ChessKingRookKing.HomeRecoveryGeometry

namespace Chess.KRK

/-- A round played by one of the last two rules of the full strategy.
The four earlier selectors have declined, and Black chooses any legal reply. -/
structure RecoveryRound (p : Position) (rule : RookRule) (next : Position) : Prop where
  /-- White begins at an admitted KRK position. -/
  start : Start p
  /-- The immediate mating rule declined. -/
  noMate : immediateMate? p = none
  /-- The two-move mating rule declined. -/
  noPrep : prepareMate? p = none
  /-- The squeeze selector found no move. -/
  noSqueeze : selectSqueeze? p = none
  /-- The king-maneuver selector found no move. -/
  noKing : selectKingManeuver? p = none
  /-- The selected rook maneuver and a legal Black reply lead to the endpoint. -/
  moves : ∃ m q reply, selectRookManeuver? p = some (rule,m,q) ∧ q.play reply = .ok next

/-- Both basic selectors have declined on a recovery turn. -/
theorem RecoveryRound.no_basic_witness {p rule next w r k} (round : RecoveryRound p rule next)
    (h : Placement p.board w r k) : hasBasicWitness w r k = false := by
  cases witness : hasBasicWitness w r k with
  | false => rfl
  | true =>
    simp only [hasBasicWitness,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at witness
    rcases witness with ⟨large,king⟩ | slide
    · have someKing := king_available_of_dividing_step round.start h large king
      simp [round.noKing] at someKing
    · have someSq := squeeze_available_of_slide round.start h slide
      simp [round.noSqueeze] at someSq

private theorem home_clear {p q w r k m} (s : Start p) (h : Placement p.board w r k)
    (found : selectRookManeuver? p = some (.home,m,q)) :
    ((!(Piece.mk .black .king).attacksOnEmptyBoard k m.to ||
      (Piece.mk .white .king).attacksOnEmptyBoard w m.to) = true) ∧ w ∉ r.between m.to := by
  obtain ⟨played,classified,_⟩ := selectRookManeuver_priority h s.whiteTurn found
  have guards : (m.source == r && (!(Piece.mk .black .king).attacksOnEmptyBoard k m.to ||
      (Piece.mk .white .king).attacksOnEmptyBoard w m.to) && q.status == .playable) = true := by
    apply Classical.byContradiction
    intro absent
    simp [rookRule?, rookRuleForStatus?,guard,absent] at classified
    contradiction
  obtain ⟨⟨origin,safe⟩,_⟩ := Bool.and_eq_true_iff.mp guards |>.imp_left Bool.and_eq_true_iff.mp
  refine ⟨safe,?_⟩
  intro blocks
  have occupied : (r.between m.to).any (fun x => (p.board x).isSome) = true :=
    List.any_eq_true.mpr ⟨w,blocks,by simp [h.whiteKing]⟩
  have blocked : p.board.hasUnobstructedLine r m.to = false := by simp [Board.hasUnobstructedLine,occupied]
  have core := Position.moveCore_of_play played
  have src := beq_iff_eq.mp origin
  cases target : (p.board m.to).any (fun pc => pc.color == .white || pc.kind == .king) <;>
    cases promo : m.promotion <;>
    simp [Position.moveCore,src,h.whiteRook,s.whiteTurn,target,promo,PieceKind.isSlider,blocked,
      bind,Except.bind,pure,Except.pure] at core
  contradiction

/-- A legal home round supplies backward evidence, retaining any fact about its origin. -/
theorem RecoveryRound.home_predecessor {p mid w r k m q reply} {prior : Square → Square → Bool}
    (round : RecoveryRound p .home mid) (h : Placement p.board w r k)
    (found : selectRookManeuver? p = some (.home,m,q)) (legal : q.play reply = .ok mid)
    (past : prior r k = true) : hasRecoveryHomePredecessor w m.to reply.to prior = true := by
  obtain ⟨safe,clear⟩ := home_clear round.start h found
  apply predecessor_of_home round.start h found legal
  simp [round.no_basic_witness h,safe,clear,past]

/-- Every two consecutive home rounds of the full strategy end in a
large room with a basic move available. White forces board mate from
that landing, independently of both legal Black defenses. -/
theorem RecoveryRound.two_home_mate {p mid last}
    (first : RecoveryRound p .home mid) (second : RecoveryRound mid .home last) :
    3 < progressRank last / 15 ∧
      ((selectSqueeze? last).isSome = true ∨ (selectKingManeuver? last).isSome = true) ∧
      ∀ fallback, ForcesMate .white (strategy fallback) last := by
  obtain ⟨w,r,k,h⟩ := first.start.pieces
  obtain ⟨m,q,reply,home,one⟩ := first.moves
  obtain ⟨n,after,defense,home',two⟩ := second.moves
  have s := first.start
  have midPlace := ((selectRookManeuver_survival h s.whiteTurn s.noCastling home).2.2 reply mid one).2
  have s' := second.start
  obtain ⟨finish,lastPlace⟩ :=
    (selectRookManeuver_survival midPlace s'.whiteTurn s'.noCastling home').2.2 defense last two
  have past := RecoveryRound.home_predecessor (prior := fun _ _ => true) first h home one rfl
  have pair := RecoveryRound.home_predecessor (prior := fun src prev => hasRecoveryHomePredecessor w src prev fun _ _ => true)
    second midPlace home' two past
  have ok := ((start_iff_admissible lastPlace finish.whiteTurn finish.noCastling finish.noEnPassant).mp finish).1
  have large : 3 < progressRank last / 15 := by
    rw [lastPlace.progressRank_div]
    exact large_after_recovery_home_pair ok pair
  exact ⟨large,two_home_rounds_large_mate s home one home' two large⟩

end Chess.KRK
