import ChessKingRookKing.KingManeuver

/-! The last two rules of the [expanded KRK strategy, §§2 and 3](https://lmcs.episciences.org/5328/pdf).
The directional home squares and the new-edge test follow the authors'
[KRK reference program](https://argo.matf.bg.ac.rs/downloads/software/krk.zip). Earlier rules select any immediate mate. -/
namespace Chess.KRK

/-- Bring the rook home before considering an escape to another edge. -/
inductive RookRule where
  /-- Move onto a neighboring line toward Black. -/
  | home
  /-- Escape to a new board edge. -/
  | safe
  deriving DecidableEq, Repr

private def homeLine (w src dst k : Fin 8) : Bool :=
  (src != dst && ((w < k && dst.val == w.val + 1) || (k < w && w.val == dst.val + 1))) ||
  (src == w && w == k && (dst.val == w.val + 1 || w.val == dst.val + 1))

/-- Destination on a neighboring file or rank in the direction of Black's king. -/
def rookHomeSquare (w r k d : Square) : Bool :=
  homeLine w.file r.file d.file k.file || homeLine w.rank r.rank d.rank k.rank

/-- The rook reaches an edge that it did not occupy before its move. -/
def newEdge (src dst : Square) : Bool :=
  (src.file != dst.file && (dst.file == 0 || dst.file == 7)) ||
  (src.rank != dst.rank && (dst.rank == 0 || dst.rank == 7))

/-- Both maneuvers require a live successor and rule out an immediate rook
capture. RookSafe also needs an extra square of clearance for a distant rook. -/
def rookRuleForStatus? (w r k : Square) (m : Move) (status : BoardStatus) : Option RookRule := do
  let guarded := (Piece.mk .white .king).attacksOnEmptyBoard w m.to
  let attacked := (Piece.mk .black .king).attacksOnEmptyBoard k m.to
  guard (m.source == r && (!attacked || guarded) && status == .playable)
  if rookHomeSquare w r k m.to then return .home
  guard (newEdge r m.to && ((attacked && guarded) || 2 < k.kingDistance m.to))
  return .safe

/-- Classify the move using the status of its actual successor. -/
def rookRule? (w r k : Square) (m : Move) (q : Position) : Option RookRule :=
  rookRuleForStatus? w r k m q.status

/-- Moving to a new edge at distance greater than two qualifies for at least
one rook rule. A home move to that edge retains its higher priority. -/
theorem rookRule_isSome_of_farEdge {w r k d : Square} {q : Position}
    (edge : newEdge r d = true) (far : 2 < k.kingDistance d) (live : q.status = .playable) :
    (rookRule? w r k ⟨r,d,none⟩ q).isSome = true := by
  have quiet : (Piece.mk .black .king).attacksOnEmptyBoard k d = false := by
    simp [Piece.attacksOnEmptyBoard]
    change 2 < max (fileGap k d) (rankGap k d) at far
    omega
  simp [rookRule?, rookRuleForStatus?, quiet, live, edge, far, guard]
  split <;> rfl

/-- Home destinations minimize Manhattan distance to Black. All safe-edge
destinations tie beyond the maximum board distance of fourteen. -/
def RookRule.priority (rule : RookRule) (dst k : Square) : Nat :=
  match rule with
  | .home => manhattanDistance dst k
  | .safe => 15

private def rookCandidates (p : Position) (w r k : Square) : List (RookRule × Move × Position) :=
  p.legalMoves.filterMap fun (m,q) => (rookRule? w r k m q).map fun rule => (rule,m,q)

/-- Select the first legal move in the highest available rook-rule class. -/
def selectRookManeuver? (p : Position) : Option (RookRule × Move × Position) := do
  guard (p.turn == .white)
  let (w,r,k) ← pieceSquares? p.board
  (rookCandidates p w r k).minOn? (fun entry => entry.1.priority entry.2.1.to k)

private theorem select_eq {p : Position} {w r k} (h : Placement p.board w r k)
    (turn : p.turn = .white) : selectRookManeuver? p =
    (rookCandidates p w r k).minOn? (fun entry => entry.1.priority entry.2.1.to k) := by
  simp [selectRookManeuver?, turn, h.pieceSquares]
  rfl

private theorem mem_rookCandidates {p w r k rule m q} :
    (rule,m,q) ∈ rookCandidates p w r k ↔ p.play m = .ok q ∧ rookRule? w r k m q = some rule := by
  simp only [rookCandidates, List.mem_filterMap, Option.map_eq_some_iff]
  constructor
  · rintro ⟨⟨n,s⟩, mem, chosen, matchRule, eq⟩
    cases eq
    exact ⟨Position.mem_legalMoves_iff.mp mem, matchRule⟩
  · rintro ⟨played, classified⟩
    exact ⟨(m,q), Position.mem_legalMoves_iff.mpr played, rule, classified, rfl⟩

/-- The selection is legal, satisfies its rule, and no legal move qualifies
for a better rook priority. -/
theorem selectRookManeuver_priority {p : Position} {w r k rule m q}
    (h : Placement p.board w r k) (turn : p.turn = .white)
    (found : selectRookManeuver? p = some (rule,m,q)) :
    p.play m = .ok q ∧ rookRule? w r k m q = some rule ∧
      ∀ n s other, p.play n = .ok s → rookRule? w r k n s = some other →
        rule.priority m.to k ≤ other.priority n.to k := by
  rw [select_eq h turn] at found
  obtain ⟨play, classified⟩ := mem_rookCandidates.mp (List.minOn?_mem found)
  refine ⟨play, classified, ?_⟩
  intro n s other played eligible
  have mem := mem_rookCandidates.mpr ⟨played, eligible⟩
  have bound := List.apply_get_minOn?_le_of_mem
    (f := fun e : RookRule × Move × Position => e.1.priority e.2.1.to k) mem
  simpa [found] using bound

/-- Selection fails exactly when every legal move fails the rook conditions. -/
theorem selectRookManeuver_none_iff {p : Position} {w r k} (h : Placement p.board w r k)
    (turn : p.turn = .white) : selectRookManeuver? p = none ↔
      ∀ m q, p.play m = .ok q → rookRule? w r k m q = none := by
  rw [select_eq h turn]
  constructor
  · intro missing m q played
    cases result : rookRule? w r k m q with
    | none => rfl
    | some rule =>
      have available := List.isSome_minOn?_of_mem (f := fun e : RookRule × Move × Position => e.1.priority e.2.1.to k)
        (mem_rookCandidates.mpr ⟨played, result⟩)
      simp [missing] at available
  · intro absent
    cases found : (rookCandidates p w r k).minOn? (fun e => e.1.priority e.2.1.to k) with
    | none => rfl
    | some entry =>
      obtain ⟨rule,m,q⟩ := entry
      obtain ⟨played, classified⟩ := mem_rookCandidates.mp (List.minOn?_mem found)
      simp [absent m q played] at classified

/-- Every legal Black reply to either selected rook maneuver preserves the
rook and restores the domain of White's strategy. -/
theorem selectRookManeuver_survival {p q : Position} {w r k rule m}
    (place : Placement p.board w r k) (turn : p.turn = .white) (rights : p.castling = {})
    (found : selectRookManeuver? p = some (rule,m,q)) :
    p.play m = .ok q ∧ q.status = .playable ∧ ∀ reply next, q.play reply = .ok next →
      Start next ∧ Placement next.board w m.to reply.to := by
  obtain ⟨played, classified, _⟩ := selectRookManeuver_priority place turn found
  have guards : (m.source == r && (!(Piece.mk .black .king).attacksOnEmptyBoard k m.to ||
      (Piece.mk .white .king).attacksOnEmptyBoard w m.to) && q.status == .playable) = true := by
    apply Classical.byContradiction
    intro absent
    simp [rookRule?, rookRuleForStatus?, guard, absent] at classified
    contradiction
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, Bool.not_eq_true'] at guards
  obtain ⟨⟨origin, safe⟩, live⟩ := guards
  obtain ⟨post, black, noRights⟩ := place.after_whiteRook turn rights origin played
  have noCapture := post.no_rook_capture black
    (fun wing => by cases wing <;> simp [noRights, CastlingRights.has]) safe
  exact ⟨played, live, fun _ _ => post.start_after_safe_reply black noRights noCapture⟩

/-- Apply all nine strategy priorities. The caller supplies a move for positions
where every selector fails, pending a coverage proof on the starting domain. -/
def strategy (fallback : Position → Move) : Position → Move :=
  kingManeuverFirst fun p => match selectRookManeuver? p with
    | some (_, m, _) => m
    | none => fallback p

theorem strategy_plays_rook {p : Position} {rule m q} (fallback : Position → Move)
    (mate : immediateMate? p = none) (prepare : prepareMate? p = none)
    (squeeze : selectSqueeze? p = none) (king : selectKingManeuver? p = none)
    (rook : selectRookManeuver? p = some (rule,m,q)) : strategy fallback p = m := by
  simp [strategy, kingManeuverFirst, squeezeFirst, mateInTwoFirst, mateFirst,
    mate, prepare, squeeze, king, rook]

end Chess.KRK
