import ChessKingRookKing.ImmediateMate
import Chess.LoneKingMove
import Chess.RookLine
import ChessKingRookKing.Placement

/-! The eighth-rank KRK mating net, with the attacking king in direct opposition. -/
namespace Chess.KRK

/-- Black king on the eighth rank, White king two ranks below on the same file,
and White rook on a square distinct from both kings. -/
def edgeBoard (kingFile : Fin 8)
    (rook : { s : Square // s ≠ ⟨kingFile, 7⟩ ∧ s ≠ ⟨kingFile, 5⟩ }) : Board := fun s =>
  if s = ⟨kingFile, 7⟩ then some ⟨.black, .king⟩
  else if s = ⟨kingFile, 5⟩ then some ⟨.white, .king⟩
  else if s = rook then some ⟨.white, .rook⟩ else none

private theorem rookRay (a b : Fin 8) (diff : a ≠ b) (board : Board)
    (rook : board ⟨a, 7⟩ = some ⟨.white, .rook⟩)
    (empty : ∀ f, f ≠ a → f ≠ b → board ⟨f, 7⟩ = none) :
    board.attacksFrom ⟨a, 7⟩ ⟨b, 7⟩ = true := by
  apply board.rook_attacks_on_line .white .rank ⟨a, 7⟩ ⟨b, 7⟩ (by simp [diff]) rfl rook
  rintro ⟨f, r⟩ h ha hb
  change r = 7 at h
  subst r
  exact empty f (by simpa using ha) (by simpa using hb)

private theorem separateFiles {k r : Fin 8} (far : 2 ≤ fileGap ⟨k, 7⟩ ⟨r, 7⟩) :
    k ≠ r := by intro h; subst r; simp [fileGap] at far

/-- The finishing placement with a safely separated rook on the eighth rank. -/
def edgeNet (k r : Fin 8) (far : 2 ≤ fileGap ⟨k, 7⟩ ⟨r, 7⟩) : Board :=
  edgeBoard k ⟨⟨r, 7⟩, by simp [(separateFiles far).symm]⟩

private theorem edgeNetPlacement (k r : Fin 8) (far : 2 ≤ fileGap ⟨k, 7⟩ ⟨r, 7⟩) :
    Placement (edgeNet k r far) ⟨k, 5⟩ ⟨r, 7⟩ ⟨k, 7⟩ := by
  have distinct := separateFiles far
  constructor
  · simp [edgeNet, edgeBoard]
  · simp [edgeNet, edgeBoard, distinct.symm]
  · simp [edgeNet, edgeBoard]
  · intro square white rook black
    simp [edgeNet, edgeBoard, black, white, rook]

/-- After the checking move, the rook covers the eighth rank and the white king covers
every reachable seventh-rank square. Two files of separation prevent a king capture. -/
theorem edge_checkmate (p : Position) (k r : Fin 8)
    (far : 2 ≤ fileGap ⟨k, 7⟩ ⟨r, 7⟩)
    (board : p.board = edgeNet k r far) (turn : p.turn = .black) (valid : p.LocallyConsistent)
    (rights : ∀ wing, p.castling.has .black wing = false) : p.status = .checkmate .white := by
  have kr := separateFiles far
  have bk : p.board ⟨k, 7⟩ = some ⟨.black, .king⟩ := by simp [board, edgeNet, edgeBoard]
  have rook : p.board ⟨r, 7⟩ = some ⟨.white, .rook⟩ := by simp [board, edgeNet, edgeBoard, Ne.symm kr]
  have check : p.inCheck .black = true := by
    apply Position.inCheck_of_attacksFrom bk rook
    apply rookRay r k kr.symm _ rook
    intro f fr fk
    simp [board, edgeNet, edgeBoard, fr, fk]
  have stuck := p.loneKing_hasLegalMove_false ⟨k, 7⟩ (by
    intro s pc atS color
    exact (edgeNetPlacement k r far).onlyBlack (board ▸ atS) (color.trans turn)) (turn ▸ rights) (by
    rintro ⟨f, y⟩ step
    rw [turn] at step ⊢
    have near := step
    simp only [Piece.attacksOnEmptyBoard, Bool.and_eq_true, decide_eq_true_eq] at near
    have dx := near.1.1
    have dy := near.1.2
    change 7 - y.val + (y.val - 7) ≤ 1 at dy
    have skipRook : f ≠ r := by
      intro h
      subst f
      exact (Nat.not_le_of_gt (Nat.lt_of_lt_of_le (by decide : 1 < 2) far)) dx
    let after := (p.board.place ⟨k, 7⟩ none).place ⟨f, y⟩ (some ⟨.black, .king⟩)
    change ({p with board := after} : Position).inCheck .black = true
    have kingAt : after ⟨f, y⟩ = some ⟨.black, .king⟩ := Board.place_same ..
    have edgeOrIn : y = 7 ∨ y = 6 := by omega
    rcases edgeOrIn with h | h <;> subst y
    · have rookAt : after ⟨r, 7⟩ = some ⟨.white, .rook⟩ := by
        simp [after, Board.place, skipRook.symm, kr.symm, rook]
      apply Position.inCheck_of_attacksFrom kingAt rookAt
      apply rookRay r f skipRook.symm _ rookAt
      intro t tr tf
      simp [after, Board.place, board, edgeNet, edgeBoard, tf, tr]
    · have wk : after ⟨k, 5⟩ = some ⟨.white, .king⟩ := by
        simp [after, Board.place, board, edgeNet, edgeBoard]
      apply Position.inCheck_of_attacksFrom kingAt wk
      change after.attacksFrom ⟨k, 5⟩ ⟨f, 6⟩ = true
      simp [Board.attacksFrom, wk, Piece.attacksOnEmptyBoard, PieceKind.isSlider, fileGap, rankGap]
      exact ⟨⟨decide_eq_true dx, rfl⟩, fun _ _ _ => Nat.noConfusion⟩)
  simp [Position.status, show p.validate = .ok () from valid, stuck, turn, check, Color.opponent]
  rfl

/-- White to play the first-rank rook lift with the given board clocks. -/
def edgeStart (k r : Fin 8) (halfmove : Nat := 0) (fullmove : Nat := 1) : Position :=
  { board := edgeBoard k ⟨⟨r, 0⟩, by simp⟩, halfmove, fullmove }

/-- Lift the rook straight up its file onto the eighth rank. -/
def firstRankToEighthRankLift (rookFile : Fin 8) : Move := ⟨⟨rookFile, 0⟩, ⟨rookFile, 7⟩, none⟩

private def liftedPosition (k r : Fin 8) : Position :=
  let p := edgeStart k r
  { p with board := (p.board.place ⟨r, 0⟩ none).place ⟨r, 7⟩ (some ⟨.white, .rook⟩)
           turn := .black, halfmove := 1 }

-- Check the clock-independent facts for the finite set of admissible file pairs.
private theorem lift_geometry (k r : Fin 8) (far : 2 ≤ fileGap ⟨k, 7⟩ ⟨r, 7⟩) :
    let p := edgeStart k r
    let q := liftedPosition k r
    p.LocallyConsistent ∧ q.LocallyConsistent ∧ q.inCheck .white = false ∧
      p.board ⟨r, 0⟩ = some ⟨.white, .rook⟩ ∧ p.board ⟨r, 7⟩ = none ∧
      p.board.hasUnobstructedLine ⟨r, 0⟩ ⟨r, 7⟩ = true ∧
      ∀ f y : Fin 8, q.board ⟨f, y⟩ = edgeNet k r far ⟨f, y⟩ := by
  decide +revert

/-- The first-rank rook lift delivers board-level mate for every locally admissible
pair of starting clocks. -/
theorem eighthRankLift_mate_in_one (k r : Fin 8) (far : 2 ≤ fileGap ⟨k, 7⟩ ⟨r, 7⟩)
    {half full : Nat} (positive : 0 < full) (elapsed : half ≤ 2 * (full - 1)) :
    ∃ q, (edgeStart k r half full).play (firstRankToEighthRankLift r) = .ok q ∧
      q.status = .checkmate .white := by
  obtain ⟨startValid, finishValid, safe, source, empty, clear, net⟩ := lift_geometry k r far
  have start : (edgeStart k r half full).LocallyConsistent :=
    Position.LocallyConsistent.withClocks (p := edgeStart k r) startValid rfl half full positive elapsed
  let q := { liftedPosition k r with halfmove := half + 1, fullmove := full }
  have finish : q.LocallyConsistent :=
    Position.LocallyConsistent.withClocks (p := liftedPosition k r) finishValid rfl _ _ positive
      (Nat.add_le_add_right elapsed 1)
  refine ⟨q, ?_, edge_checkmate q k r far (funext fun ⟨f, y⟩ => net f y) rfl finish
    (by intro wing; cases wing <;> rfl)⟩
  exact Position.play_quiet_white_rook _ _ _ rfl rfl source empty
    (by simp [Piece.attacksOnEmptyBoard, fileGap, rankGap]) clear start finish

/-- The edge finish supplies a terminal branch for a strategy selecting this lift. -/
theorem eighthRankLift_forcesMate (k r : Fin 8) (far : 2 ≤ fileGap ⟨k, 7⟩ ⟨r, 7⟩)
    {half full : Nat} (positive : 0 < full) (elapsed : half ≤ 2 * (full - 1))
    (choose : Position → Move) (chosen : choose (edgeStart k r half full) = firstRankToEighthRankLift r) :
    ForcesMate .white choose (edgeStart k r half full) := by
  obtain ⟨q, played, mate⟩ := eighthRankLift_mate_in_one k r far positive elapsed
  exact .attack rfl (chosen.symm ▸ played) (.mate mate)

/-- The executable mate-first rule handles the whole eighth-rank finishing family
without a hypothesis about which move the strategy selects. -/
theorem mateFirst_wins_eighthRank (fallback : Position → Move) (k r : Fin 8)
    (far : 2 ≤ fileGap ⟨k, 7⟩ ⟨r, 7⟩) {half full : Nat}
    (positive : 0 < full) (elapsed : half ≤ 2 * (full - 1)) :
    ForcesMate .white (mateFirst fallback) (edgeStart k r half full) :=
  mateFirst_forcesMate fallback rfl ⟨_, eighthRankLift_mate_in_one k r far positive elapsed⟩

end Chess.KRK
