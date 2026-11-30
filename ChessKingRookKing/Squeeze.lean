import ChessKingRookKing.Barrier
import ChessKingRookKing.Room
import Chess.Outcome

/-! A sufficient one-round progress rule for a quiet, non-stalemating KRK squeeze. -/
namespace Chess.KRK

/-- Exactly the given white king, white rook and black king occupy the board.
The three occupancy requirements also exclude coincident squares. -/
structure Placement (board : Board) (wk rook bk : Square) : Prop where
  /-- White king square. -/
  whiteKing : board wk = some ⟨.white, .king⟩
  /-- White rook square. -/
  whiteRook : board rook = some ⟨.white, .rook⟩
  /-- Black king square. -/
  blackKing : board bk = some ⟨.black, .king⟩
  /-- Every other square is empty. -/
  empty : ∀ s, s ≠ wk → s ≠ rook → s ≠ bk → board s = none

/-- White's king defends its rook on any board realizing this placement when the
two squares are a king step apart. -/
theorem Placement.rook_defended {b wk rook bk} (place : Placement b wk rook bk)
    (guarded : (Piece.mk .white .king).attacks wk rook = true) :
    b.attacksFrom wk rook = true := by
  simp [Board.attacksFrom, place.whiteKing, guarded, PieceKind.isSlider]

private theorem Placement.onlyBlack {b wk rook bk} (place : Placement b wk rook bk)
    {s pc} (atSquare : b s = some pc) (side : pc.color = .black) : s = bk ∧ pc.kind = .king := by
  by_cases black : s = bk
  · subst s
    rw [place.blackKing] at atSquare
    cases atSquare
    exact ⟨rfl, rfl⟩
  by_cases white : s = wk
  · subst s
    rw [place.whiteKing] at atSquare
    cases atSquare
    contradiction
  by_cases rookSquare : s = rook
  · subst s
    rw [place.whiteRook] at atSquare
    cases atSquare
    contradiction
  rw [place.empty _ white rookSquare black] at atSquare
  contradiction

/-- Candidate position after a quiet White rook slide with no castling rights.
A caller can test a Black escape here before using `inwardSlide_reducesRoom_afterEveryReply` to certify the slide. -/
def candidateAfterQuietWhiteRookSlide (p : Position) (src dst : Square) : Position :=
  { p with board := (p.board.place src none).place dst (some ⟨.white, .rook⟩)
           turn := .black, enPassant := none, halfmove := p.halfmove + 1 }

private theorem no_rook_capture {q : Position} {wk rook bk : Square}
    (place : Placement q.board wk rook bk) (turn : q.turn = .black)
    (rights : ∀ wing, q.castling.has .black wing = false)
    (rookSafe : (Piece.mk .black .king).attacks bk rook = false ∨
      (Piece.mk .white .king).attacks wk rook = true) :
    (q.play ⟨bk, rook, none⟩).isOk = false := by
  cases capture : q.play ⟨bk, rook, none⟩ with
  | error msg => rfl
  | ok next =>
    obtain ⟨_, _, step, board, safe⟩ := Position.loneKing_step
      (king := bk) (fun _ _ h side => place.onlyBlack h (side.trans turn))
      (turn ▸ rights) capture
    rw [turn] at step board safe
    rcases rookSafe with far | defended
    · simp [far] at step
    have kings : wk ≠ bk := by intro h; simpa [h, place.blackKing] using place.whiteKing
    have separate : wk ≠ rook := by intro h; simpa [h, place.whiteRook] using place.whiteKing
    have atWhite : next.board wk = some ⟨.white, .king⟩ := by
      simp [board, Board.place, kings, separate, place.whiteKing]
    have atBlack : next.board rook = some ⟨.black, .king⟩ := by simp [board]
    have check := Position.inCheck_of_attacksFrom atBlack atWhite (by
      simp [Board.attacksFrom, atWhite, PieceKind.isSlider, defended])
    simp [safe] at check

/-- Board and room facts available to the strategy after Black's reply. -/
structure SqueezeReply (next : Position) (wk src dst bk target : Square) : Prop where
  /-- The white pieces stay put and the black king is on the reply's destination. -/
  placement : Placement next.board wk dst target
  /-- Black stays on the same side of both new rook lines. -/
  sameRoom : SameRoom dst bk target
  /-- The room is smaller than before White moved. -/
  smaller : room dst target < room src bk
  /-- White moves next. -/
  whiteTurn : next.turn = .white
  /-- Neither side has castling rights at the new checkpoint. -/
  noCastling : next.castling = {}
  /-- The checkpoint passes the local position validator. -/
  consistent : next.LocallyConsistent

/-- Slide either boundary strictly inward. White's king must leave both new rook lines
clear, and the rook must be outside Black's reach or protected by White's king.
A single legal flight on the candidate board witnesses playability. After every legal
reply both kings and the rook remain, and Black's room has strictly decreased.
Black can end its reply attacking a previously distant rook. A subsequent squeeze
therefore requires a fresh safety check. Applying the published Squeeze strategy
also requires its separate conditions on rook exposure and separation of the kings. -/
theorem inwardSlide_reducesRoom_afterEveryReply {p : Position} {wk src bk dst : Square}
    (place : Placement p.board wk src bk) (turn : p.turn = .white)
    (rights : p.castling = {}) (valid : p.LocallyConsistent)
    (slide : InwardSlide src dst bk)
    (unblocked : wk.file ≠ dst.file ∧ wk.rank ≠ dst.rank)
    (rookSafe : (Piece.mk .black .king).attacks bk dst = false ∨
      (Piece.mk .white .king).attacks wk dst = true)
    (escape : Move) (flight : ((candidateAfterQuietWhiteRookSlide p src dst).play escape).isOk = true) :
    let q := candidateAfterQuietWhiteRookSlide p src dst
    p.play ⟨src, dst, none⟩ = .ok q ∧ q.status = .playable ∧
      ∀ m next, q.play m = .ok next → SqueezeReply next wk src dst bk m.to := by
  intro q
  have off : dst.file ≠ bk.file ∧ dst.rank ≠ bk.rank := by
    rcases slide with ⟨_, h, lo | hi⟩ | ⟨_, h, lo | hi⟩ <;> constructor <;> omega
  have moved : src ≠ dst := by
    intro h
    subst dst
    rcases slide with ⟨_, _, lo | hi⟩ | ⟨_, _, lo | hi⟩ <;> omega
  have clearAt (s : Square) (onLine : s.file = dst.file ∨ s.rank = dst.rank) (old : s ≠ src) :
      p.board s = none := by
    apply place.empty s _ old
    · rintro rfl
      rcases onLine with h | h <;> simp_all
    · rintro rfl
      rcases onLine with h | h <;> simp_all
  have ray : p.board.attacksFrom src dst = true := by
    rcases slide with ⟨file, _, _⟩ | ⟨rank, _, _⟩
    · exact p.board.rook_attacks_on_line .white .file _ _ moved file place.whiteRook
        (fun s aligned old _ => clearAt s (.inl (aligned.trans file)) old)
    · exact p.board.rook_attacks_on_line .white .rank _ _ moved rank place.whiteRook
        (fun s aligned old _ => clearAt s (.inr (aligned.trans rank)) old)
  simp [Board.attacksFrom, place.whiteRook, PieceKind.isSlider] at ray
  have live : q.LocallyConsistent ∧ q.hasLegalMove = true := by
    cases h : q.play escape with
    | error msg => change (q.play escape).isOk = true at flight; rw [h] at flight; contradiction
    | ok next => exact Position.locallyConsistent_and_hasLegalMove_of_play h
  refine ⟨Position.play_quiet_white_rook _ _ _ turn rights place.whiteRook
    (clearAt dst (.inl rfl) moved.symm) ray.1 ray.2 valid live.1.previousMover_not_inCheck live.1, ?_, ?_⟩
  · simp [Position.status, show q.validate = .ok () from live.1, live.2]
    rfl
  have post : Placement q.board wk dst bk := by
    have ws : wk ≠ src := by intro h; simpa [h, place.whiteRook] using place.whiteKing
    have bs : bk ≠ src := by intro h; simpa [h, place.whiteRook] using place.blackKing
    have wd : wk ≠ dst := fun h => unblocked.1 (congrArg Square.file h)
    have bd : bk ≠ dst := fun h => off.1 (congrArg Square.file h.symm)
    refine ⟨?_, Board.place_same .., ?_, ?_⟩
    · simp [q, candidateAfterQuietWhiteRookSlide, Board.place, ws, wd, place.whiteKing]
    · simp [q, candidateAfterQuietWhiteRookSlide, Board.place, bs, bd, place.blackKing]
    · intro s sw sd sb
      by_cases old : s = src
      · simp [q, candidateAfterQuietWhiteRookSlide, Board.place, old, moved]
      · simp [q, candidateAfterQuietWhiteRookSlide, Board.place, sd, old, place.empty s sw old sb]
  have noRights (wing : CastlingSide) : q.castling.has .black wing = false := by
    cases wing <;> simp [q, candidateAfterQuietWhiteRookSlide, rights, CastlingRights.has]
  have noCapture := no_rook_capture post rfl noRights rookSafe
  intro m next reply
  have barrier (line : RookLine) (kingOff : line.coord bk ≠ line.coord dst)
      (whiteOff : line.coord wk ≠ line.coord dst) := KRK.rook_barrier line bk dst
    (p := q) rfl (fun _ _ => post.onlyBlack) noRights post.whiteRook kingOff
    (fun s h sd => post.empty s (fun e => whiteOff (e ▸ h)) sd (fun e => kingOff (e ▸ h)))
    noCapture reply
  obtain ⟨black, rook, fileSide⟩ := barrier .file off.1.symm unblocked.1
  obtain ⟨_, _, rankSide⟩ := barrier .rank off.2.symm unblocked.2
  have inside : SameRoom dst bk m.to := ⟨fileSide, rankSide⟩
  obtain ⟨_, _, _, board, _, whiteTurn, keptRights⟩ := Position.loneKing_step_with_state
    (pos := q) (king := bk) (fun _ _ => post.onlyBlack) noRights reply
  refine ⟨?_, inside, room_lt_of_inwardSlide slide inside, whiteTurn, keptRights rights,
    Position.play_preserves_localConsistency reply⟩
  have kings : wk ≠ bk := by intro h; simpa [h, post.blackKing] using post.whiteKing
  have wkSafe : wk ≠ m.to := by
    intro target
    exact Position.play_target_ne_king reply (target ▸ post.whiteKing)
  refine ⟨?_, rook, black, ?_⟩
  · simp [board, Board.place, kings, wkSafe, post.whiteKing]
  · intro s sw sd st
    by_cases old : s = bk
    · subst s; simp [board, Board.place, st]
    · simp [board, Board.place, st, old, post.empty s sw sd old]

end Chess.KRK
