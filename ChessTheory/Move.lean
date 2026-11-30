import ChessTheory.Validation

/-! Orthodox legal transitions and their enumeration. -/
namespace ChessTheory

/-- A coordinate move, with a promotion choice when required. -/
structure Move where
  /-- Origin square. -/
  source : Square
  /-- Destination square. -/
  to : Square
  /-- Piece chosen on promotion. -/
  promotion : Option PieceKind := none
  deriving Repr, DecidableEq

private def rookSquare (c : Color) (wing : Bool) : Square :=
  ⟨if wing then 7 else 0, c.homeRank⟩

private def castle (pos : Position) (m : Move) : Except String Board := do
  let c := pos.turn
  let wing := m.to.file == 6
  let home : Square := ⟨4, c.homeRank⟩
  let cross : Square := ⟨if wing then 5 else 3, c.homeRank⟩
  let rook := rookSquare c wing
  let king : Piece := ⟨c, .king⟩
  if m.source != home || m.to.rank != c.homeRank || (!wing && m.to.file != 2) ||
      !pos.castling.has c wing || pos.board rook != some ⟨c, .rook⟩ ||
      !pos.board.lineClear home rook then
    throw "castling unavailable or obstructed"
  let vacated := pos.board.place home none
  if pos.inCheck c || (vacated.place cross (some king)).attacked c.opponent cross then
    throw "cannot castle out of or through check"
  return ((vacated.place rook none).place cross (some ⟨c, .rook⟩)).place m.to (some king)

private def updateRights (pos : Position) (m : Move) (p : Piece) : CastlingRights :=
  let rights := if p.kind == .king then
    (pos.castling.clear p.color true).clear p.color false else pos.castling
  ([Color.white, .black]).foldl (fun rights color =>
    [true, false].foldl (fun rights wing =>
      let s := rookSquare color wing
      if (m.source == s && p == ⟨color, .rook⟩) ||
          (m.to == s && pos.board s == some ⟨color, .rook⟩) then
        rights.clear color wing else rights) rights) rights

private def playCore (pos : Position) (m : Move) : Except String Position := do
  let some p := pos.board m.source | throw "no piece on the origin square"
  if p.color != pos.turn then throw "wrong side to move"
  let target := pos.board m.to
  if target.any (fun q => q.color == p.color || q.kind == .king) then
    throw "cannot capture a friendly piece or a king"
  let promoting := p.kind == .pawn && m.to.rank == p.color.opponent.homeRank
  let kind ← match promoting, m.promotion with
    | false, none => pure p.kind
    | true, some k =>
      if k == .king || k == .pawn then throw "invalid promotion piece" else pure k
    | _, _ => throw "invalid or missing promotion"
  let mut enPassant := none
  let mut captured := target.isSome
  let mut board := pos.board.place m.source none
  let castling := p.kind == .king && fileGap m.source m.to == 2
  if castling then
    board ← castle pos m
  else
    if p.kind == .pawn then
      if p.attacks m.source m.to then
        if target.isNone then
          let victim : Square := ⟨m.to.file, m.source.rank⟩
          if pos.enPassant != some m.to ||
              m.to.rank != (if p.color == .white then 5 else 2) ||
              pos.board victim != some ⟨p.color.opponent, .pawn⟩ then
            throw "no en passant capture on that square"
          board := board.place victim none
          captured := true
      else
        let some steps := pawnAdvance p.color m.source m.to | throw "invalid pawn move"
        if target.isSome then throw "pawn advance is blocked"
        if steps == 2 then
          let passed : Square := ⟨m.source.file, if p.color == .white then 2 else 5⟩
          if (pos.board passed).isSome then throw "double pawn advance is blocked"
          enPassant := some passed
    else if !p.attacks m.source m.to || (p.kind.isSlider && !pos.board.lineClear m.source m.to) then
      throw "invalid movement or blocked path"
    board := board.place m.to (some ⟨p.color, kind⟩)
  let next := { pos with
    board := board
    turn := p.color.opponent
    castling := updateRights pos m p
    enPassant := enPassant
    halfmove := if p.kind == .pawn || captured then 0 else pos.halfmove + 1
    fullmove := pos.fullmove + (if p.color == .black then 1 else 0) }
  if next.inCheck p.color then throw "move leaves the king in check"
  return next

private def checkedSuccessor (pos : Position) (m : Move) : Except String Position :=
  match playCore pos m with
  | .error msg => .error msg
  | .ok next =>
    match next.validate with
    | .error msg => .error msg
    | .ok () => .ok next

/-- Validate the position, then validate and apply a coordinate move. -/
def Position.play (pos : Position) (m : Move) : Except String Position :=
  match pos.validate with
  | .error msg => .error msg
  | .ok () => checkedSuccessor pos m

/-- Every successful move returns a locally valid position. -/
theorem Position.play_preserves_valid {pos next : Position} {m : Move}
    (h : pos.play m = .ok next) : next.Valid := by
  unfold Position.play checkedSuccessor at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  simp_all [Position.Valid]

private def candidates : List Move :=
  Square.all.flatMap fun source =>
    Square.all.flatMap fun to =>
      [none, some .queen, some .rook, some .bishop, some .knight, some .king, some .pawn].map
        fun promotion => ⟨source, to, promotion⟩

private theorem square_mem (s : Square) : s ∈ Square.all := by
  rcases s with ⟨f, r⟩
  exact List.mem_flatMap.mpr ⟨r, List.mem_finRange r,
    List.mem_map.mpr ⟨f, List.mem_finRange f, rfl⟩⟩

private theorem candidate_mem (m : Move) : m ∈ candidates := by
  rcases m with ⟨source, to, promotion⟩
  apply List.mem_flatMap.mpr
  refine ⟨source, square_mem source, List.mem_flatMap.mpr ⟨to, square_mem to, ?_⟩⟩
  apply List.mem_map.mpr
  refine ⟨promotion, ?_, rfl⟩
  cases promotion with
  | none => simp
  | some kind => cases kind <;> simp

private def accepted (pos : Position) (m : Move) : Option (Move × Position) :=
  match checkedSuccessor pos m with
  | .ok next => some (m, next)
  | .error _ => none

/-- All legal moves paired with their resulting positions. -/
def Position.legalMoves (pos : Position) : List (Move × Position) :=
  match pos.validate with
  | .error _ => []
  | .ok () => candidates.filterMap (accepted pos)

/-- Whether any legal move exists, stopping at the first accepted candidate. -/
def Position.hasLegalMove (pos : Position) : Bool :=
  match pos.validate with
  | .error _ => false
  | .ok () => candidates.any fun move => (accepted pos move).isSome

/-- Enumeration yields exactly the moves and successors accepted by the validator. -/
theorem Position.mem_legalMoves_iff {pos next : Position} {m : Move} :
    (m, next) ∈ pos.legalMoves ↔ pos.play m = .ok next := by
  unfold Position.legalMoves Position.play
  split
  · simp
  · rw [List.mem_filterMap]
    constructor
    · rintro ⟨candidate, _, h⟩
      unfold accepted at h
      split at h
      · rename_i successor hs
        cases h
        exact hs
      · contradiction
    · intro h
      exact ⟨m, candidate_mem m, by simp [accepted, h]⟩

end ChessTheory
