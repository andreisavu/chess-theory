import ChessTheory.Position

/-! Orthodox board attacks and legal transitions. -/
namespace ChessTheory

private def slider (k : PieceKind) : Bool :=
  k == .rook || k == .bishop || k == .queen

private def distance (a b : Square) : Nat := max (fileGap a b) (rankGap a b)

private def lineClear (board : Board) (a b : Square) : Bool :=
  let n := distance a b
  !Square.all.any fun s =>
    distance a s != 0 && distance s b != 0 &&
    fileGap a s + fileGap s b == fileGap a b &&
    rankGap a s + rankGap s b == rankGap a b &&
    distance a s + distance s b == n && (board s).isSome

/-- Whether a side attacks a square, including defended pieces and attacks by pinned pieces. -/
def Board.attacked (board : Board) (color : Color) (target : Square) : Bool :=
  Square.all.any fun source =>
    match board source with
    | none => false
    | some p => p.color == color && p.attacks source target &&
        (!slider p.kind || lineClear board source target)

/-- Whether the specified side has a king under attack. -/
def Position.inCheck (pos : Position) (color : Color) : Bool :=
  Square.all.any fun s =>
    pos.board s == some ⟨color, .king⟩ && pos.board.attacked color.opponent s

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
      !lineClear pos.board home rook then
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

/-- Validate and apply one move. Coordinates and promotion are supplied explicitly. -/
def Position.play (pos : Position) (m : Move) : Except String Position := do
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
    else if !p.attacks m.source m.to || (slider p.kind && !lineClear pos.board m.source m.to) then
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

/-- Legal moves paired with their resulting positions. -/
def Position.legalMoves (pos : Position) : List (Move × Position) :=
  Square.all.flatMap fun source =>
    match pos.board source with
    | some p =>
      if p.color != pos.turn then [] else
        Square.all.flatMap fun to =>
          let choices := if p.kind == .pawn && to.rank == p.color.opponent.homeRank then
            [some PieceKind.queen, some .rook, some .bishop, some .knight]
            else [none]
          choices.filterMap fun promotion =>
            let m : Move := ⟨source, to, promotion⟩
            match pos.play m with
            | .ok next => some (m, next)
            | .error _ => none
    | none => []

end ChessTheory
