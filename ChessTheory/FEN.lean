import ChessTheory.Move

/-! Parser for six-field orthodox Forsyth–Edwards notation. -/
namespace ChessTheory.FEN

private def piece (ch : Char) : Option Piece := do
  let kind ← match ch.toLower with
    | 'p' => some PieceKind.pawn
    | 'n' => some PieceKind.knight
    | 'b' => some PieceKind.bishop
    | 'r' => some PieceKind.rook
    | 'q' => some PieceKind.queen
    | 'k' => some PieceKind.king
    | _ => none
  return ⟨if ch.isUpper then .white else .black, kind⟩

private def rank (chars : List Char) : Except String (List (Option Piece)) := do
  if (chars.zip (chars.drop 1)).any (fun (a, b) => a.isDigit && b.isDigit) then
    throw "adjacent empty-square counts in FEN rank"
  let cells ← chars.mapM fun ch =>
    if ch ≥ '1' && ch ≤ '8' then .ok (List.replicate (ch.toNat - '0'.toNat) none)
    else match piece ch with
    | some p => .ok [some p]
    | none => .error s!"invalid placement character '{ch}'"
  let cells := cells.flatten
  if cells.length != 8 then throw "each FEN rank must expand to eight squares"
  return cells

/-- Parse a FEN record and check its syntax and basic position consistency. -/
def parse (input : String) : Except String Position := do
  let [placement, active, rights, ep, half, full] :=
    (input.splitOn " ").filter (!·.isEmpty) | throw "FEN requires six fields"
  let ranks ← (placement.splitOn "/").mapM fun s => rank s.toList
  if ranks.length != 8 then throw "FEN requires eight ranks"
  let board : Board := fun s => ((ranks[7 - s.rank.val]?.getD [])[s.file.val]?).getD none
  let turn ← match active with
    | "w" => pure Color.white
    | "b" => pure Color.black
    | _ => throw "active side must be w or b"
  let flags := if rights == "-" then [] else rights.toList
  if rights != "-" && flags != "KQkq".toList.filter flags.contains then
    throw "castling field must be - or an ordered subset of KQkq"
  let castling : CastlingRights := ⟨flags.contains 'K', flags.contains 'Q',
    flags.contains 'k', flags.contains 'q'⟩
  let some halfmove := half.toNat? | throw "invalid halfmove clock"
  let some fullmove := full.toNat? | throw "invalid fullmove number"
  if fullmove == 0 then throw "fullmove number must be positive"
  for color in [Color.white, .black] do
    let kings := Square.all.filter fun s => board s == some ⟨color, .king⟩
    if kings.length != 1 then throw s!"expected one {repr color} king"
    for wing in [true, false] do
      if castling.has color wing &&
          (board ⟨4, color.homeRank⟩ != some ⟨color, .king⟩ ||
           board ⟨if wing then 7 else 0, color.homeRank⟩ != some ⟨color, .rook⟩) then
        throw "castling right requires a king and rook on their home squares"
  if Square.all.any (fun s =>
      (s.rank == 0 || s.rank == 7) && (board s).any (·.kind == .pawn)) then
    throw "pawn on a promotion rank"
  let enPassant ← if ep == "-" then pure none else do
    let some target := Square.fromAlgebraic ep | throw "invalid en passant square"
    let (targetRank, pawnRank, originRank) : Fin 8 × Fin 8 × Fin 8 :=
      if turn == .white then (5, 4, 6) else (2, 3, 1)
    if target.rank != targetRank || (board target).isSome ||
        (board ⟨target.file, originRank⟩).isSome ||
        board ⟨target.file, pawnRank⟩ != some ⟨turn.opponent, .pawn⟩ || halfmove != 0 then
      throw "en passant target is inconsistent with a double pawn advance"
    pure (some target)
  let pos : Position := { board, turn, castling, enPassant, halfmove, fullmove }
  if pos.inCheck turn.opponent then throw "side that just moved cannot be in check"
  return pos

end ChessTheory.FEN
