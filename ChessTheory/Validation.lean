import ChessTheory.Attack

/-! Local position consistency for orthodox chess. -/
namespace ChessTheory

/-- Check local invariants required by legal play, independent of reachability. -/
def Position.validate (pos : Position) : Except String Unit := do
  if pos.fullmove == 0 then throw "fullmove number must be positive"
  let elapsed := 2 * (pos.fullmove - 1) + (if pos.turn == .black then 1 else 0)
  if pos.halfmove > elapsed then throw "halfmove clock exceeds elapsed plies"
  for color in [Color.white, .black] do
    let pieces := Square.all.filterMap fun s => (pos.board s).filter (·.color == color)
    if (pieces.filter (·.kind == .king)).length != 1 then
      throw s!"expected one {repr color} king"
    if (pieces.filter (·.kind == .pawn)).length > 8 || pieces.length > 16 then
      throw s!"too many pieces or pawns for {repr color}"
    for wing in [true, false] do
      if pos.castling.has color wing &&
          (pos.board ⟨4, color.homeRank⟩ != some ⟨color, .king⟩ ||
           pos.board ⟨if wing then 7 else 0, color.homeRank⟩ != some ⟨color, .rook⟩) then
        throw "castling right requires a king and rook on their home squares"
  if Square.all.any (fun s =>
      (s.rank == 0 || s.rank == 7) && (pos.board s).any (·.kind == .pawn)) then
    throw "pawn on a promotion rank"
  if let some target := pos.enPassant then
    let (targetRank, pawnRank, originRank) : Fin 8 × Fin 8 × Fin 8 :=
      if pos.turn == .white then (5, 4, 6) else (2, 3, 1)
    if target.rank != targetRank || (pos.board target).isSome ||
        (pos.board ⟨target.file, originRank⟩).isSome ||
        pos.board ⟨target.file, pawnRank⟩ != some ⟨pos.turn.opponent, .pawn⟩ ||
        pos.halfmove != 0 || (pos.turn == .white && pos.fullmove == 1) then
      throw "en passant target is inconsistent with a double pawn advance"
  if pos.inCheck pos.turn.opponent then throw "side that just moved cannot be in check"

/-- The local validity predicate used by the executable rules. -/
def Position.Valid (pos : Position) : Prop := pos.validate = .ok ()

end ChessTheory
