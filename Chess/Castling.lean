import Chess.Attack
import Chess.MoveCandidates

namespace Chess

private def rookSquare (c : Color) (wing : CastlingSide) : Square :=
  ⟨if wing == .kingSide then 7 else 0, c.homeRank⟩

/-- Candidate castling placement after checking the rights, path and transit squares. -/
def Position.castleBoard (pos : Position) (m : Move) : Except String Board := do
  let c := pos.turn
  let wing : CastlingSide := if m.to.file == 6 then .kingSide else .queenSide
  let home : Square := ⟨4, c.homeRank⟩
  let cross : Square := ⟨if wing == .kingSide then 5 else 3, c.homeRank⟩
  let rook := rookSquare c wing
  let king : Piece := ⟨c, .king⟩
  if m.source != home || m.to.rank != c.homeRank || (wing == .queenSide && m.to.file != 2) ||
      !pos.castling.has c wing || pos.board rook != some ⟨c, .rook⟩ ||
      !pos.board.hasUnobstructedLine home rook then
    throw "castling unavailable or obstructed"
  let vacated := pos.board.place home none
  if pos.inCheck c || (vacated.place cross (some king)).attacked c.opponent cross then
    throw "cannot castle out of or through check"
  return ((vacated.place rook none).place cross (some ⟨c, .rook⟩)).place m.to (some king)

/-- Castling rights remaining after the given piece moves. -/
def Position.castlingAfter (pos : Position) (m : Move) (p : Piece) : CastlingRights :=
  let rights := if p.kind == .king then
    (pos.castling.clear p.color .kingSide).clear p.color .queenSide else pos.castling
  ([Color.white, .black]).foldl (fun rights color =>
    [CastlingSide.kingSide, .queenSide].foldl (fun rights wing =>
      let s := rookSquare color wing
      if (m.source == s && p == ⟨color, .rook⟩) ||
          (m.to == s && pos.board s == some ⟨color, .rook⟩) then
        rights.clear color wing else rights) rights) rights

end Chess
