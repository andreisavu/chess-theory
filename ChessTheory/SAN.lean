import ChessTheory.Move

/-! Standard algebraic notation resolved against legal moves. -/
namespace ChessTheory.SAN

private def letter : PieceKind → String
  | .pawn => ""
  | .knight => "N"
  | .bishop => "B"
  | .rook => "R"
  | .queen => "Q"
  | .king => "K"

private def core (pos : Position) (legal : List (Move × Position)) (m : Move) : String := Id.run do
  let some p := pos.board m.source | return ""
  if p.kind == .king && fileGap m.source m.to == 2 then
    return if m.to.file == 6 then "O-O" else "O-O-O"
  let capture := (pos.board m.to).isSome || (p.kind == .pawn && m.source.file != m.to.file)
  let [file, rank] := m.source.algebraic.toList | return ""
  let rivals := legal.filter fun (other, _) =>
    other.to == m.to && other.source != m.source && pos.board other.source == some p
  let qualifier :=
    if p.kind == .pawn then (if capture then String.singleton file else "")
    else if rivals.isEmpty then ""
    else if !rivals.any (fun (other, _) => other.source.file == m.source.file) then
      String.singleton file
    else if !rivals.any (fun (other, _) => other.source.rank == m.source.rank) then
      String.singleton rank
    else m.source.algebraic
  let promotion := m.promotion.map (fun k => "=" ++ letter k)
  return letter p.kind ++ qualifier ++ (if capture then "x" else "") ++
    m.to.algebraic ++ promotion.getD ""

/-- Resolve canonical SAN, accepting trailing annotation glyphs and zero-based castling spelling. -/
def play (pos : Position) (token : String) : Except String (Move × Position) := do
  let chars := (token.toList.reverse.dropWhile fun c => c == '!' || c == '?').reverse
  let token := String.ofList chars
  let token := if token.startsWith "0-0" then token.replace "0" "O" else token
  let suffix := if token.endsWith "#" then "#" else if token.endsWith "+" then "+" else ""
  let body := String.ofList (token.toList.take (token.length - suffix.length))
  let legal := pos.legalMoves
  let [(m, next)] := legal.filter (fun (m, _) => core pos legal m == body)
    | throw s!"'{token}' does not identify a unique legal SAN move"
  let check := next.inCheck next.turn
  let expected := if check then (if next.legalMoves.isEmpty then "#" else "+") else ""
  if suffix != expected then
    throw s!"'{token}' has incorrect check or mate suffix; expected '{body}{expected}'"
  return (m, next)

end ChessTheory.SAN
