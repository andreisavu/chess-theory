import Chess.FEN
import ChessNotation.GameSAN

/-! Loading and stepping the main line of an orthodox PGN game. -/
namespace Chess.PGN

private def flush (word : List Char) (words : List String) : List String :=
  if word.isEmpty then words else String.ofList word.reverse :: words

private inductive LexMode where
  | text | comment | lineComment | tag | quoted | escaped

private def lex (input : String) : Except String (List String) := do
  let mut mode := LexMode.text
  let mut depth := 0
  let mut word : List Char := []
  let mut words : List String := []
  let input := String.intercalate "\n" ((input.splitOn "\n").filter (!·.startsWith "%"))
  for c in input.toList do
    match mode with
    | .lineComment =>
      if c == '\n' then mode := .text
    | .comment =>
      if c == '}' then mode := .text
    | .tag =>
      word := c :: word
      if c == '"' then mode := .quoted
      else if c == ']' then
        words := flush word words
        word := []
        mode := .text
    | .quoted =>
      word := c :: word
      if c == '\\' then mode := .escaped
      else if c == '"' then mode := .tag
    | .escaped =>
      word := c :: word
      mode := .quoted
    | .text =>
      if c.isWhitespace || c == '{' || c == ';' || c == '(' || c == ')' || c == '[' then
        words := flush word words
        word := []
        if c == '{' then mode := .comment
        else if c == ';' then mode := .lineComment
        else if c == '(' then depth := depth + 1
        else if c == ')' then
          if depth == 0 then throw "unmatched PGN variation close"
          depth := depth - 1
        else if c == '[' then
          if depth != 0 then throw "tag pair inside variation"
          word := [c]
          mode := .tag
      else if depth == 0 then
        if c == '$' || c == '*' || c == '.' then
          words := flush word words
          word := []
          if c == '$' then word := [c]
          else if c == '*' then words := "*" :: words
        else
          word := c :: word
  match mode with
  | .text | .lineComment => pure ()
  | _ => throw "unterminated PGN comment or tag pair"
  if depth != 0 then throw "unterminated PGN variation"
  return (flush word words).reverse

private def parseTag (word : String) : Except String (String × String) := do
  let chars := (word.toList.drop 1).dropWhile Char.isWhitespace
  let name := chars.takeWhile (fun c => !c.isWhitespace && c != '"')
  if name.isEmpty || !name.all (fun c => c.isAlphanum || c == '_') then
    throw "invalid PGN tag name"
  let '"' :: rest := (chars.drop name.length).dropWhile Char.isWhitespace
    | throw "expected quoted PGN tag value"
  let mut pending := rest
  let mut value := []
  for _ in rest do
    match pending with
    | '"' :: tail =>
      if tail.dropWhile Char.isWhitespace != [']'] then throw "invalid PGN tag closing"
      return (String.ofList name, String.ofList value.reverse)
    | '\\' :: c :: tail =>
      if c != '\\' && c != '"' then throw "invalid escape in PGN tag"
      value := c :: value
      pending := tail
    | c :: tail =>
      value := c :: value
      pending := tail
    | [] => throw "unterminated PGN tag value"
  throw "unterminated PGN tag value"

private def parseResult : String → Option (Option GameResult)
  | "1-0" => some (some (.win .white))
  | "0-1" => some (some (.win .black))
  | "1/2-1/2" => some (some .draw)
  | "*" => some none
  | _ => none

/-- A cursor over one PGN main line. Validation of SAN occurs when stepping. -/
structure Replay where
  /-- Current position. -/
  position : Position
  /-- Main-line SAN tokens yet to play. -/
  remaining : List String
  /-- Number of plies already played since the starting position. -/
  ply : Nat := 0
  /-- Repetition keys observed before the replay cursor. -/
  prior : List RepetitionKey := []
  /-- Recorded game termination marker. -/
  result : Option GameResult
  /-- PGN metadata in input order. -/
  tags : List (String × String)

/-- The current game state, independent of the PGN tokens and tags. -/
def Replay.game (replay : Replay) : GameState := ⟨replay.position, replay.prior⟩

/-- Load one PGN game, retaining metadata and skipping comments and variations. -/
def load (input : String) : Except String Replay := do
  let words ← lex input
  let tags ← (words.takeWhile (·.startsWith "[")).mapM parseTag
  if (tags.map Prod.fst).eraseDups.length != tags.length then throw "duplicate PGN tag"
  let header := fun key => (tags.find? (fun tag => tag.1 == key)).map Prod.snd
  let position ← match header "SetUp", header "FEN" with
    | some "1", some fen => FEN.parse fen
    | none, none | some "0", none => pure Position.initial
    | _, _ => throw "a custom PGN start requires SetUp 1 and a FEN tag"
  let mut moves := []
  let mut result := none
  for word in words.drop tags.length do
    if result.isSome then throw "unexpected content after PGN result marker"
    if word.startsWith "[" then throw "unexpected PGN tag in movetext"
    let chars := word.toList
    if chars.all Char.isDigit then
      let number := position.fullmove +
        (moves.length + (if position.turn == .black then 1 else 0)) / 2
      if word.toNat? != some number then
        throw s!"incorrect PGN move number '{word}'; expected {number}"
    else if word.startsWith "$" then
      if moves.isEmpty || chars.length < 2 || !(chars.drop 1).all Char.isDigit then
        throw "invalid PGN numeric annotation"
    else if let some marker := parseResult word then result := some marker
    else moves := word :: moves
  let some termination := result | throw "missing PGN result marker"
  if (header "Result").any (fun tag => parseResult tag != some termination) then throw "PGN Result tag disagrees with movetext"
  return { position, remaining := moves.reverse, result := termination, tags }

/-- Resolve the game outcome once the cursor has reached the end of the main line.
Returns none while there are still moves to validate. -/
def Replay.outcome (replay : Replay) : Except String (Option GameOutcome) := do
  if !replay.remaining.isEmpty then return none
  return some (← replay.game.status.resolve replay.result)

/-- Validate and apply the next SAN token, or return none at the end. -/
def Replay.step (replay : Replay) : Except String (Option (Move × Replay)) := do
  let token :: rest := replay.remaining | do
    let _ ← replay.outcome
    return none
  match replay.game.playSAN token with
  | .error msg => throw s!"ply {replay.ply + 1}: {msg}"
  | .ok (move, game) =>
    let next := { replay with
      position := game.position, prior := game.prior, remaining := rest, ply := replay.ply + 1 }
    let _ ← next.outcome
    return some (move, next)

/-- Validated main line and adjudicated record. -/
structure CompletedReplay extends GameState where
  /-- Validated number of plies. -/
  ply : Nat
  /-- Recorded metadata. -/
  tags : List (String × String)
  /-- Outcome at the end of the main line. -/
  outcome : GameOutcome

/-- Validate all remaining main-line moves and return the final cursor. -/
def Replay.finish (replay : Replay) : Except String CompletedReplay := do
  let mut cursor := replay
  for _ in replay.remaining do
    let some (_, next) ← cursor.step | throw "unexpected end of replay"
    cursor := next
  return ⟨cursor.game, cursor.ply, cursor.tags, ← cursor.game.status.resolve cursor.result⟩

end Chess.PGN
