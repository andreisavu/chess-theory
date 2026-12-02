import Chess.AnalysisMoves
import Chess.RetrogradeTable
import ChessKingRookKing.RookManeuver

/-! Finite board-level KRK experiment. Keys are rank-major so that ties follow
the order of Position.legalMoves. Rook captures enter a closed graph of positions with two bare kings. -/
namespace Chess.KRK.Table

private def index (s : Square) := 8 * s.rank.val + s.file.val
private def squareAt (n : Nat) : Square := ⟨Fin.ofNat 8 n, Fin.ofNat 8 (n / 8)⟩
private def key (w r k : Square) (black : Bool) :=
  ((index w * 64 + index r) * 64 + index k) * 2 + black.toNat
private def squares (i : Nat) := (squareAt (i / 8192), squareAt (i / 128), squareAt (i / 2))
private def krkSize := 64 * 64 * 64 * 2

private def bareKey (w k : Square) (black : Bool) :=
  krkSize + (index w * 64 + index k) * 2 + black.toNat

private def ray (a b : Square) := a != b && (a.file == b.file || a.rank == b.rank)
private def blocked (a b x : Square) :=
  ray a x && ray x b &&
    manhattanDistance a b == manhattanDistance a x + manhattanDistance x b

private def inCheck (w r k : Square) := ray r k && !blocked r k w

private def neighbors := Square.all.toArray.map fun a =>
  Square.all.filter fun b => a != b && a.kingDistance b == 1

private def rays := Square.all.toArray.map fun a => Square.all.filter (ray a)

private def valid (w r k : Square) (black : Bool) :=
  w != r && r != k && w.kingDistance k > 1 && (black || !inCheck w r k)

private def children (w r k : Square) (black : Bool) : List Nat := Id.run do
  if !valid w r k black then return []
  if black then
    return neighbors[index k]!.filterMap fun d =>
      if d.kingDistance w ≤ 1 then none
      else if d == r then some (bareKey w d false)
      else if inCheck w r d then none else some (key w r d false)
  let kings := neighbors[index w]!.filterMap fun d =>
    if d != r && d.kingDistance k > 1 then some (key d r k true) else none
  let rooks := rays[index r]!.filterMap fun d =>
    if d != w && d != k && !blocked r d w && !blocked r d k then some (key w d k true) else none
  return if index w < index r then kings ++ rooks else rooks ++ kings

private def bareChildren (w k : Square) (black : Bool) :=
  if w.kingDistance k ≤ 1 then [] else
    let (moving,other) := if black then (k,w) else (w,k)
    neighbors[index moving]!.filterMap fun d =>
      if d.kingDistance other ≤ 1 then none
      else some (if black then bareKey w d false else bareKey d k true)

private def graph := Array.ofFn (n := krkSize + 64 * 64 * 2) fun i =>
  if i < krkSize then
    let (w,r,k) := squares i
    children w r k (i.val % 2 == 1)
  else bareChildren (squareAt (i / 128)) (squareAt (i / 2)) (i.val % 2 == 1)

-- Zero means undiscovered. A checkmate has encoded depth one.
private def seeds (edges : Array (List Nat)) := edges.mapIdx fun i cs =>
  let (w,r,k) := squares i
  if i < krkSize && i % 2 == 1 && cs.isEmpty && valid w r k true && inCheck w r k then 1 else 0

private def whiteMove (w r : Square) (child : Nat) : Move :=
  let (w',r',_) := squares child
  if w == w' then ⟨r,r',none⟩ else ⟨w,w',none⟩

private def labelled (edges : Array (List Nat)) : Retrograde.Graph :=
  ⟨edges.mapIdx (fun i cs => cs.map fun j =>
    let (w,r,k) := squares i
    let (_,_,k') := squares j
    let m := if i % 2 == 1 then Move.mk k k' none
      else if i ≥ krkSize then Move.mk (squareAt (i / 128)) (squareAt (j / 128)) none
      else whiteMove w r j
    (m,j)), fun i => i % 2 == 0⟩

private def priority (w r k : Square) (j : Nat) (opt : Array Nat)
    (edges : Array (List Nat)) : Option (Nat × Nat) := do
  -- These are precisely the immediate-mate and prepare-mate tests on a Black node.
  if opt[j]! == 1 then return (0,0)
  if opt[j]! == 3 then return (1,0)
  guard (!edges[j]!.isEmpty)
  let m := whiteMove w r j
  if squeezeConditionForStatus w r k m .playable then return (2,room m.to k)
  if let some rule := kingRuleForStatus? w r k m .playable then return (3,rule.priority)
  let rule ← rookRuleForStatus? w r k m .playable
  return (4,rule.priority m.to k)

private def restricted (edges : Array (List Nat)) (opt : Array Nat) :=
  edges.mapIdx fun i cs =>
    if i ≥ krkSize || i % 2 == 1 then cs else
      let (w,r,k) := squares i
      let scored := cs.filterMap fun j => (priority w r k j opt edges).map (j, ·)
      -- All within-rule scores are at most 15. Preserve the first tied move.
      ((scored.minOn? (fun e => e.2.1 * 16 + e.2.2)).map Prod.fst).toList

private def position (i : Nat) : Position :=
  let (w,r,k) := squares i
  { board := fun s =>
      if s == w then some ⟨.white,.king⟩
      else if s == r then some ⟨.white,.rook⟩
      else if s == k then some ⟨.black,.king⟩ else none
    turn := if i % 2 == 0 then .white else .black }

/-- Check the compact graph against the core validator and move enumeration.
For each represented board this also checks the move order used for ties. -/
def audit (lo hi : Nat) : IO Unit := do
  for i in [lo:min hi krkSize] do
    let (w,r,k) := squares i
    if w == r || w == k || r == k then continue
    let black := i % 2 == 1
    let p := position i
    unless valid w r k black == p.validate.isOk do throw (IO.userError s!"validity {i}")
    if !valid w r k black then continue
    let mut actual := #[]
    for (m,q) in p.analysisMoves do
      unless q.enPassant.isNone && q.castling == {} do
        throw (IO.userError s!"special rights after a KRK move at {i}")
      if let some (w',r',k') := pieceSquares? q.board then
        let j := key w' r' k' (q.turn == .black)
        let expected : Move := if black then ⟨k,k',none⟩ else whiteMove w r j
        unless m == expected do throw (IO.userError s!"move label at {i}")
        actual := actual.push j
      else
        unless black && m == ⟨k,r,none⟩ && q.turn == .white &&
            q.board w == some ⟨.white,.king⟩ && q.board r == some ⟨.black,.king⟩ &&
            Square.all.all (fun s => s == w || s == r || (q.board s).isNone) do
          throw (IO.userError s!"unexpected material exit at {i}")
        actual := actual.push (bareKey w r false)
    unless actual.toList == children w r k black do throw (IO.userError s!"children {i}")
    if actual.isEmpty then
      unless (black && inCheck w r k) == (p.status == .checkmate .white) do
        throw (IO.userError s!"mate seed {i}")

  -- Check the capture boundary as well: each playable bare-kings placement
  -- has all its legal replies, stays within bare kings, and never seeds mate.
  for i in [krkSize:graph.size] do
    let w := squareAt (i / 128)
    let k := squareAt (i / 2)
    if w.kingDistance k ≤ 1 then continue
    let black := i % 2 == 1
    let board : Board := fun s =>
      if s == w then some ⟨.white,.king⟩ else if s == k then some ⟨.black,.king⟩ else none
    let p : Position := { board, turn := if black then .black else .white }
    let moves := p.analysisMoves
    let js := moves.map fun (m,_) => if black then bareKey w m.to false else bareKey m.to k true
    unless !moves.isEmpty && js == graph[i]! do throw (IO.userError s!"bare kings at {i}")

/-- Replay a longest defense with the ordinary move validator and verify mate.
On the restricted line also compare every White move with the original selector. -/
private def replay (start : Nat) (table : Retrograde.Solved) (checkSelector : Bool) : IO Unit := do
  let p := position start
  if h : start < table.graph.edges.size then
    let accept := fun (q : Position) (m : Move) =>
      !checkSelector || q.turn == .black || strategy (fun _ => ⟨m.source,m.source,none⟩) q == m
    let line ← IO.ofExcept (table.replay ⟨start,h⟩ p (fun q => q.status == .checkmate .white) accept)
    IO.println (String.intercalate " " (line.map fun m => m.source.algebraic ++ m.to.algebraic))
  else throw (IO.userError "invalid replay key")

private def describe (i : Nat) (solved : Retrograde.Solved) (policy : Array (List Nat)) (opt fixed : Array Nat) :
    String := Id.run do
  let (w,r,k) := squares i
  let showMove := fun j =>
    let m := whiteMove w r j
    m.source.algebraic ++ m.to.algebraic
  let best := if h : i < solved.graph.edges.size then
    (solved.optimal ⟨i,h⟩).map Prod.snd else []
  let forcedFirst := opt[policy[i]!.head!]!
  return s!"WK {w.algebraic}, WR {r.algebraic}, BK {k.algebraic}  " ++
    s!"optimal {opt[i]! - 1} {best.map showMove}, selector {fixed[i]! - 1} " ++
    s!"{policy[i]!.map showMove}, selected move then optimal {forcedFirst}"

-- A file reflection preserves mate distance. Rank-major tie breaking can
-- nevertheless send the selector down different paths on the two boards.
private def reflectFiles (i : Nat) :=
  let flip := fun (s : Square) => { s with file := Fin.rev s.file }
  let (w,r,k) := squares i
  key (flip w) (flip r) (flip k) false

-- Re-evaluate both shallow mirror examples through the board-level theorem,
-- without using compact keys for their continuations.
private def checkShallowDepth (i depth : Nat) : IO Unit := do
  let won := retrogradeLayer .white (fun p => p.status == .checkmate .white)
  let p := position i
  unless won depth p && (depth == 0 || !won (depth - 1) p) do
    throw (IO.userError s!"reference depth disagrees at {i}")

/-- Compare the unrestricted and selector-restricted fixed points. Print a
representative of each new record in the selector's excess mate distance. -/
def compare : IO Unit := do
  let edges := graph
  let initial := seeds edges
  let solved ← IO.ofExcept ((labelled edges).solve fun i => initial[i]! == 1)
  let opt := solved.encoded
  let policy := restricted edges opt
  let selected ← IO.ofExcept ((labelled policy).solve fun i => initial[i]! == 1)
  let fixed := selected.encoded
  let mut wins := 0
  let mut lost := 0
  let mut record := 0
  let mut excess := 0
  let mut slow := 0
  let mut firstRecord := 0
  let mut maxFirst := 0
  let mut optimalFirst := 0
  let mut tiedRecords := 0
  let mut mirrorRecord := 0
  let mut maxMirror := 0
  for i in [:krkSize:2] do
    if opt[i]! == 0 then continue
    wins := wins + 1
    if fixed[i]! == 0 then
      lost := lost + 1
      continue
    let mirror := reflectFiles i
    unless opt[mirror]! == opt[i]! do throw (IO.userError "asymmetric optimal distance")
    if fixed[mirror]! != 0 && fixed[i]! - fixed[mirror]! > maxMirror then
      maxMirror := fixed[i]! - fixed[mirror]!
      mirrorRecord := i
    let gap := fixed[i]! - opt[i]!
    if gap > 0 then slow := slow + 1
    let firstGap := opt[policy[i]!.head!]! + 1 - opt[i]!
    if firstGap == 0 then optimalFirst := optimalFirst + 1
    if firstGap > maxFirst then
      maxFirst := firstGap
      firstRecord := i
    if gap > excess then
      record := i
      excess := gap
      tiedRecords := 0
      IO.println (describe i solved policy opt fixed)
    if gap == excess then tiedRecords := tiedRecords + 1
  if maxMirror > 0 then
    IO.println s!"Maximum file-reflection gap {maxMirror}"
    IO.println (describe mirrorRecord solved policy opt fixed)
    IO.println (describe (reflectFiles mirrorRecord) solved policy opt fixed)
    if opt[mirrorRecord]! ≤ 6 then
      checkShallowDepth mirrorRecord (opt[mirrorRecord]! - 1)
      checkShallowDepth (reflectFiles mirrorRecord) (opt[mirrorRecord]! - 1)
  IO.println s!"Maximum first-move cost {maxFirst}: {describe firstRecord solved policy opt fixed}"
  IO.println s!"Optimal first moves {optimalFirst}; positions attaining maximum excess {tiedRecords}"
  IO.println s!"White-to-move wins {wins}, outside selector wins {lost}, slower wins {slow}, maximum excess {excess} plies"
  IO.println "Largest first-move cost, optimal line:"
  replay firstRecord solved false
  IO.println "Largest first-move cost, selector line:"
  replay firstRecord selected true
  IO.println "Largest full-policy cost, optimal line:"
  replay record solved false
  IO.println "Largest full-policy cost, selector line:"
  replay record selected true

end Chess.KRK.Table
