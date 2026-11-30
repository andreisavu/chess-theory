import ChessKingRookKing.BasicCandidates

namespace Chess.KRK

/-- The king classifier on a playable successor in a large room. -/
def largeKingRule (w r k d : Square) : Option KingRule := do
  guard (!decide (rookExposed .black d r k))
  let diagonal := w.file != d.file && w.rank != d.rank
  let divides := rookDivides d r k
  let corner := criticalSquare r k
  if (divides || lPattern d r k) && manhattanDistance d corner < manhattanDistance w corner then
    return if diagonal then .approachDiagonal else .approachStraight
  guard (divides && d.kingDistance r ≤ w.kingDistance r)
  return if diagonal then .keepDiagonal else .keepStraight

/-- With Black off the rook lines, a king step leaves a playable board
exactly when it leaves the kings apart and Black has a flight (for the
non-exposed rook required by the classifier). -/
def largeKingCandidates (w r k : Square) : List (KingRule × Square) :=
  w.neighbors.filterMap fun d => do
    let rule ← largeKingRule w r k d
    guard (admissible d r k && hasFlight d r k)
    return (rule,d)

/-- All destinations tied for best king priority. Keeping the ties lets
the proof apply regardless of the move generator's order. -/
def bestLargeKingSteps (w r k : Square) : List Square :=
  let candidates := largeKingCandidates w r k
  match candidates.minOn? (fun entry => entry.1.priority) with
  | none => []
  | some best => (candidates.filter (fun e => e.1.priority == best.1.priority)).map Prod.snd

/-- Test a bounded king-only block. A squeeze rules out a king round.
At each king destination include every flight to an admissible board. -/
def kingBlockBelow (limit : Nat) (r : Square) : Nat → Square → Square → Bool
  | 0,w,k => 15 * room r k + manhattanDistance w (criticalSquare r k) < limit
  | n+1,w,k =>
    room r k ≤ 3 || hasSqueezeSlide w r k ||
      (bestLargeKingSteps w r k).all fun d =>
        k.neighbors.all fun t => !(admissible d r t) || kingBlockBelow limit r n d t

/-- Check all off-line starts for a fixed pair of white pieces. Aligned
starts are handled by the strict room decrease on the first reply. -/
def checkKingTriples (r w : Square) : Bool :=
  Square.all.all fun k =>
    !(r.file != k.file && r.rank != k.rank && admissible w r k) ||
      kingBlockBelow (15 * room r k + manhattanDistance w (criticalSquare r k)) r 3 w k

end Chess.KRK
