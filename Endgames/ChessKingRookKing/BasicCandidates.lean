import ChessKingRookKing.KingManeuver
import ChessKingRookKing.StartGeometry

namespace Chess.KRK

/-- A legal destination for a lone Black king, with all three pieces remaining.
The neighboring-square filter enforces the shape of the king step. -/
def hasFlight (w r k : Square) : Bool :=
  k.neighbors.any fun t => admissible w r t

/-- A possible basic king move in a large room: keep the dividing rook
within reach, avoid increasing the distance to it, and leave a flight. -/
def hasDividingKingStep (w r k : Square) : Bool :=
  w.neighbors.any fun d => admissible d r k && rookDivides d r k &&
    !decide (rookExposed .black d r k) && d.kingDistance r ≤ w.kingDistance r && hasFlight d r k

/-- A clear, safe rook slide that reduces the room and leaves Black a flight. -/
def hasSqueezeSlide (w r k : Square) : Bool :=
  Square.all.any fun d =>
    (r.file == d.file || r.rank == d.rank) && d != r && d != w && d != k &&
    room d k < room r k && rookDivides w d k && !decide (rookExposed .black w d k) &&
    !(r.between d).contains w && !(r.between d).contains k && hasFlight w d k

end Chess.KRK
