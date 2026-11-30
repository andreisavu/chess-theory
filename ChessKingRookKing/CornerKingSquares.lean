import ChessKingRookKing.SmallRoomOrientation

namespace Chess.KRK

/-- Possible White king squares after a selected king move and Black's flight,
with the rook normalized to g6. Black is now on h8 if `atCorner` is true,
and on h7 otherwise. -/
def cornerKingSquares (atCorner : Bool) : List Square :=
  if atCorner then [square "f5",square "f6",square "f7",square "g5"]
  else [square "e4",square "e5",square "e6",square "e7",square "f4",square "f5",
    square "f6",square "f7",square "g4",square "g5"]

private theorem king_region (a b c atCorner : Bool) (dst origin : Square) :
    let f := orientSquare a b c
    let r := f (square "g6")
    let prev := f (if atCorner then square "h7" else square "h8")
    let next := f (if atCorner then square "h8" else square "h7")
    admissible dst r next = true → ¬rookExposed .black dst r prev →
      smallRoomKingStep origin dst r prev = true →
      dst ∈ (cornerKingSquares atCorner).map f := by
  obtain ⟨x,y⟩ := dst
  obtain ⟨u,v⟩ := origin
  revert x y u v
  cases a <;> cases b <;> cases c <;> cases atCorner <;> decide +kernel

/-- After any selected king maneuver in a small room, every Black defense
leaves one of fourteen placements, up to symmetry. -/
theorem selectKingManeuver_corner_placement {p q next : Position} {w r k rule m reply}
    (place : Placement p.board w r k) (turn : p.turn = .white) (rights : p.castling = {})
    (small : room r k ≤ 3) (chosen : selectKingManeuver? p = some (rule,m,q))
    (legal : q.play reply = .ok next) :
    Start next ∧ ∃ a b c atCorner : Bool, ∃ origin ∈ cornerKingSquares atCorner,
      let f := orientSquare a b c
      Placement next.board (f origin) (f (square "g6"))
        (f (if atCorner then square "h8" else square "h7")) := by
  obtain ⟨s,a,b,c,flight⟩ := selectKingManeuver_corner_reply place turn rights small chosen legal
  obtain ⟨_,safe,step,_⟩ := kingRule_guards (selectKingManeuver_priority place turn chosen).2.1
  obtain ⟨_,_,all⟩ := selectKingManeuver_survival place turn rights chosen
  have actual := (all reply next legal).2
  refine ⟨s,a,b,c,?_⟩
  rcases flight with ⟨before,post⟩ | ⟨before,post⟩
  all_goals
    have eq := actual.pieceSquares.symm.trans post.pieceSquares
    simp only [Option.some.injEq, Prod.mk.injEq, true_and] at eq
    rw [eq.1,before] at safe step
    have ok := ((start_iff_admissible post s.whiteTurn s.noCastling s.noEnPassant).mp s).1
  · obtain ⟨d,mem,dst⟩ := List.mem_map.mp (king_region a b c true m.to w ok safe step)
    exact ⟨true,d,mem,by simpa [← dst] using post⟩
  · obtain ⟨d,mem,dst⟩ := List.mem_map.mp (king_region a b c false m.to w ok safe step)
    exact ⟨false,d,mem,by simpa [← dst] using post⟩

end Chess.KRK
