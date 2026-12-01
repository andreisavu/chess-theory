import ChessKingRookKing.EscapeHomeGeometry
import ChessKingRookKing.HomeSelection

namespace Chess.KRK

/-- An exposed rook that must escape to the edge cannot need a second
consecutive escape. After every legal Black reply the rook selector finds
a home move. Higher mating or basic priorities may play first. -/
theorem exposed_escape_then_home {p q next : Position} {w r k m reply}
    (h : Placement p.board w r k) (s : Start p) (exposed : rookExposed .white w r k)
    (found : selectRookManeuver? p = some (.safe,m,q)) (accepted : q.play reply = .ok next) :
    ∃ home last, selectRookManeuver? next = some (.home,home,last) := by
  have noHome : hasRookHome w r k = false := by
    cases checked : hasRookHome w r k with
    | false => rfl
    | true =>
      obtain ⟨_,_,chosen⟩ := selectHome_of_geometry h s checked
      simp [found] at chosen
  have ok := ((start_iff_admissible h s.whiteTurn s.noCastling s.noEnPassant).mp s).1
  obtain ⟨edge,all⟩ := selectSafe_after_reply h s.whiteTurn s.noCastling found
  obtain ⟨valid,kept,safe⟩ := all reply next accepted
  have lands := ((start_iff_admissible kept valid.whiteTurn valid.noCastling valid.noEnPassant).mp valid).1
  obtain ⟨ray,step⟩ := selectRook_slide_and_flight h s found accepted
  exact selectHome_of_geometry kept valid (hasHome_after_exposed_escape ok exposed noHome ray edge step lands safe)

end Chess.KRK
