import ChessKingRookKing.FinalRecoveryGeometry
import ChessKingRookKing.RecoveryMate

namespace Chess.KRK

private theorem no_preparation {p next rule w r k} (round : RecoveryRound p rule next)
    (h : Placement p.board w r k) : hasRookPreparation w r k = false := by
  cases prep : hasRookPreparation w r k with
  | false => rfl
  | true =>
    have available := prepare_available_of_rook_preparation round.start h prep
    simp [round.noPrep] at available

/-- A home move between two edge escapes would have to pass over a higher
strategy priority, either on the home turn or on the final escape turn. -/
theorem no_escape_home_escape {a b c d : Position}
    (escape : RecoveryRound a .safe b) (home : RecoveryRound b .home c)
    (again : RecoveryRound c .safe d) : False := by
  obtain ⟨w,r,k,h⟩ := escape.start.pieces
  obtain ⟨m,q,flight,found,legal⟩ := escape.moves
  obtain ⟨edge,all⟩ := selectSafe_after_reply h escape.start.whiteTurn escape.start.noCastling found
  have place := (all flight b legal).2.1
  have onEdge : rookOnEdge m.to = true := by
    simp [newEdge,rookOnEdge] at edge ⊢
    grind
  obtain ⟨n,after,reply,selected,accepted⟩ := home.moves
  have s := home.start
  obtain ⟨valid,kept⟩ := (selectRookManeuver_survival place s.whiteTurn s.noCastling selected).2.2 reply c accepted
  have past := home.home_predecessor (prior := fun src prev => rookOnEdge src && !hasRookPreparation w src prev)
    place selected accepted (by simp [onEdge,no_preparation home place])
  have ok := ((start_iff_admissible kept valid.whiteTurn valid.noCastling valid.noEnPassant).mp valid).1
  obtain available | basic | prep := edge_home_has_continuation ok past
  · obtain ⟨_,_,chosen⟩ := selectHome_of_geometry kept valid available
    obtain ⟨_,_,_,secondEscape,_⟩ := again.moves
    simp [secondEscape] at chosen
  · simp [again.no_basic_witness kept] at basic
  · simp [no_preparation again kept] at prep

/-- White's fixed KRK strategy forces board-level checkmate against every
legal defense from every admitted start. Its fallback can be arbitrary. -/
theorem Start.forcesMate {p : Position} (start : Start p) (fallback : Position → Move) :
    ForcesMate .white (strategy fallback) p :=
  start.forcesMate_of_no_escape_home_escape no_escape_home_escape fallback

end Chess.KRK
