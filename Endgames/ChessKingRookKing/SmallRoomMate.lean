import ChessKingRookKing.CornerKingApproach
import ChessKingRookKing.CornerKingSquares

namespace Chess.KRK

private abbrev Wins (a b c : Bool) (fallback : Position → Move) (w : Square) (k : Bool) (n : Nat) :=
  ∀ p : Position, Start p → (let f := orientSquare a b c
    Placement p.board (f w) (f (square "g6")) (f (cornerKing k))) →
    RoundProgress .white (strategy fallback) (fun _ => False) n p

private theorem near_finish {a b c w fallback}
    (ok : admissible w (square "g6") (square "h7") = true)
    (step : (Piece.mk .white .king).attacksOnEmptyBoard w (square "f7") = true) :
    Wins a b c fallback w false 2 := by
  intro p s h
  obtain ⟨_,pos,bound⟩ := (start_iff_admissible h s.whiteTurn s.noCastling s.noEnPassant).mp s
  exact s.eq_of_placement h ▸ cornerMate_in_two a b c w ok step fallback _ _ pos bound

private theorem preceding {a b c w d k n fallback} (step : CornerApproach w k d)
    (finish : Wins a b c fallback d (!k) (n+1)) : Wins a b c fallback w k (n+2) :=
  fun _ s h => step.continue a b c s h fallback finish

/-- All fourteen placements identified after a small-room king round lead
to board-level mate within four further White moves in every orientation. -/
theorem cornerPlacements_mate_in_four (a b c k : Bool) {w : Square}
    (member : w ∈ cornerKingSquares k) (fallback : Position → Move) {p : Position} (s : Start p)
    (h : let f := orientSquare a b c
      Placement p.board (f w) (f (square "g6")) (f (cornerKing k))) :
    RoundProgress .white (strategy fallback) (fun _ => False) 4 p := by
  have f6 : Wins a b c fallback (square "f6") false 2 := near_finish (by decide) (by decide)
  have f7 : Wins a b c fallback (square "f7") false 2 := fun _ v kept => cornerRook_mate_in_two a b c v kept fallback
  have viaF6 := preceding .f6Kh8 f7
  have viaF5 := preceding .f5Kh8 f6
  have viaG5 := preceding .g5Kh8 f6
  cases k <;> simp only [cornerKingSquares, Bool.false_eq_true, ↓reduceIte, List.mem_cons,
    List.not_mem_nil, or_false] at member
  · rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact preceding .e4Kh7 viaF5 p s h
    · exact preceding .e5Kh7 viaF6 p s h
    · exact extend_budget 2 (near_finish (w := square "e6") (by decide) (by decide) p s h)
    · exact extend_budget 2 (near_finish (w := square "e7") (by decide) (by decide) p s h)
    · exact preceding .f4Kh7 viaG5 p s h
    · exact preceding .f5Kh7 viaF6 p s h
    · exact extend_budget 2 (f6 p s h)
    · exact extend_budget 2 (f7 p s h)
    · exact preceding .g4Kh7 viaG5 p s h
    · exact preceding .g5Kh7 viaF6 p s h
  · rcases member with rfl | rfl | rfl | rfl
    · exact extend_budget 1 (viaF5 p s h)
    · exact extend_budget 1 (viaF6 p s h)
    · exact extend_budget 3 (cornerRook_mate_in_one a b c s h fallback)
    · exact extend_budget 1 (viaG5 p s h)

/-- Once a basic king maneuver is available in a small room, the fixed
strategy forces mate within five White moves, including that first turn. -/
theorem smallRoom_king_mate_in_five {p q : Position} {w r k rule m}
    (s : Start p) (h : Placement p.board w r k) (small : room r k ≤ 3)
    (found : selectKingManeuver? p = some (rule,m,q)) (fallback : Position → Move) :
    RoundProgress .white (strategy fallback) (fun _ => False) 5 p := by
  apply smallRoom_selected_continuation s h small found fallback
  intro reply next legal
  obtain ⟨valid,a,b,c,corner,origin,mem,kept⟩ :=
    selectKingManeuver_corner_placement h s.whiteTurn s.noCastling small found legal
  exact cornerPlacements_mate_in_four a b c corner mem fallback valid kept

end Chess.KRK
