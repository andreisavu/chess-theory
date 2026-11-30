import ChessKingRookKing.SmallRoom
import ChessKingRookKing.CornerMate

namespace Chess.KRK

private theorem oriented_box (r k : Square) (three : room r k = 3) :
    ∃ a b c : Bool, let f := orientSquare a b c
      r = f (square "g6") ∧ (k = f (square "h7") ∨ k = f (square "h8")) := by
  obtain ⟨x,y⟩ := r
  obtain ⟨u,v⟩ := k
  revert x y u v
  decide +kernel

/-- Every flight inside a room of score at most three is the same corner
shuttle up to board symmetry. Both the rook and the ordered pair of Black
king squares use a single orientation. -/
theorem smallRoom_flight_orientation {r k t : Square} (small : room r k ≤ 3)
    (inside : SameRoom r k t) (moved : t ≠ k) :
    ∃ a b c : Bool, let f := orientSquare a b c
      r = f (square "g6") ∧
        ((k = f (square "h7") ∧ t = f (square "h8")) ∨
         (k = f (square "h8") ∧ t = f (square "h7"))) := by
  obtain ⟨a,b,c,hr,hk⟩ := oriented_box r k (Nat.le_antisymm small (three_le_room_of_distinct inside moved))
  refine ⟨a,b,c,hr,?_⟩
  subst r
  rcases hk with h | h <;> subst k
  · left
    refine ⟨rfl,smallRoom_destination_unique small inside ?_ moved ?_⟩
    all_goals cases a <;> cases b <;> cases c <;> first | (unfold SameRoom SameSide; decide) | decide
  · right
    refine ⟨rfl,smallRoom_destination_unique small inside ?_ moved ?_⟩
    all_goals cases a <;> cases b <;> cases c <;> first | (unfold SameRoom SameSide; decide) | decide

/-- Any legal defense after a selected small-room king maneuver leads to
an admitted position in one of the two oriented corner placements. -/
theorem selectKingManeuver_corner_reply {p q next : Position} {w r k rule m reply}
    (place : Placement p.board w r k) (turn : p.turn = .white) (rights : p.castling = {})
    (small : room r k ≤ 3) (chosen : selectKingManeuver? p = some (rule,m,q))
    (legal : q.play reply = .ok next) :
    Start next ∧ ∃ a b c : Bool, let f := orientSquare a b c
      (k = f (square "h7") ∧ Placement next.board m.to (f (square "g6")) (f (square "h8"))) ∨
      (k = f (square "h8") ∧ Placement next.board m.to (f (square "g6")) (f (square "h7"))) := by
  obtain ⟨played,_,all⟩ := selectKingManeuver_survival place turn rights chosen
  obtain ⟨s,h⟩ := all reply next legal
  have off : ¬(r.file = k.file ∨ r.rank = k.rank) := by intro eq; simp [room,eq] at small
  have inside := selectKingManeuver_sameRoom place turn rights chosen
    (fun eq => off (.inl eq.symm)) (fun eq => off (.inr eq.symm)) reply next legal
  obtain ⟨black,_,noRights,_,_,post⟩ := place.after_whiteMove turn rights played
  have st := Position.loneKing_step (fun _ _ occ side => post.onlyBlack occ (side.trans black))
    (fun wing => by cases wing <;> simp [black,noRights,CastlingRights.has]) legal
  have moved : reply.to ≠ k := by
    intro eq
    have step := st.step
    simp [eq,Piece.attacksOnEmptyBoard,fileGap,rankGap] at step
  obtain ⟨a,b,c,rook,flight⟩ := smallRoom_flight_orientation small inside moved
  refine ⟨s,a,b,c,?_⟩
  rw [rook] at h
  rcases flight with ⟨before,after⟩ | ⟨before,after⟩
  · exact .inl ⟨before,after ▸ h⟩
  · exact .inr ⟨before,after ▸ h⟩

end Chess.KRK
