import ChessKingRookKing.KingManeuverReply
import ChessKingRookKing.RookManeuver

namespace Chess.KRK

private def width (wall king : Fin 8) := if king < wall then wall.val else 7 - wall.val

private theorem room_eq_widths {r k t : Square} (inside : SameRoom r k t) :
    room r k = width r.file k.file + width r.rank k.rank := by
  obtain ⟨x,y⟩ := inside
  unfold SameSide at x y
  have off : ¬(r.file = k.file ∨ r.rank = k.rank) := by omega
  simp only [room,off,ite_false]
  rfl

private theorem positive_width {r k t : Fin 8} (inside : SameSide r k t) : 0 < width r k := by
  unfold SameSide at inside
  unfold width
  split <;> omega

private theorem single_axis {r k t : Fin 8} (inside : SameSide r k t)
    (one : width r k ≤ 1) : t = k := by
  unfold SameSide at inside
  unfold width at one
  split at one <;> omega

private theorem double_axis {r k a b : Fin 8} (ia : SameSide r k a) (ib : SameSide r k b)
    (two : width r k ≤ 2) (ak : a ≠ k) (bk : b ≠ k) : a = b := by
  unfold SameSide at ia ib
  unfold width at two
  split at two <;> omega

private theorem square_eq {a b : Square} (x : a.file = b.file) (y : a.rank = b.rank) : a = b := by
  cases a; cases b; simp_all

/-- A confined king that actually steps to another square needs at least
a one-by-two rectangle. A lone corner square has room score two. -/
theorem three_le_room_of_distinct {r k t : Square} (inside : SameRoom r k t) (moved : t ≠ k) :
    3 ≤ room r k := by
  rw [room_eq_widths inside]
  have x := positive_width inside.1
  have y := positive_width inside.2
  apply Classical.byContradiction
  intro small
  exact moved (square_eq (single_axis inside.1 (by omega)) (single_axis inside.2 (by omega)))

/-- A room of score at most three contains at most one square other than
Black's current square. The rectangle may lie in any corner or orientation. -/
theorem smallRoom_destination_unique {r k a b : Square} (small : room r k ≤ 3)
    (ia : SameRoom r k a) (ib : SameRoom r k b) (ak : a ≠ k) (bk : b ≠ k) : a = b := by
  rw [room_eq_widths ia] at small
  have x := positive_width ia.1
  have y := positive_width ia.2
  by_cases one : width r.file k.file ≤ 1
  · have af := single_axis ia.1 one
    have bf := single_axis ib.1 one
    exact square_eq (af.trans bf.symm) (double_axis ia.2 ib.2 (by omega)
      (fun eq => ak (square_eq af eq)) (fun eq => bk (square_eq bf eq)))
  · have ar := single_axis ia.2 (by omega)
    have br := single_axis ib.2 (by omega)
    exact square_eq (double_axis ia.1 ib.1 (by omega)
      (fun eq => ak (square_eq eq ar)) (fun eq => bk (square_eq eq br))) (ar.trans br.symm)

private theorem exists_reply {q : Position} (live : q.status = .playable) :
    ∃ m next, q.play m = .ok next := by
  apply Position.exists_play_of_hasLegalMove
  cases moves : q.hasLegalMove
  · simp [Position.status,moves] at live
    split at live <;> try contradiction
    split at live <;> contradiction
  · rfl

private theorem reply_coordinates {q next : Position} {w r k : Square} {m : Move}
    (place : Placement q.board w r k) (black : q.turn = .black) (rights : q.castling = {})
    (played : q.play m = .ok next) : m.source = k ∧ m.promotion = none ∧ m.to ≠ k := by
  have step := Position.loneKing_step (fun _ _ occ side => place.onlyBlack occ (side.trans black))
    (fun wing => by cases wing <;> simp [black,rights,CastlingRights.has]) played
  refine ⟨step.origin,step.noPromotion,?_⟩
  intro equal
  have impossible := step.step
  simp [equal,Piece.attacksOnEmptyBoard,fileGap,rankGap] at impossible

/-- No selected squeeze can reduce the room below three. Such a slide
would leave no legal Black flight inside the rectangle it establishes. -/
theorem selectSqueeze_room_lower_bound {p q : Position} {w r k m} (place : Placement p.board w r k)
    (turn : p.turn = .white) (rights : p.castling = {}) (found : selectSqueeze? p = some (m,q)) :
    3 ≤ room m.to k ∧ room m.to k < room r k := by
  obtain ⟨played,black,live,all⟩ := selectSqueeze_progress place turn rights found
  obtain ⟨_,_,noRights,w',r',post⟩ := place.after_whiteMove turn rights played
  obtain ⟨reply,next,accepted⟩ := exists_reply live
  have inside := (all reply next accepted).sameRoom
  exact ⟨three_le_room_of_distinct inside (reply_coordinates post black noRights accepted).2.2,
    (room_eq_of_sameRoom inside) ▸ (all reply next accepted).smaller⟩

/-- Once the room has score three or less, the squeeze selector always declines. -/
theorem selectSqueeze_none_of_smallRoom {p : Position} {w r k} (place : Placement p.board w r k)
    (turn : p.turn = .white) (rights : p.castling = {}) (small : room r k ≤ 3) :
    selectSqueeze? p = none := by
  cases found : selectSqueeze? p with
  | none => rfl
  | some entry =>
    obtain ⟨lower,smaller⟩ := selectSqueeze_room_lower_bound place turn rights found
    omega

/-- In a small room a selected approach or waiting move leaves Black exactly
one legal reply. Playability forces a one-by-two box, and Black must move
to its other square. -/
theorem selectKingManeuver_smallRoom_reply {p q : Position} {w r k rule m}
    (place : Placement p.board w r k) (turn : p.turn = .white) (rights : p.castling = {})
    (small : room r k ≤ 3) (found : selectKingManeuver? p = some (rule,m,q)) :
    room r k = 3 ∧ ∃ reply next, q.play reply = .ok next ∧
      ∀ other last, q.play other = .ok last → other = reply ∧ last = next := by
  obtain ⟨played,live,_⟩ := selectKingManeuver_survival place turn rights found
  obtain ⟨black,_,noRights,w',r',post⟩ := place.after_whiteMove turn rights played
  have off : ¬(r.file = k.file ∨ r.rank = k.rank) := by
    intro aligned
    simp [room,aligned] at small
  have all := selectKingManeuver_sameRoom place turn rights found
    (fun eq => off (.inl eq.symm)) (fun eq => off (.inr eq.symm))
  obtain ⟨reply,next,accepted⟩ := exists_reply live
  obtain ⟨source,promo,moved⟩ := reply_coordinates post black noRights accepted
  have inside := all reply next accepted
  refine ⟨Nat.le_antisymm small (three_le_room_of_distinct inside moved),reply,next,accepted,?_⟩
  intro other last legal
  obtain ⟨source',promo',moved'⟩ := reply_coordinates post black noRights legal
  have dst := smallRoom_destination_unique small (all other last legal) inside moved' moved
  have eq : other = reply := by cases other; cases reply; simp_all
  subst other
  exact ⟨rfl,Except.ok.inj (legal.symm.trans accepted)⟩

/-- To certify mate in two from a small room, it suffices to find mate in
one after a single legal Black reply to a candidate selected king maneuver.
The complete strategy can choose an earlier mating move. -/
theorem smallRoom_mate_in_two {p q next : Position} {w r k rule m reply}
    (place : Placement p.board w r k) (turn : p.turn = .white) (rights : p.castling = {})
    (small : room r k ≤ 3) (found : selectKingManeuver? p = some (rule,m,q))
    (accepted : q.play reply = .ok next) (finish : (immediateMate? next).isSome = true)
    (fallback : Position → Move) :
    RoundProgress .white (strategy fallback) (fun _ => False) 2 p := by
  obtain ⟨played,live,_⟩ := selectKingManeuver_survival place turn rights found
  have black := (place.after_whiteMove turn rights played).1
  obtain ⟨_,only,last,_,unique⟩ := selectKingManeuver_smallRoom_reply place turn rights small found
  have ready : readyToMate q = true := by
    apply readyToMate_iff.mpr
    refine ⟨black,live,?_⟩
    intro other s legal
    have eq := (unique other s legal).2.trans (unique reply next accepted).2.symm
    obtain ⟨⟨move,final⟩,chosen⟩ := Option.isSome_iff_exists.mp finish
    exact ⟨move,final,eq ▸ chosen⟩
  apply mateInTwoFirst_progress _ turn
  exact .inr ⟨m,q,played,ready⟩

/-- Two successive selected king maneuvers in a small room make Black
shuttle out and back. White's two king moves can be different maneuvers. -/
theorem smallRoom_two_king_rounds_return {p q mid s last : Position}
    {w r k rule first reply rule' second defense}
    (place : Placement p.board w r k) (turn : p.turn = .white) (rights : p.castling = {})
    (small : room r k ≤ 3) (one : selectKingManeuver? p = some (rule,first,q))
    (accepted : q.play reply = .ok mid) (two : selectKingManeuver? mid = some (rule',second,s))
    (responded : s.play defense = .ok last) : defense.to = k ∧ Placement last.board second.to r k := by
  obtain ⟨played,_,all⟩ := selectKingManeuver_survival place turn rights one
  obtain ⟨black,_,noRights,_,_,post⟩ := place.after_whiteMove turn rights played
  have left := (reply_coordinates post black noRights accepted).2.2
  obtain ⟨start,midPlace⟩ := all reply mid accepted
  obtain ⟨played',_,all'⟩ := selectKingManeuver_survival midPlace start.whiteTurn start.noCastling two
  obtain ⟨black',_,noRights',_,_,post'⟩ := midPlace.after_whiteMove start.whiteTurn start.noCastling played'
  have moved := (reply_coordinates post' black' noRights' responded).2.2
  have off : ¬(r.file = k.file ∨ r.rank = k.rank) := by
    intro aligned
    simp [room,aligned] at small
  have inside := selectKingManeuver_sameRoom place turn rights one
    (fun eq => off (.inl eq.symm)) (fun eq => off (.inr eq.symm)) reply mid accepted
  have file := inside.1
  have rank := inside.2
  unfold SameSide at file rank
  have inside' := selectKingManeuver_sameRoom midPlace start.whiteTurn start.noCastling two
    (by omega) (by omega) defense last responded
  have back : SameRoom r reply.to k := ⟨by unfold SameSide; omega,by unfold SameSide; omega⟩
  have small' : room r reply.to ≤ 3 := (room_eq_of_sameRoom inside).symm ▸ small
  have returned := smallRoom_destination_unique small' inside' back moved left.symm
  exact ⟨returned, returned ▸ (all' defense last responded).2⟩

end Chess.KRK
