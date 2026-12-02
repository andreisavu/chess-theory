import ChessKingRookKing.SmallRoomMate

namespace Chess.KRK

private def extraSquares (corner : Bool) : List Square :=
  if corner then [square "h5"] else [square "e8",square "f8",square "h4",square "h5"]

private theorem squeeze_region (a b c corner : Bool) (w : Square) :
    let f := orientSquare a b c
    let r := f (square "g6")
    let prev := f (cornerKing (!corner))
    admissible w r (f (cornerKing corner)) = true →
      ¬rookExposed .black w r prev → rookDivides w r prev = true →
      w ∈ ((cornerKingSquares corner ++ extraSquares corner).map f) := by
  obtain ⟨x,y⟩ := w
  revert x y
  cases a <;> cases b <;> cases c <;> cases corner <;> decide +kernel

private theorem squeeze_landing (a b c corner : Bool) {w : Square} {p : Position} (s : Start p)
    (place : let f := orientSquare a b c
      Placement p.board w (f (square "g6")) (f (cornerKing corner)))
    (safe : let f := orientSquare a b c
      ¬rookExposed .black w (f (square "g6")) (f (cornerKing (!corner))))
    (divides : let f := orientSquare a b c
      rookDivides w (f (square "g6")) (f (cornerKing (!corner))) = true)
    (fallback : Position → Move) : RoundProgress .white (strategy fallback) (fun _ => False) 5 p := by
  obtain ⟨ok,pos,bound⟩ := (start_iff_admissible place s.whiteTurn s.noCastling s.noEnPassant).mp s
  obtain ⟨d,mem,rfl⟩ := List.mem_map.mp (squeeze_region a b c corner w ok safe divides)
  rcases List.mem_append.mp mem with usual | extra
  · exact extend_budget 1 (cornerPlacements_mate_in_four a b c corner usual fallback s place)
  have viaG5 (k : Bool) {x} (step : CornerApproach x k (square "g5")) {q : Position}
      (valid : Start q) (h : let f := orientSquare a b c
        Placement q.board (f x) (f (square "g6")) (f (cornerKing k))) :
      RoundProgress .white (strategy fallback) (fun _ => False) 5 q := by
    apply step.continue a b c valid h fallback
    intro next reached kept
    exact cornerPlacements_mate_in_four a b c (!k) (w := square "g5") (by cases k <;> decide) fallback reached kept
  cases corner <;> simp only [extraSquares,Bool.false_eq_true,↓reduceIte,List.mem_cons,List.not_mem_nil,or_false] at extra
  · rcases extra with rfl | rfl | rfl | rfl
    · apply extend_budget (n := 2) 3
      rw [s.eq_of_placement place]
      exact cornerMate_in_two a b c (square "e8") (by decide) (by decide) fallback _ _ pos bound
    · apply extend_budget (n := 2) 3
      rw [s.eq_of_placement place]
      exact cornerMate_in_two a b c (square "f8") (by decide) (by decide) fallback _ _ pos bound
    · exact viaG5 false .h4Kh7 s place
    · exact viaG5 false .h5Kh7 s place
  · subst d
    exact viaG5 true .h5Kh8 s place

/-- After Black moves inside a two-square box behind a safe dividing rook,
White has at most five moves left. This statement is independent of the
White move that set up the box. -/
theorem Placement.small_box_reply_mates {q next : Position} {w r k : Square} {reply : Move}
    (post : Placement q.board w r k) (black : q.turn = .black) (rights : q.castling = {})
    (small : room r k ≤ 3) (divides : rookDivides w r k = true) (safe : ¬rookExposed .black w r k)
    (accepted : q.play reply = .ok next) (fallback : Position → Move) :
    RoundProgress .white (strategy fallback) (fun _ => False) 5 next := by
  have off : ¬(r.file = k.file ∨ r.rank = k.rank) := by intro eq; simp [room,eq] at small
  have inside := post.sameRoom_after_dividing_reply black rights divides safe
    (fun e => off (.inl e.symm)) (fun e => off (.inr e.symm)) accepted
  obtain ⟨valid,kept⟩ := post.start_after_nonExposed_reply black rights safe accepted
  have st := Position.loneKing_step (fun _ _ occ side => post.onlyBlack occ (side.trans black))
    (fun wing => by cases wing <;> simp [black,rights,CastlingRights.has]) accepted
  have moved : reply.to ≠ k := by
    intro eq
    have step := st.step
    simp [eq,Piece.attacksOnEmptyBoard,fileGap,rankGap] at step
  obtain ⟨a,b,c,rook,flight⟩ := smallRoom_flight_orientation small inside moved
  rw [rook] at kept safe divides
  rcases flight with ⟨before,after⟩ | ⟨before,after⟩
  all_goals rw [before] at safe divides; rw [after] at kept
  · exact squeeze_landing a b c true valid kept safe divides fallback
  · exact squeeze_landing a b c false valid kept safe divides fallback

/-- A selected squeeze to room score three forces board-level mate within
six White moves, including the squeeze. All legal Black replies are covered. -/
theorem smallSqueeze_mate_in_six {p q : Position} {w src k : Square} {m : Move}
    (s : Start p) (place : Placement p.board w src k) (found : selectSqueeze? p = some (m,q))
    (small : room m.to k ≤ 3) (fallback : Position → Move) :
    RoundProgress .white (strategy fallback) (fun _ => False) 6 p := by
  apply matePriorities_or_continue s fallback 4
  intro mate prep
  obtain ⟨played,black,live,_⟩ := selectSqueeze_progress place s.whiteTurn s.noCastling found
  obtain ⟨_,cond,_⟩ := selectSqueeze_optimal place s.whiteTurn found
  simp only [squeezeCondition, squeezeConditionForStatus,Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true',decide_eq_false_iff_not] at cond
  obtain ⟨⟨⟨⟨origin,_⟩,divides⟩,safe⟩,_⟩ := cond
  obtain ⟨post,_,rights⟩ := place.after_whiteRook s.whiteTurn s.noCastling origin played
  have choice : strategy fallback p = m := by
    simp [strategy,kingManeuverFirst,squeezeFirst,mateInTwoFirst,mateFirst,mate,prep,found]
  apply RoundProgress.step s.whiteTurn (choice ▸ played) black live
  intro reply next accepted
  exact post.small_box_reply_mates black rights small divides safe accepted fallback

/-- Any qualifying squeeze to room score three suffices: the selector
minimizes room, so its own choice has the same six-move guarantee. -/
theorem mate_of_small_squeeze_candidate {p q : Position} {w src k : Square} {m : Move}
    (s : Start p) (place : Placement p.board w src k) (played : p.play m = .ok q)
    (qualifies : squeezeCondition w src k m q = true) (small : room m.to k ≤ 3)
    (fallback : Position → Move) : RoundProgress .white (strategy fallback) (fun _ => False) 6 p := by
  cases found : selectSqueeze? p with
  | none =>
    have rejected := (selectSqueeze_none_iff place s.whiteTurn).mp found m q played
    simp [qualifies] at rejected
  | some entry =>
    obtain ⟨move,next⟩ := entry
    have best := (selectSqueeze_optimal place s.whiteTurn found).2.2 m q played qualifies
    exact smallSqueeze_mate_in_six s place found (Nat.le_trans best small) fallback

end Chess.KRK
