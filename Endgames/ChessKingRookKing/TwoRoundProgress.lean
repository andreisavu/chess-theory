import ChessKingRookKing.WaitingRank

namespace Chess.KRK

/-- Check a chosen basic move against an earlier rank. The two reply-rank
lemmas allow the comparison on the board immediately after White moves. -/
def basicBelow (p : Position) (chosen : Move) (limit : Nat) : Bool :=
  match selectSqueeze? p with
  | some (m,q) => m == chosen && progressRank q < limit
  | none => Id.run do
    let some (_,r,k) := pieceSquares? p.board | return false
    let some (_,m,q) := selectKingManeuver? p | return false
    return k.file != r.file && k.rank != r.rank && m == chosen && progressRank q < limit

private theorem basicBelow_sound {p q : Position} (start : Start p) {m limit}
    (played : p.play m = .ok q) (checked : basicBelow p m limit = true) :
    ∀ reply next, q.play reply = .ok next → progressRank next < limit := by
  obtain ⟨w,r,k,place⟩ := start.pieces
  cases sq : selectSqueeze? p with
  | some entry =>
    obtain ⟨move,s⟩ := entry
    simp [basicBelow,sq] at checked
    obtain ⟨rfl,lower⟩ := checked
    have actual := (selectSqueeze_optimal place start.whiteTurn sq).1
    rw [played] at actual
    cases actual
    intro reply next accepted
    rwa [selectSqueeze_replyRank place start.whiteTurn start.noCastling sq reply next accepted]
  | none =>
    cases king : selectKingManeuver? p with
    | none => simp [basicBelow,sq,place.pieceSquares,king] at checked
    | some entry =>
      obtain ⟨rule,move,s⟩ := entry
      simp [basicBelow,sq,place.pieceSquares,king] at checked
      obtain ⟨⟨⟨file,rank⟩,rfl⟩,lower⟩ := checked
      have actual := (selectKingManeuver_priority place start.whiteTurn king).1
      rw [played] at actual
      cases actual
      intro reply next accepted
      rwa [selectKingManeuver_replyRank place start.whiteTurn start.noCastling king file rank reply next accepted]

/-- Following the actual strategy, consider each Black reply to White's
first move. If White's next basic move already certifies a rank below the
original one, every branch mates or reaches that checkpoint in two rounds. -/
theorem Start.twoRound_basicProgress {p q : Position} (start : Start p) (fallback : Position → Move)
    (played : p.play (strategy fallback p) = .ok q)
    (checks : q.legalMoves.all (fun (_,next) => basicBelow next (strategy fallback next) (progressRank p)) = true) :
    RoundProgress .white (strategy fallback) (fun next => Start next ∧ progressRank next < progressRank p) 2 p := by
  obtain ⟨_,_,first,chosen,ending⟩ := start.strategyRound
  rw [← chosen fallback,played] at first
  cases first
  rcases ending with mate | ⟨black,live,continues⟩
  · exact .mate start.whiteTurn played mate
  apply RoundProgress.step start.whiteTurn played black live
  intro reply next accepted
  have checked := List.all_eq_true.mp checks (reply,next) (Position.mem_legalMoves_iff.mpr accepted)
  have nextStart := continues reply next accepted
  obtain ⟨m,s,second,choice,endSecond⟩ := nextStart.strategyRound
  change basicBelow next (strategy fallback next) (progressRank p) = true at checked
  rw [choice fallback] at checked
  have lower := basicBelow_sound nextStart second checked
  rw [← choice fallback] at second
  rcases endSecond with mate | ⟨blackAgain,liveAgain,continuesAgain⟩
  · exact .mate nextStart.whiteTurn second mate
  apply RoundProgress.step nextStart.whiteTurn second blackAgain liveAgain
  intro defense last legal
  exact .reached ⟨continuesAgain defense last legal,lower defense last legal⟩

end Chess.KRK
