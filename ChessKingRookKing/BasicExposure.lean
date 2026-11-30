import ChessKingRookKing.BasicRun

namespace Chess.KRK

/-- Exposure on White's turn already gives White one tempo. Even the best
king step cannot catch up enough to satisfy the Black-turn distance test. -/
theorem selectKingManeuver_none_of_exposed {p : Position} {w r k : Square}
    (h : Placement p.board w r k) (turn : p.turn = .white) (rights : p.castling = {})
    (exposed : rookExposed .white w r k) : selectKingManeuver? p = none := by
  cases found : selectKingManeuver? p with
  | none => rfl
  | some entry =>
    obtain ⟨rule,m,q⟩ := entry
    have step := (selected_king_step h turn rights found).2
    have distance := kingDistance_le_after_step (d := r) (k := w) (t := m.to) step
    have guarded := (kingRule_guards (selectKingManeuver_priority h turn found).2.1).2.1
    simp [rookExposed] at exposed guarded
    omega

/-- If the rook starts exposed, a basic round must be a squeeze. -/
theorem BasicRound.squeeze_of_exposed {p next kind w r k} (round : BasicRound p kind next)
    (h : Placement p.board w r k) (exposed : rookExposed .white w r k) : kind = .squeeze := by
  obtain ⟨_,_,_,choice,_⟩ := round.moves
  cases choice with
  | squeeze => rfl
  | king _ selected =>
    rw [selectKingManeuver_none_of_exposed h round.start.whiteTurn round.start.noCastling exposed] at selected
    contradiction

/-- Every nonempty basic run from exposure lowers the room-and-distance
rank, even if several king maneuvers follow its first round. -/
theorem BasicRun.rank_lt_of_exposed {p last first rest w r k} (run : BasicRun p (first :: rest) last)
    (h : Placement p.board w r k) (exposed : rookExposed .white w r k) :
    progressRank last < progressRank p := by
  apply run.rank_lt_of_squeeze
  cases run with
  | cons round _ => simp [round.squeeze_of_exposed h exposed]

/-- Every basic round ends with White able to protect the rook in time,
whether it began with an exposed rook or an already protected one. -/
theorem BasicRound.nonExposed {p next kind} (round : BasicRound p kind next) :
    ∃ w r k, Placement next.board w r k ∧ ¬rookExposed .white w r k := by
  obtain ⟨w,r,k,h⟩ := round.start.pieces
  obtain ⟨m,q,reply,choice,legal⟩ := round.moves
  have turn := round.start.whiteTurn
  have rights := round.start.noCastling
  cases choice with
  | squeeze selected =>
    exact ⟨_,_,_,((selectSqueeze_progress h turn rights selected).2.2.2 reply next legal).placement,
      (selectSqueeze_divides_nonExposed h turn rights selected reply next legal).2⟩
  | king _ selected =>
    exact ⟨_,_,_,((selectKingManeuver_survival h turn rights selected).2.2 reply next legal).2,
      (selectKingManeuver_replyGeometry h turn rights selected reply next legal).1⟩

/-- After the first basic round the rook remains within reach at every
subsequent basic checkpoint, including the end of a run of any length. -/
theorem BasicRun.nonExposed {p last kinds} (run : BasicRun p kinds last) (nonempty : kinds ≠ []) :
    ∃ w r k, Placement last.board w r k ∧ ¬rookExposed .white w r k := by
  induction run with
  | nil => exact False.elim (nonempty rfl)
  | cons round tail ih =>
    cases tail with
    | nil => exact round.nonExposed
    | cons => exact ih (by simp)

/-- On an exposed board with both mating priorities and the squeeze
exhausted, the strategy plays a legal rook home or safe move. -/
theorem Start.rook_recovery_of_exposed {p : Position} {w r k : Square} (s : Start p)
    (h : Placement p.board w r k) (exposed : rookExposed .white w r k)
    (mate : immediateMate? p = none) (prep : prepareMate? p = none) (sq : selectSqueeze? p = none) :
    ∃ rule m q, selectRookManeuver? p = some (rule,m,q) ∧ p.play m = .ok q ∧
      ∀ fallback, strategy fallback p = m := by
  have king := selectKingManeuver_none_of_exposed h s.whiteTurn s.noCastling exposed
  cases rook : selectRookManeuver? p with
  | none =>
    have covered := Start.hasStrategyMove p s
    simp [KRK.hasStrategyMove,mate,prep,sq,king,rook] at covered
  | some entry =>
    obtain ⟨rule,m,q⟩ := entry
    exact ⟨_,_,_,rfl,(selectRookManeuver_priority h s.whiteTurn rook).1,
      fun fallback => strategy_plays_rook fallback mate prep sq king rook⟩

end Chess.KRK
