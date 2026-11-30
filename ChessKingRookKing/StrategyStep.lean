import ChessKingRookKing.KingManeuverReply
import ChessKingRookKing.Coverage

namespace Chess.KRK

private theorem prepared_survival {p q : Position} {w r k m} (h : Placement p.board w r k)
    (start : Start p) (found : prepareMate? p = some (m,q)) :
    p.play m = .ok q ∧ q.status = .playable ∧ ∀ reply next, q.play reply = .ok next → Start next := by
  simp only [prepareMate?,start.whiteTurn,↓reduceIte] at found
  have played := Position.mem_legalMoves_iff.mp (List.mem_of_find?_eq_some found)
  have ready := List.find?_some (p := fun entry : Move × Position => readyToMate entry.2) found
  obtain ⟨black,_,rights,w',r',post⟩ := h.after_whiteMove start.whiteTurn start.noCastling played
  have safe : (q.play ⟨k,r',none⟩).isOk = false := by
    cases taken : q.play ⟨k,r',none⟩ with
    | error => rfl
    | ok next => simp [post.not_readyToMate_of_rookCapture black rights taken rfl] at ready
  exact ⟨played,(readyToMate_iff.mp ready).2.1,fun _ _ reply =>
    (post.start_after_safe_reply black rights safe reply).1⟩

/-- The chosen move mates immediately or leaves a playable Black turn from
which every legal reply returns to the starting domain with all three pieces. -/
theorem Start.strategyRound {p : Position} (start : Start p) :
    ∃ m q, p.play m = .ok q ∧ (∀ fallback, strategy fallback p = m) ∧
      (q.status = .checkmate .white ∨ (q.turn = .black ∧ q.status = .playable ∧
        ∀ reply next, q.play reply = .ok next → Start next)) := by
  have covered := Start.hasStrategyMove p start
  obtain ⟨w,r,k,h⟩ := start.pieces
  have ongoing {m q} (played : p.play m = .ok q) (live : q.status = .playable)
      (all : ∀ reply next, q.play reply = .ok next → Start next)
      (chosen : ∀ fallback, strategy fallback p = m) :
      p.play m = .ok q ∧ (∀ fallback, strategy fallback p = m) ∧
        (q.status = .checkmate .white ∨ q.turn = .black ∧ q.status = .playable ∧
          ∀ reply next, q.play reply = .ok next → Start next) :=
    ⟨played,chosen,.inr ⟨(h.after_whiteMove start.whiteTurn start.noCastling played).1,live,all⟩⟩
  cases mate : immediateMate? p
  case some entry =>
    obtain ⟨_,played,ending⟩ := immediateMate_sound mate
    exact ⟨_,_,played,fun _ => by
      simp [strategy,kingManeuverFirst,squeezeFirst,mateInTwoFirst,mateFirst,mate],.inl ending⟩
  cases prep : prepareMate? p
  case some entry =>
    obtain ⟨played,live,all⟩ := prepared_survival h start prep
    exact ⟨_,_,ongoing played live all fun _ => by
      simp [strategy,kingManeuverFirst,squeezeFirst,mateInTwoFirst,mateFirst,mate,prep]⟩
  cases squeeze : selectSqueeze? p
  case some entry =>
    obtain ⟨played,black,live,all⟩ := selectSqueeze_progress h start.whiteTurn start.noCastling squeeze
    refine ⟨_,_,ongoing played live ?_ fun _ => by
      simp [strategy,kingManeuverFirst,squeezeFirst,mateInTwoFirst,mateFirst,mate,prep,squeeze]⟩
    intro reply next accepted
    have result := all reply next accepted
    obtain ⟨_,_,rights,w',r',post⟩ := h.after_whiteMove start.whiteTurn start.noCastling played
    have step := Position.loneKing_step (fun _ _ occ side => post.onlyBlack occ (side.trans black))
      (fun wing => by cases wing <;> simp [black,rights,CastlingRights.has]) accepted
    exact ⟨result.whiteTurn,result.noCastling,step.noEnPassant,result.consistent,⟨_,_,_,result.placement⟩⟩
  cases king : selectKingManeuver? p
  case some entry =>
    obtain ⟨played,live,all⟩ := selectKingManeuver_survival h start.whiteTurn start.noCastling king
    exact ⟨_,_,ongoing played live (fun _ _ reply => (all _ _ reply).1) fun _ => by
      simp [strategy,kingManeuverFirst,squeezeFirst,mateInTwoFirst,mateFirst,mate,prep,squeeze,king]⟩
  cases rook : selectRookManeuver? p
  case some entry =>
    obtain ⟨played,live,all⟩ := selectRookManeuver_survival h start.whiteTurn start.noCastling rook
    exact ⟨_,_,ongoing played live (fun _ _ reply => (all _ _ reply).1) fun fallback =>
      strategy_plays_rook fallback mate prep squeeze king rook⟩
  case none => simp [KRK.hasStrategyMove,mate,prep,squeeze,king,rook] at covered

/-- On every admitted board the strategy itself supplies a legal move, for
every possible fallback. The same move and successor witness all fallbacks. -/
theorem Start.strategyStep {p : Position} (start : Start p) :
    ∃ m q, p.play m = .ok q ∧ ∀ fallback, strategy fallback p = m := by
  obtain ⟨m,q,played,chosen,_⟩ := start.strategyRound
  exact ⟨m,q,played,chosen⟩

end Chess.KRK
