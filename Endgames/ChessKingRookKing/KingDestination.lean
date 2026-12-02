import ChessKingRookKing.KingManeuverReply

namespace Chess.KRK

-- The classifier reads only the successor status. A fixed playable board
-- lets the kernel evaluate the geometric tests once playability is known.
private def liveBoard := startPosition (square "a1") (square "c3") (square "h8") 0 1

private theorem liveBoard_status : liveBoard.status = .playable := by decide +kernel

private theorem live_rule {w r k m} {q : Position} (h : q.status = .playable) :
    kingRule? w r k m liveBoard = kingRule? w r k m q := by simp [kingRule?, kingRuleForStatus?,liveBoard_status,h]

/-- Certify a unique best king destination by testing a proposed move and
discarding rival destinations of equal or higher priority. Alternatives
only need the move core: every legal king move passes that check. -/
def uniqueKingDestination (p : Position) (w r k d : Square) (reply : Move) : Bool :=
  let move : Move := ⟨w,d,none⟩
  (p.play move).toOption.any fun q =>
    (q.play reply).isOk && (kingRule? w r k move liveBoard).any fun best =>
      Square.all.all fun x =>
        let rival : Move := ⟨w,x,none⟩
        x == d || !((p.moveCore rival).toOption.any fun s =>
          (kingRule? w r k rival liveBoard).any fun other => other.priority ≤ best.priority && s.status == .playable)

private theorem king_no_promotion {p q : Position} {m : Move} (turn : p.turn = .white)
    (king : p.board m.source = some ⟨.white,.king⟩) (played : p.play m = .ok q) : m.promotion = none := by
  have core := Position.moveCore_of_play played
  cases promo : m.promotion with
  | none => rfl
  | some piece =>
    cases dest : (p.board m.to).any (fun pc => pc.color == .white || pc.kind == .king) <;>
      simp [Position.moveCore,king,turn,dest,promo,bind,Except.bind] at core

/-- The ordinary selector must choose the certified destination, with its
usual priority and tie-breaking order. -/
theorem uniqueKingDestination_selected {p : Position} {w r k d : Square} {reply : Move}
    (place : Placement p.board w r k) (turn : p.turn = .white)
    (verified : uniqueKingDestination p w r k d reply = true) :
    (selectKingManeuver? p).any (fun (_,m,_) => m.to == d) = true := by
  let candidate : Move := ⟨w,d,none⟩
  change (p.play candidate).toOption.any _ = true at verified
  cases played : p.play candidate with
  | error _ => simp [played,Except.toOption] at verified
  | ok q =>
    simp only [played,Except.toOption,Option.any_some,Bool.and_eq_true] at verified
    obtain ⟨canReply,verified⟩ := verified
    have live : q.status = .playable := by
      cases replyOk : q.play reply with
      | error _ => simp [replyOk,Except.isOk,Except.toBool] at canReply
      | ok next =>
        obtain ⟨valid,moves⟩ := Position.locallyConsistent_and_hasLegalMove_of_play replyOk
        simp [Position.status,show q.validate = .ok () from valid,moves]
        rfl
    cases best : kingRule? w r k ⟨w,d,none⟩ liveBoard with
    | none => simp [best] at verified
    | some rule =>
      simp only [best,Option.any_some] at verified
      rw [live_rule live] at best
      cases chosen : selectKingManeuver? p with
      | none =>
        have none := (selectKingManeuver_none_iff place turn).mp chosen _ _ played
        cases best.symm.trans none
      | some entry =>
        obtain ⟨other,m,s⟩ := entry
        obtain ⟨legal,classified,priority⟩ := selectKingManeuver_priority place turn chosen
        have le := priority _ _ _ played best
        have origin := (kingRule_guards classified).1
        have promo := king_no_promotion turn (origin ▸ place.whiteKing) legal
        have eq : (⟨w,m.to,none⟩ : Move) = m := by cases m; simp_all
        have allowed := List.all_eq_true.mp verified m.to (Square.mem_all _)
        have liveS := (kingRule_guards classified).2.2.2
        simpa [eq,Position.moveCore_of_play legal,Except.toOption,live_rule liveS,classified,le,liveS] using allowed

end Chess.KRK
