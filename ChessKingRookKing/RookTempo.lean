import ChessKingRookKing.CornerFinish

namespace Chess.KRK

private def safeRook (w r k : Square) :=
  !(Piece.mk .black .king).attacksOnEmptyBoard k r || (Piece.mk .white .king).attacksOnEmptyBoard w r

private def flight (w r k t : Square) :=
  (Piece.mk .black .king).attacksOnEmptyBoard k t && admissible w r t

/-- Verify a waiting rook slide, Black's sole reply, and the final rook
check. Each potential flight is checked on its three piece coordinates. -/
def rookTempo (p : Position) (w r k d t s : Square) : Bool :=
  safeRook w d k && safeRook w s t &&
    (Square.all.all fun x => !flight w d k x || x == t) &&
    !(Square.all.any fun x => flight w s t x) &&
    (p.play ⟨r,d,none⟩).toOption.any fun q =>
      (q.play ⟨k,t,none⟩).toOption.any fun next =>
        (next.play ⟨d,s,none⟩).toOption.any fun last => last.inCheck .black

/-- A verified rook tempo is a legal preparation for the complete strategy. -/
theorem rookTempo_prepares {p : Position} {w r k d t s : Square} (place : Placement p.board w r k)
    (turn : p.turn = .white) (rights : p.castling = {}) (verified : rookTempo p w r k d t s = true) :
    ∃ q, p.play ⟨r,d,none⟩ = .ok q ∧ readyToMate q = true := by
  simp only [rookTempo,safeRook,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true'] at verified
  obtain ⟨⟨⟨⟨firstSafe,lastSafe⟩,only⟩,stuck⟩,line⟩ := verified
  have anyPlay {p : Position} {m : Move} {test : Position → Bool} :
      (p.play m).toOption.any test = true ↔ ∃ q, p.play m = .ok q ∧ test q = true := by
    cases p.play m <;> simp [Except.toOption,Option.any]
  obtain ⟨q,first,second⟩ := anyPlay.mp line
  obtain ⟨next,reply,third⟩ := anyPlay.mp second
  obtain ⟨last,finish,checked⟩ := anyPlay.mp third
  obtain ⟨post,black,noRights⟩ := place.after_whiteRook turn rights rfl first
  have denied (wing : CastlingSide) : q.castling.has .black wing = false := by
    cases wing <;> simp [noRights,CastlingRights.has]
  have noCapture := post.no_rook_capture black denied firstSafe
  obtain ⟨start,kept⟩ := post.start_after_safe_reply black noRights noCapture reply
  obtain ⟨final,blackLast,rightsLast⟩ := kept.after_whiteRook start.whiteTurn start.noCastling rfl finish
  have mate := final.mate_of_no_flight blackLast rightsLast (Position.play_preserves_localConsistency finish)
    lastSafe stuck checked
  have valid := Position.locallyConsistent_and_hasLegalMove_of_play reply
  refine ⟨q,first,readyToMate_iff.mpr ⟨black,?_,?_⟩⟩
  · simp [Position.status,show q.validate = .ok () from valid.1,valid.2]
    rfl
  · intro other z legal
    obtain ⟨zstart,zplace⟩ := post.start_after_safe_reply black noRights noCapture legal
    have ok := ((start_iff_admissible zplace zstart.whiteTurn zstart.noCastling zstart.noEnPassant).mp zstart).1
    have trans := Position.loneKing_step (fun _ _ occ side => post.onlyBlack occ (side.trans black))
      (black ▸ denied) legal
    have dest := List.all_eq_true.mp only other.to (Square.mem_all _)
    have reaches : flight w d k other.to = true := by simp [flight,black ▸ trans.step,ok]
    have dst : other.to = t := by simpa [reaches] using dest
    have src := trans.origin
    have promo := trans.noPromotion
    have eq : other = ⟨k,t,none⟩ := by cases other; simp_all
    rw [eq,reply] at legal
    cases legal
    cases found : immediateMate? next with
    | some entry => exact ⟨entry.1,entry.2,rfl⟩
    | none => exact False.elim ((immediateMate_none_iff start.whiteTurn).mp found _ _ finish mate)

end Chess.KRK
