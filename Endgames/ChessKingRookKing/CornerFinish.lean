import ChessKingRookKing.SmallRoom
import ChessKingRookKing.MateClocks

namespace Chess.KRK

/-- With Black in check and unable to capture the rook, mate follows if
no adjacent king destination gives an admissible White-to-move placement. -/
theorem Placement.mate_of_no_flight {p : Position} {w r k : Square} (place : Placement p.board w r k)
    (black : p.turn = .black) (rights : p.castling = {}) (valid : p.LocallyConsistent)
    (safe : (Piece.mk .black .king).attacksOnEmptyBoard k r = false ∨
      (Piece.mk .white .king).attacksOnEmptyBoard w r = true)
    (stuck : (Square.all.any fun x => (Piece.mk .black .king).attacksOnEmptyBoard k x &&
      admissible w r x) = false) (checked : p.inCheck .black = true) :
    p.status = .checkmate .white := by
  have denied (wing : CastlingSide) : p.castling.has .black wing = false := by
    cases wing <;> simp [rights,CastlingRights.has]
  have noCapture := place.no_rook_capture black denied safe
  have none : p.hasLegalMove = false := by
    cases available : p.hasLegalMove with
    | false => rfl
    | true =>
      obtain ⟨m,next,played⟩ := Position.exists_play_of_hasLegalMove available
      obtain ⟨start,kept⟩ := place.start_after_safe_reply black rights noCapture played
      have ok := ((start_iff_admissible kept start.whiteTurn start.noCastling start.noEnPassant).mp start).1
      have step := Position.loneKing_step (fun _ _ occ side => place.onlyBlack occ (side.trans black))
        (black ▸ denied) played
      have absent := List.any_eq_false.mp stuck m.to (Square.mem_all m.to)
      simp [black ▸ step.step,ok] at absent
  simp [Position.status,show p.validate = .ok () from valid,none,black,checked,Color.opponent]
  rfl

/-- Check a three-ply corner finish. The proposed defender move is legal,
the rook confines Black to a room with at most one flight, and after the
rook gives check no legal capture or flight remains. -/
def cornerFinish (p : Position) (w r k d t s : Square) : Bool :=
  room r k ≤ 3 && rookDivides d r k && !decide (rookExposed .black d r k) &&
  (!(Piece.mk .black .king).attacksOnEmptyBoard t s || (Piece.mk .white .king).attacksOnEmptyBoard d s) &&
  !(Square.all.any fun x => (Piece.mk .black .king).attacksOnEmptyBoard t x && admissible d s x) &&
  (p.play ⟨w,d,none⟩).toOption.any fun q =>
    (q.play ⟨k,t,none⟩).toOption.any fun next =>
      (next.play ⟨r,s,none⟩).toOption.any fun last => last.inCheck .black

private theorem any_play {p : Position} {m : Move} {test : Position → Bool} :
    (p.play m).toOption.any test = true ↔ ∃ q, p.play m = .ok q ∧ test q = true := by
  cases played : p.play m <;> simp [Except.toOption,Option.any]

/-- The first king move of a checked finish gives White mate in one after
every Black reply. -/
theorem cornerFinish_prepares {p : Position} {w r k d t s : Square} (place : Placement p.board w r k)
    (turn : p.turn = .white) (rights : p.castling = {}) (verified : cornerFinish p w r k d t s = true) :
    ∃ q, p.play ⟨w,d,none⟩ = .ok q ∧ readyToMate q = true := by
  simp only [cornerFinish,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',decide_eq_true_eq,
    decide_eq_false_iff_not] at verified
  obtain ⟨⟨⟨⟨⟨small,divides⟩,safe⟩,rookSafe⟩,stuck⟩,line⟩ := verified
  obtain ⟨q,first,second⟩ := any_play.mp line
  obtain ⟨next,reply,third⟩ := any_play.mp second
  obtain ⟨last,finish,checked⟩ := any_play.mp third
  obtain ⟨post,black,noRights⟩ := place.after_whiteKing turn rights rfl first
  obtain ⟨start,kept⟩ := post.start_after_nonExposed_reply black noRights safe reply
  obtain ⟨final,blackLast,rightsLast⟩ := kept.after_whiteRook start.whiteTurn start.noCastling rfl finish
  have mate := final.mate_of_no_flight blackLast rightsLast (Position.play_preserves_localConsistency finish)
    rookSafe stuck checked
  have off : ¬(r.file = k.file ∨ r.rank = k.rank) := by intro aligned; simp [room,aligned] at small
  have inside {m z} (played : q.play m = .ok z) := post.sameRoom_after_dividing_reply black noRights divides safe
    (fun eq => off (.inl eq.symm)) (fun eq => off (.inr eq.symm)) played
  have trans {m z} (played : q.play m = .ok z) := Position.loneKing_step
    (fun _ _ occ side => post.onlyBlack occ (side.trans black))
    (fun wing => by cases wing <;> simp [black,noRights,CastlingRights.has]) played
  have distinct {m z} (played : q.play m = .ok z) : m.to ≠ k := by
    intro eq
    have step := (trans played).step
    simp [eq,Piece.attacksOnEmptyBoard,fileGap,rankGap] at step
  have valid := Position.locallyConsistent_and_hasLegalMove_of_play reply
  refine ⟨q,first,readyToMate_iff.mpr ⟨black,?_,?_⟩⟩
  · simp [Position.status,show q.validate = .ok () from valid.1,valid.2]
    rfl
  · intro other z legal
    have dst := smallRoom_destination_unique small (inside legal) (inside reply) (distinct legal) (distinct reply)
    have origin := (trans legal).origin
    have promo := (trans legal).noPromotion
    have eq : other = ⟨k,t,none⟩ := by cases other; simp_all
    rw [eq,reply] at legal
    cases legal
    cases found : immediateMate? next with
    | some entry => exact ⟨entry.1,entry.2,rfl⟩
    | none => exact False.elim ((immediateMate_none_iff start.whiteTurn).mp found _ _ finish mate)

end Chess.KRK
