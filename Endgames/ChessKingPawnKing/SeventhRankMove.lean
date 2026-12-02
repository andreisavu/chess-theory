import ChessKingPawnKing.PromotionClocks

namespace Chess.KPK

/-- Successor of the b7 pawn promoting on b8 to the given piece. -/
def promotionResult (p : Position) (kind : PromotionPiece) : Position :=
  { p with board := (p.board.place (square "b7") none).place (square "b8") (some ⟨.white,kind.kind⟩)
           turn := .black, castling := {}, enPassant := none, halfmove := 0 }

/-- With no enemy capturable material, any successful b7 pawn move is an ordinary promotion. -/
theorem pawnCore {p q : Position} {m : Move} (turn : p.turn = .white)
    (src : m.source = square "b7") (pawn : p.board (square "b7") = some ⟨.white,.pawn⟩)
    (rights : p.castling = {}) (ep : p.enPassant = none)
    (targets : ∀ pc, p.board m.to = some pc → pc.color = .white ∨ pc.kind = .king)
    (played : p.play m = .ok q) :
    ∃ kind, m = ⟨square "b7",square "b8",some kind⟩ ∧
      p.board (square "b8") = none ∧ q = promotionResult p kind := by
  have core := Position.moveCore_of_play played
  obtain ⟨s,d,prom⟩ := m
  change s = square "b7" at src
  subst s
  have empty : p.board d = none := by
    cases dst : p.board d with
    | none => rfl
    | some pc =>
      rcases targets pc dst with own | king <;>
        simp [Position.moveCore, *,
          bind,Except.bind,throw,throwThe,MonadExceptOf.throw] at core
  have advance : ∀ d : Square, d ≠ square "b8" → pawnAdvance .white (square "b7") d = none := by
    intro d; rcases d with ⟨x,y⟩; revert x y; decide +kernel
  have dest : d = square "b8" := by
    apply Classical.byContradiction
    intro bad
    have no := advance d bad
    cases prom <;> cases rank : (d.rank == Color.white.opponent.homeRank) <;>
      cases diag : (Piece.mk .white .pawn).attacksOnEmptyBoard (square "b7") d <;>
      simp [Position.moveCore,pawn,turn,empty,rank,diag,ep,no,bind,Except.bind,pure,Except.pure,
        throw,throwThe,MonadExceptOf.throw] at core
  subst d
  have straight : pawnAdvance .white (square "b7") (square "b8") = some 1 := by decide
  have noDiag : (Piece.mk .white .pawn).attacksOnEmptyBoard (square "b7") (square "b8") = false := by decide
  have rank : (square "b8").rank = 7 := rfl
  cases prom with
  | none => simp [Position.moveCore,pawn,turn,empty,Color.opponent,Color.homeRank,rank,bind,Except.bind,
      throw,throwThe,MonadExceptOf.throw] at core
  | some kind =>
    refine ⟨kind,rfl,empty,?_⟩
    have kept : p.castlingAfter ⟨square "b7",square "b8",some kind⟩ ⟨.white,.pawn⟩ = {} := by
      simp [Position.castlingAfter,rights,List.foldl_cons,CastlingRights.clear]
    simp [Position.moveCore,pawn,turn,empty,Color.opponent,Color.homeRank,rank,straight,noDiag,kept,
      bind,Except.bind,pure,Except.pure] at core
    split at core <;> first | contradiction | exact (Except.ok.inj core).symm

/-- Transfer a legal promotion once the move and successor have been classified. -/
theorem promotionPlay {p t : Position} {kind : PromotionPiece}
    (same : SameState p t) (valid : t.LocallyConsistent)
    (next : (promotionResult p kind).LocallyConsistent)
    (turn : p.turn = .white) (rights : p.castling = {})
    (pawn : p.board (square "b7") = some ⟨.white,.pawn⟩) (empty : p.board (square "b8") = none) :
    t.play ⟨square "b7",square "b8",some kind⟩ = .ok (promotionResult t kind) := by
  have eq : SameState (promotionResult p kind) (promotionResult t kind) := by
    simp [SameState,promotionResult,same.1]
  have good := eq.valid next rfl valid.clockBounds.1 (Nat.zero_le _)
  have safe := good.previousMover_not_inCheck
  apply Position.play_of_moveCore valid _ good
  have kept : t.castlingAfter ⟨square "b7",square "b8",some kind⟩ ⟨.white,.pawn⟩ = {} := by
    simp [Position.castlingAfter,← same.2.2.1,rights,List.foldl_cons,CastlingRights.clear]
  have rank : (square "b8").rank = 7 := rfl
  have straight : pawnAdvance .white (square "b7") (square "b8") = some 1 := by decide
  have noDiag : (Piece.mk .white .pawn).attacksOnEmptyBoard (square "b7") (square "b8") = false := by decide
  simp [Position.moveCore,same.1 ▸ pawn,same.2.1 ▸ turn,same.1 ▸ empty,Color.opponent,
    Color.homeRank,rank,straight,noDiag,kept,bind,Except.bind,pure,Except.pure]
  change (if (promotionResult t kind).inCheck .white then Except.error _ else _) = _
  rw [show (promotionResult t kind).inCheck .white = false from safe]
  rfl

end Chess.KPK
