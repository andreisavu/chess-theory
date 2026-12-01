import ChessKingRookKing.Conversion

namespace Chess.KPK

/-- White advances straight from rank seven to rank eight on this file. -/
def rookPromotion (file : Fin 8) : Move := ⟨⟨file,6⟩,⟨file,7⟩,some .rook⟩

/-- Exactly two kings and White's pawn on the indicated squares. -/
structure Placement (b : Board) (w pawn k : Square) : Prop where
  /-- White king square. -/
  whiteKing : b w = some ⟨.white,.king⟩
  /-- White pawn square. -/
  whitePawn : b pawn = some ⟨.white,.pawn⟩
  /-- Black king square. -/
  blackKing : b k = some ⟨.black,.king⟩
  /-- All other squares are empty. -/
  empty : ∀ s, s ≠ w → s ≠ pawn → s ≠ k → b s = none

/-- Promote on the chosen file when its seventh rank holds a white pawn.
After conversion, use the verified KRK strategy. -/
def choose (file : Fin 8) (fallback : Position → Move) (p : Position) : Move :=
  if p.board ⟨file,6⟩ = some ⟨.white,.pawn⟩ then rookPromotion file else KRK.strategy fallback p

private theorem agrees (file : Fin 8) (fallback : Position → Move) (p : Position) (s : KRK.Start p) :
    choose file fallback p = KRK.strategy fallback p := by
  obtain ⟨w,r,k,h⟩ := s.pieces
  have absent : p.board ⟨file,6⟩ ≠ some ⟨.white,.pawn⟩ := by
    by_cases a : (⟨file,6⟩ : Square) = w
    · simp [a,h.whiteKing]
    by_cases b : (⟨file,6⟩ : Square) = r
    · simp [b,h.whiteRook]
    by_cases c : (⟨file,6⟩ : Square) = k
    · simp [c,h.blackKing]
    simp [h.empty _ a b c]
  simp [choose,absent]

private theorem transition {p q : Position} {file : Fin 8} {w k : Square}
    (h : Placement p.board w ⟨file,6⟩ k) (turn : p.turn = .white) (rights : p.castling = {})
    (free : p.board ⟨file,7⟩ = none) (played : p.play (rookPromotion file) = .ok q) :
    KRK.Placement q.board w ⟨file,7⟩ k ∧ q.turn = .black ∧ q.castling = {} := by
  have core := Position.moveCore_of_play played
  have kept : p.castlingAfter (rookPromotion file) ⟨.white,.pawn⟩ = {} := by
    simp [Position.castlingAfter,rights,List.foldl_cons,CastlingRights.clear]
  simp [rookPromotion] at kept
  have advance (f : Fin 8) : pawnAdvance .white ⟨f,6⟩ ⟨f,7⟩ = some 1 := by revert f; decide +kernel
  simp [Position.moveCore,rookPromotion,h.whitePawn,turn,free,kept,Piece.attacksOnEmptyBoard,
    fileGap,advance,Color.forward,Color.opponent,Color.homeRank,bind,Except.bind,pure,Except.pure] at core
  split at core <;> try contradiction
  cases core
  refine ⟨⟨?_,Board.place_same ..,?_,?_⟩,rfl,rfl⟩
  · have src := h.whitePawn
    have wk := h.whiteKing
    simp only [Board.place]; split <;> grind
  · have src := h.whitePawn
    have bk := h.blackKing
    simp only [Board.place]; split <;> grind
  · intro s sw sd sk
    by_cases src : s = ⟨file,6⟩ <;> simp [Board.place,sd,src,h.empty,sw,sk]

/-- A legal rook promotion wins immediately if it mates, or by conversion
if Black has a legal move and cannot capture the new rook. -/
theorem forcesMate_of_rookPromotion {p q : Position} {file : Fin 8} {w k : Square}
    (h : Placement p.board w ⟨file,6⟩ k) (turn : p.turn = .white) (rights : p.castling = {})
    (free : p.board ⟨file,7⟩ = none) (played : p.play (rookPromotion file) = .ok q)
    (ending : q.status = .checkmate .white ∨
      q.status = .playable ∧ (q.play ⟨k,⟨file,7⟩,none⟩).isOk = false)
    (fallback : Position → Move) : ForcesMate .white (choose file fallback) p := by
  apply ForcesMate.attack turn (by simpa [choose,h.whitePawn] using played)
  rcases ending with mate | ⟨live,safe⟩
  · exact .mate mate
  · obtain ⟨post,black,noRights⟩ := transition h turn rights free played
    exact post.forcesMate_afterConversion black noRights live safe fallback (agrees file fallback)

end Chess.KPK
