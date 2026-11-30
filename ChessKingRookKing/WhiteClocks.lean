import ChessKingRookKing.Start
import Chess.Move

namespace Chess.KRK

private theorem whiteCore {p q : Position} {w r k m} (h : Placement p.board w r k)
    (turn : p.turn = .white) (rights : p.castling = {}) (core : p.moveCore m = .ok q)
    (half full : Nat) :
    q.turn = .black ∧ q.enPassant = none ∧
    ({p with halfmove := half, fullmove := full} : Position).moveCore m =
      .ok {q with halfmove := half + 1, fullmove := full} := by
  have src : m.source = w ∨ m.source = r := by
    by_cases sw : m.source = w
    · exact .inl sw
    by_cases sr : m.source = r
    · exact .inr sr
    by_cases sk : m.source = k
    · simp [Position.moveCore, sk, h.blackKing, turn] at core; contradiction
    · simp [Position.moveCore, h.empty _ sw sr sk] at core
  have source : p.board m.source = some ⟨.white,.king⟩ ∨ p.board m.source = some ⟨.white,.rook⟩ := by
    rcases src with sw | sr
    · exact .inl (sw ▸ h.whiteKing)
    · exact .inr (sr ▸ h.whiteRook)
  have dst : p.board m.to = none := by
    by_cases dw : m.to = w
    · have occupied : p.board m.to = some ⟨.white,.king⟩ := dw ▸ h.whiteKing
      rcases source with occ | occ <;> simp [Position.moveCore, occ, turn, occupied] at core <;> contradiction
    by_cases dr : m.to = r
    · have occupied : p.board m.to = some ⟨.white,.rook⟩ := dr ▸ h.whiteRook
      rcases source with occ | occ <;> simp [Position.moveCore, occ, turn, occupied] at core <;> contradiction
    by_cases dk : m.to = k
    · have occupied : p.board m.to = some ⟨.black,.king⟩ := dk ▸ h.blackKing
      rcases source with occ | occ <;> simp [Position.moveCore, occ, turn, occupied] at core <;> contradiction
    exact h.empty _ dw dr dk
  let p' := {p with halfmove := half, fullmove := full}
  have castle : p.castleBoard m = .error "castling unavailable or obstructed" := by
    have denied (wing : CastlingSide) : p.castling.has p.turn wing = false := by
      cases wing <;> simp [turn, rights, CastlingRights.has]
    simp [Position.castleBoard, denied]
    rfl
  have kept (kind : PieceKind) :
      p'.castlingAfter m ⟨.white,kind⟩ = p.castlingAfter m ⟨.white,kind⟩ := rfl
  have coreFor (kind : PieceKind) (allowed : kind = .king ∨ kind = .rook)
      (occ : p.board m.source = some ⟨.white,kind⟩) :
      q.turn = .black ∧ q.enPassant = none ∧ p'.moveCore m =
        .ok {q with halfmove := half + 1, fullmove := full} := by
    let b := (p.board.place m.source none).place m.to (some ⟨.white,kind⟩)
    let next : Position := {p with board := b, turn := .black, enPassant := none
                                   castling := p.castlingAfter m ⟨.white,kind⟩
                                   halfmove := p.halfmove + 1}
    have src' : p'.board m.source = some ⟨.white,kind⟩ := occ
    have dst' : p'.board m.to = none := dst
    have turn' : p'.turn = .white := turn
    have castle' : p'.castleBoard m = .error "castling unavailable or obstructed" := castle
    have notPawn : (kind == .pawn) = false := by rcases allowed with rfl | rfl <;> rfl
    cases promo : m.promotion <;>
      simp [Position.moveCore, occ, src', turn, turn', dst, dst', notPawn, promo,
        bind, Except.bind, pure, Except.pure, kept] at core ⊢
    all_goals try contradiction
    by_cases castling : kind = .king ∧ fileGap m.source m.to = 2
    · simp [castling, castle] at core
    simp [castling] at core ⊢
    split at core
    · contradiction
    rename_i path
    rw [ite_eq_right path]
    change (if next.inCheck .white then _ else _) = _ at core
    split at core
    · contradiction
    rename_i safe
    cases core
    refine ⟨rfl,rfl,?_⟩
    split
    · rename_i bad
      exact False.elim (safe bad)
    · rfl
  rcases source with king | rook
  · exact coreFor .king (.inl rfl) king
  · exact coreFor .rook (.inr rfl) rook

/-- A legal White move from the starting domain has the same effect at all
valid clock settings. Both pieces move quietly, so the halfmove count increases. -/
theorem Start.whiteMove_withClocks {p q : Position} {m : Move} (start : Start p)
    (played : p.play m = .ok q) (half full : Nat) (positive : 0 < full)
    (elapsed : half ≤ 2 * (full - 1)) :
    ({p with halfmove := half, fullmove := full} : Position).play m =
      .ok {q with halfmove := half + 1, fullmove := full} := by
  obtain ⟨w,r,k,h⟩ := start.pieces
  obtain ⟨black,ep,core⟩ := whiteCore h start.whiteTurn start.noCastling
    (Position.moveCore_of_play played) half full
  refine Position.play_of_moveCore ?_ core ?_
  · exact start.consistent.withClocks start.noEnPassant half full positive (by simpa [start.whiteTurn] using elapsed)
  · apply (Position.play_preserves_localConsistency played).withClocks ep _ _ positive
    simp [black]; omega

/-- The complete White move list keeps its order under valid clock changes.
Only successor clocks change, including for tied strategy candidates. -/
theorem Start.whiteLegalMoves_withClocks {p : Position} (start : Start p)
    (half full : Nat) (positive : 0 < full) (elapsed : half ≤ 2 * (full - 1)) :
    ({p with halfmove := half, fullmove := full} : Position).legalMoves =
      p.legalMoves.map (fun (m,q) => (m, {q with halfmove := half + 1, fullmove := full})) := by
  let p' := {p with halfmove := half, fullmove := full}
  have start' : Start p' := ⟨start.whiteTurn, start.noCastling, start.noEnPassant,
    start.consistent.withClocks start.noEnPassant _ _ positive (by simpa [start.whiteTurn] using elapsed),
    start.pieces⟩
  rw [Position.legalMoves_eq_filterMap start'.consistent, Position.legalMoves_eq_filterMap start.consistent,
    List.map_filterMap]
  congr 1
  funext m
  cases original : p.play m with
  | ok q => rw [start.whiteMove_withClocks original half full positive elapsed]; rfl
  | error msg =>
    cases changed : p'.play m with
    | error err => rfl
    | ok q =>
      obtain ⟨pos,bound⟩ := start.consistent.clockBounds
      have back := start'.whiteMove_withClocks changed p.halfmove p.fullmove pos (by simpa [start.whiteTurn] using bound)
      change p.play m = _ at back
      rw [original] at back
      contradiction

end Chess.KRK
