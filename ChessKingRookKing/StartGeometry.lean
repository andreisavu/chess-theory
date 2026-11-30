import ChessKingRookKing.Start
import Chess.RookLine

namespace Chess.KRK

/-- Geometry of a legal White-to-move KRK placement. Only the white king
can block a rook line to Black, and only in its strict interior. -/
def admissible (w r k : Square) : Bool :=
  w != r && w != k && r != k && !(Piece.mk .white .king).attacksOnEmptyBoard w k &&
    ((r.file != k.file && r.rank != k.rank) || (r.between k).contains w)

/-- Realize a triple with explicit clocks and the strategy's ordinary metadata. -/
def startPosition (w r k : Square) (halfmove fullmove : Nat) : Position where
  board s := if s = w then some ⟨.white, .king⟩ else if s = r then some ⟨.white, .rook⟩
    else if s = k then some ⟨.black, .king⟩ else none
  halfmove := halfmove
  fullmove := fullmove

private theorem rook_clear_iff {b w r k} (h : Placement b w r k) :
    b.attacksFrom r k = false ↔ (r.file ≠ k.file ∧ r.rank ≠ k.rank) ∨ w ∈ r.between k := by
  have rk : r ≠ k := by rintro rfl; simpa [h.whiteRook] using h.blackKing
  constructor
  · intro quiet
    by_cases inside : w ∈ r.between k
    · exact .inr inside
    left
    have off (line : RookLine) : line.coord r ≠ line.coord k := by
      intro aligned
      have hit := b.rook_attacks_on_segment .white line r k rk aligned h.whiteRook (by
        intro s mem
        obtain ⟨_,sr,sk⟩ := line.segment_interior r k aligned s mem
        exact h.empty s (fun e => inside (e ▸ mem)) sr sk)
      simp [quiet] at hit
    exact ⟨off .file, off .rank⟩
  · rintro (⟨file,rank⟩ | inside)
    · simp [Board.attacksFrom, h.whiteRook, Piece.attacksOnEmptyBoard, fileGap, rankGap]
      omega
    · have blocked : (r.between k).any (fun s => (b s).isSome) = true :=
        List.any_eq_true.mpr ⟨w, inside, by simp [h.whiteKing]⟩
      simp [Board.attacksFrom, h.whiteRook, Board.hasUnobstructedLine, blocked, PieceKind.isSlider]

/-- On an exact placement the coordinate test and the clock bounds suffice. -/
theorem start_iff_admissible {p : Position} {w r k} (h : Placement p.board w r k)
    (turn : p.turn = .white) (rights : p.castling = {}) (ep : p.enPassant = none) :
    Start p ↔ admissible w r k = true ∧ 0 < p.fullmove ∧ p.halfmove ≤ 2 * (p.fullmove - 1) := by
  have wr : w ≠ r := by rintro rfl; simpa [h.whiteKing] using h.whiteRook
  have wk : w ≠ k := by rintro rfl; simpa [h.whiteKing] using h.blackKing
  have rk : r ≠ k := by rintro rfl; simpa [h.whiteRook] using h.blackKing
  rw [start_iff_of_placement h turn rights ep, rook_clear_iff h]
  simp [admissible, wr, wk, rk, Board.attacksFrom, h.whiteKing, PieceKind.isSlider, and_assoc,
    and_comm]

/-- An admissible triple realizes its specified pieces at any clock values. -/
theorem placement_startPosition {w r k} (ok : admissible w r k = true) (half full : Nat) :
    Placement (startPosition w r k half full).board w r k := by
  have distinct : w ≠ r ∧ w ≠ k ∧ r ≠ k := by
    simp only [admissible, Bool.and_eq_true, bne_iff_ne] at ok
    exact ⟨ok.1.1.1.1,ok.1.1.1.2,ok.1.1.2⟩
  refine ⟨?_,?_,?_,?_⟩
  · simp [startPosition]
  · simp [startPosition, distinct.1.symm]
  · simp [startPosition, distinct.2.1.symm, distinct.2.2.symm]
  · intro s sw sr sk
    simp [startPosition, sw, sr, sk]

/-- Every admitted board has a coordinate representation, and every admissible
triple with legal clocks realizes an admitted board. -/
theorem start_iff_coordinates (p : Position) : Start p ↔ ∃ w r k, admissible w r k = true ∧
    0 < p.fullmove ∧ p.halfmove ≤ 2 * (p.fullmove - 1) ∧
    p = startPosition w r k p.halfmove p.fullmove := by
  constructor
  · intro start
    obtain ⟨w,r,k,h⟩ := start.pieces
    obtain ⟨ok,pos,elapsed⟩ := (start_iff_admissible h start.whiteTurn start.noCastling start.noEnPassant).mp start
    refine ⟨w,r,k,ok,pos,elapsed,?_⟩
    have board : p.board = (startPosition w r k p.halfmove p.fullmove).board := by
      funext s
      by_cases sw : s = w <;> by_cases sr : s = r <;> by_cases sk : s = k <;>
        simp_all [startPosition, h.whiteKing, h.whiteRook, h.blackKing, h.empty]
    obtain ⟨turn,rights,ep,_,_⟩ := start
    cases p
    simp_all [startPosition]
  · rintro ⟨w,r,k,ok,pos,elapsed,eq⟩
    have h := placement_startPosition ok p.halfmove p.fullmove
    exact eq ▸ (start_iff_admissible h rfl rfl rfl).mpr ⟨ok,pos,elapsed⟩

end Chess.KRK
