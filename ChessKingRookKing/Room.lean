import Chess.Basic

/-! The rectangle cut off by a rook's rank and file. The half-perimeter measure is
from Section 3 of [Marić, Janičić and Maliković (2015)](https://poincare.matf.bg.ac.rs/~janicic/papers/2015-cade-krk.pdf). -/
namespace Chess.KRK

/-- Width or height of the rectangle on the side of the rook containing the king.
Used only for a king strictly off that boundary. -/
private def span (rook king : Fin 8) : Nat :=
  if king < rook then rook.val else 7 - rook.val

/-- Half the perimeter of the confined rectangle, in squares. As in the Bratko-style
KRK strategy, an aligned rook and king receive 15, above any strict rectangle. -/
def room (rook king : Square) : Nat :=
  if rook.file = king.file ∨ rook.rank = king.rank then 15
  else span rook.file king.file + span rook.rank king.rank

/-- A strict room decrease cannot end with the rook aligned with the king:
alignment has the sentinel score, above every open rectangle. -/
theorem off_lines_of_room_lt {src dst king : Square} (smaller : room dst king < room src king) :
    king.file ≠ dst.file ∧ king.rank ≠ dst.rank := by
  have bound : room src king ≤ 15 := by
    unfold room span
    repeat' first | omega | split
  unfold room at smaller bound
  split at smaller
  · omega
  · rename_i off
    exact ⟨fun e => off (.inl e.symm), fun e => off (.inr e.symm)⟩

/-- Both squares are strictly on the same side of a coordinate line. -/
def SameSide (wall a b : Fin 8) : Prop :=
  (a < wall ∧ b < wall) ∨ (wall < a ∧ wall < b)

/-- Both king squares lie strictly on the same side of each of the two rook lines. -/
def SameRoom (rook a b : Square) : Prop :=
  SameSide rook.file a.file b.file ∧ SameSide rook.rank a.rank b.rank

private def strictlyBetween (a b c : Fin 8) : Prop :=
  (a < b ∧ b < c) ∨ (c < b ∧ b < a)

/-- The rook advances one boundary toward the king without reaching or passing it.
The perpendicular boundary is fixed, with the king strictly to one side. -/
def InwardSlide (src dst king : Square) : Prop :=
  (src.file = dst.file ∧ dst.file ≠ king.file ∧ strictlyBetween src.rank dst.rank king.rank) ∨
  (src.rank = dst.rank ∧ dst.rank ≠ king.rank ∧ strictlyBetween src.file dst.file king.file)

instance (src dst king : Square) : Decidable (InwardSlide src dst king) := by
  unfold InwardSlide strictlyBetween
  infer_instance

/-- A reply inside the same rectangle leaves its width and height unchanged. -/
theorem room_eq_of_sameRoom {rook a b : Square} (inside : SameRoom rook a b) :
    room rook b = room rook a := by
  obtain ⟨fileSide, rankSide⟩ := inside
  unfold SameSide at fileSide rankSide
  unfold room span
  rcases fileSide with left | right <;> rcases rankSide with below | above <;>
    (repeat' first | omega | split)

/-- Staying in the same open rectangle after an inward slide gives a strict room decrease,
irrespective of which square the king chooses inside that rectangle. -/
theorem room_lt_of_inwardSlide {src dst king reply : Square}
    (slide : InwardSlide src dst king) (inside : SameRoom dst king reply) :
    room dst reply < room src king := by
  rw [room_eq_of_sameRoom inside]
  unfold InwardSlide strictlyBetween at slide
  unfold room span
  rcases slide with ⟨fixed, _, between⟩ | ⟨fixed, _, between⟩ <;>
    rw [fixed] <;> (repeat' first | omega | split)

end Chess.KRK
