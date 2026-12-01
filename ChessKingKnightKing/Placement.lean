import Chess.Move

namespace Chess.KNK

/-- The knight is optional so the same placement describes its capture. -/
def board (side : Color) (a b : Square) (n : Option Square) : Board := fun s =>
  if s = a then some ⟨side,.king⟩ else if s = b then some ⟨side.opponent,.king⟩
  else if n = some s then some ⟨side,.knight⟩ else none

/-- The knight belongs to either color. All occupied squares are distinct. -/
structure Material (p : Position) (side : Color) : Prop where
  /-- No castling in this pawnless ending. -/
  rights : p.castling = {}
  /-- Locations of the kings and the surviving knight, if present. -/
  placement : ∃ a b n, a ≠ b ∧ n ≠ some a ∧ n ≠ some b ∧ p.board = board side a b n

set_option maxHeartbeats 1800000 in
private theorem transition {p q : Position} {m : Move} {pc : Piece}
    (played : p.play m = .ok q) (source : p.board m.source = some pc)
    (kind : pc.kind = .king ∨ pc.kind = .knight) (rights : p.castling = {}) :
    q.board = (p.board.place m.source none).place m.to (some pc) ∧ q.castling = {} := by
  have core := Position.moveCore_of_play played
  have noCastle : p.castleBoard m = .error "castling unavailable or obstructed" := by
    have off (wing) : p.castling.has p.turn wing = false := by
      cases t : p.turn <;> cases wing <;> simp [rights,CastlingRights.has]
    simp [Position.castleBoard, off]
    rfl
  rcases pc with ⟨c,kind'⟩
  rcases kind with h | h <;> cases h <;> cases c <;> cases promo : m.promotion <;>
    cases turn : p.turn <;> by_cases wide : fileGap m.source m.to = 2 <;>
    simp +decide [Position.moveCore, source, promo, turn, wide, noCastle, PieceKind.isSlider, Position.castlingAfter, rights,
      List.foldl_cons, CastlingRights.clear, bind, Except.bind, pure, Except.pure] at core <;>
    repeat' first | contradiction | split at core
  all_goals first | contradiction | cases core; exact ⟨rfl,rfl⟩

/-- Legal board moves preserve this material class, including a king taking the knight. -/
theorem Material.afterPlay {p q side m} (h : Material p side) (played : p.play m = .ok q) :
    Material q side := by
  obtain ⟨a,b,n,ab,na,nb,layout⟩ := h.placement
  have destA := Position.play_target_ne_king (c := side) played
  have destB := Position.play_target_ne_king (c := side.opponent) played
  have da : m.to ≠ a := by rintro eq; simp [eq,layout,board] at destA
  have db : m.to ≠ b := by rintro eq; simp [eq,layout,board,ab.symm] at destB
  by_cases sa : m.source = a
  · have src : p.board m.source = some ⟨side,.king⟩ := by simp [sa,layout,board]
    obtain ⟨post,rights⟩ := transition played src (.inl rfl) h.rights
    refine ⟨rights,m.to,b,if n = some m.to then none else n,db,?_,?_,?_⟩
    · split <;> simp_all
    · split <;> simp_all
    · funext s; rw [post,layout]; simp only [board,Board.place]; grind
  by_cases sb : m.source = b
  · have src : p.board m.source = some ⟨side.opponent,.king⟩ := by simp [sb,layout,board,ab.symm]
    obtain ⟨post,rights⟩ := transition played src (.inl rfl) h.rights
    refine ⟨rights,a,m.to,if n = some m.to then none else n,da.symm,?_,?_,?_⟩
    · split <;> simp_all
    · split <;> simp_all
    · funext s; rw [post,layout]; simp only [board,Board.place]; grind
  by_cases sn : n = some m.source
  · have src : p.board m.source = some ⟨side,.knight⟩ := by simp [layout,board,sa,sb,sn]
    obtain ⟨post,rights⟩ := transition played src (.inr rfl) h.rights
    refine ⟨rights,a,b,some m.to,ab,by simpa,by simpa,?_⟩
    funext s; rw [post,layout]; simp only [board,Board.place]; grind
  · have core := Position.moveCore_of_play played
    have missing : p.board m.source = none := by simp [layout,board,sa,sb,sn]
    simp [Position.moveCore,missing] at core

end Chess.KNK
