import Chess

namespace Chess.Tests

/-- info: 'Chess.Retrograde.Represents.layers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Chess.Retrograde.Represents.layers

private def a := Move.mk (square "b7") (square "b8") (some .queen)
private def b := Move.mk (square "b7") (square "b8") (some .rook)

-- Two labels enter the same goal. Black can delay at key 2 and escape
-- forever at key 3. Key 4 is a non-goal terminal.
#guard match (Retrograde.Graph.mk #[[(a,1),(b,1)], [], [(a,1),(b,0)], [(a,0),(b,4)], []]
    (· == 0)).solve (· == 1) with
  | .error _ => false
  | .ok s => Id.run do
    if h : 4 < s.graph.edges.size then
      let i := fun (n : Fin 5) => (⟨n.val, by omega⟩ : Fin s.graph.edges.size)
      return s.distance (i 0) == some 1 && s.optimal (i 0) == [(a,1),(b,1)] &&
        s.distance (i 2) == some 2 && s.optimal (i 2) == [(b,0)] &&
        (s.distance (i 3)).isNone && s.optimal (i 3) == [(b,4)]
    return false

end Chess.Tests
