# Mathematical research on chess

Research date: 29 November 2026.

This is a selective literature survey for this Lean project. It covers mathematical
theorems, computer-assisted endgame proofs, formal verification, and chessboard
combinatorics. Source links lead to papers, author pages, official rules, or original
software documentation. Results described below have not been independently
reproved here. Proposed Lean lemmas are research targets, not implemented results.

## Main findings

The most directly useful precedents are Joe Hurd's verified endgame databases and
Janičić, Marić, and Maliković's verification of a king-and-rook strategy. They offer
two complementary approaches: certify a finite set of winning states, or explain
why a strategy preserves invariants and eventually mates. Geometry and graph
lemmas provide smaller foundations; generalized and infinite chess illuminate
the limits of those approaches.

Keep five kinds of statement separate:

| Layer | Typical assertion | Required assumptions |
| --- | --- | --- |
| Placement | A board contains exactly these pieces | Coordinate bounds, distinct occupied squares |
| Geometry | A bishop move preserves square color | A diagonal displacement; no legality claim |
| Legal play | A move preserves valid positions | Occupancy, king safety, special move metadata |
| Strategy | A player can force mate against every reply | Legal strategy, opponent quantification, termination |
| Adjudication | The strategy wins the game under specified rules | History, counters, automatic draws, claim actions |

An engine evaluation, a principal variation, and a proof against every legal reply
are different evidence. A machine-checked theorem is also conditional on the
adequacy of its formal rules.

## 1. Determinacy and finite winning strategies

### Zermelo, König, and Kálmar

Zermelo's 1913 chess paper initiated the mathematical analysis of winning
strategies. Avoid attributing the entire modern finite-game determinacy theorem
to its original wording: Schwalbe and Walker explain the differences and provide
a translation, alongside the subsequent contributions of König and Kálmar.
See [Schwalbe and Walker, *Zermelo and the Early History of Game Theory*,
Games and Economic Behavior 34 (2001), 123–137](https://doi.org/10.1006/game.2000.0794)
and the [authors' earlier discussion paper](https://ageconsearch.umn.edu/record/263784/files/canterbury-nz-092.pdf).

A useful modern formulation is: a finite, terminating, deterministic game of
perfect information with win/draw/loss terminals has a minimax value and optimal
strategies. Backward induction assigns each internal node its best available
child value. This is an existence theorem; it does not determine the value of
the orthodox starting position.

**Proposed formalization.** First prove the theorem for finite game trees. Then
separately justify the chess instantiation. Finite board size alone does not
exclude cycles. Unbounded counters and stored history also mean the current
`Position` and `GameState` types should not simply be declared finite.

### A useful finite-branching lemma

For a fixed strategy, suppose the tree of all legal opponent responses is
finitely branching and every branch reaches the desired terminal. König's lemma
then implies a uniform finite depth bound: an unbounded-depth finitely branching
tree would have an infinite branch. This explains why eventual forced mate on a
finite board can have a natural-number bound, provided the semantics really
exclude infinite branches.

Do not replace the hypothesis with “every examined line terminates.” Nor does a
local absence of repeated placements establish absence of repeated game states.

## 2. Formal proofs of endgames

### Hurd: verified retrograde analysis in HOL4

[Joe Hurd, *Formal Verification of Chess Endgame Databases*, TPHOLs emerging
trends proceedings (2005), 85–100](https://gilith.com/papers/chess.pdf)
combines a higher-order model of chess with binary decision diagrams (BDDs).
Winning sets are computed backwards from checkmate, with existential choice on
the winning side and universal choice on the defending side. The implementation
solves all four-piece pawnless endgames in its model.

The resulting statements connect encoded position sets to the logical chess
definitions, rather than merely comparing two databases. Its explicit
`HOL+BDD` judgment matters: BDD calculations are part of the assurance story;
this should not be described as Lean-kernel certificate checking. See §§2–4 for
the game interface, bounded wins, representation, and construction.

**Transfer to Lean.** Prove a compact encoding/decoding correspondence, a bounded
winning-set recurrence, and checker soundness. Start with KRK (king and rook
versus king); a BDD dependency is unnecessary for an initial finite certificate.

### The 2012 Coq formalization

[Marko Maliković, Mirko Čubrilo, and Predrag Janičić, *Formalization of a Strategy
for the KRK Chess Endgame*, CECIIS (2012)](https://poincare.matf.bg.ac.rs/~janicic/papers/2012-ceciis-chess.pdf)
formalizes KRK and Bratko's strategy in Coq. Supporting results include a concrete
mate criterion implying semantic mate, relationships among short mating
predicates, and an arithmetic reformulation of the defender's available “room.”
The formalization also exposed errors in the original implementation.

This paper describes formalizing the strategy as a step toward its full
correctness proof. It should not be cited as already proving every legal KRK
start is won by that strategy. Its useful lesson is to prove local geometric
criteria imply semantic chess properties before relying on them in a strategy.

### The 2019 Isabelle/HOL strategy proof

[Predrag Janičić, Filip Marić, and Marko Maliković, *Computer-Assisted Proving of
Combinatorial Conjectures Over Finite Domains: A Case Study of a Chess
Conjecture*, LMCS 15(1), article 34 (2019)](https://arxiv.org/abs/1801.07528)
studies KRK using enumeration, SAT-based constraints, and Isabelle/HOL. It
develops a complete correctness argument and generalizes the strategy to square
boards of size greater than three.

The proof architecture separates legal strategy moves, invariant preservation,
progress measures, and final mate. The paper's 8×8 strategy experiment reports
a bound of 33 White moves (65 plies) from its White-to-move KRK domain. This is
a bound for the analyzed strategy, not the optimal distance-to-mate bound.
See §§3–5, especially §4.2 for local lemmas and §5 for refinement and
generalization. Solver-assisted proofs require attention to proof reconstruction.

**Transfer to Lean.** Use the project's existing round-progress theorem as the
termination framework, then supply the missing KRK domain, strategy, and
invariant/progress proofs. Treat room, king approach, rook safety, and mate as
separate obligations; a plausible geometric measure need not decrease each ply.

## 3. Retrograde analysis and proof certificates

### Thompson's endgame construction

[Ken Thompson, *Retrograde Analysis of Certain Endgames*, ICCA Journal 9(3)
(1986), 131–139](https://doi.org/10.3233/ICG-1986-9302)
([paper](https://pdos.csail.mit.edu/~rsc/thompson86endgame.pdf))
describes working backwards from mates and indexing positions using a Gödel
number. Symmetry reduces the state space; pawns remove some available symmetries.
This is a foundational computational method, not a proof-assistant development.

**Proposed recurrence.** For a chosen attacker, let `W₀` be its checkmate
terminals. Define `Wₖ₊₁` as `Wₖ` together with attacker states having a successor
in `Wₖ`, and live defender states whose every successor belongs to `Wₖ`.
Legality and liveness prevent stalemate from becoming a win by vacuous universal
quantification. On a finite domain closed under transitions, iteration stabilizes;
identifying the complement with drawable states additionally needs a proof that
the defender can stay outside the attacker's attractor.

### Syzygy and the meaning of a tablebase value

The [original Syzygy generator documentation](https://github.com/syzygy1/tb/blob/master/README.md)
distinguishes WDL information from DTZ/DTZ50, the distance to a capture or pawn
move. These are different from DTM, distance to mate. Its WDL files include
50-move-rule information where applicable; its generator and verification tools
are practical reference implementations.

For a Lean adapter, specify the metric, side-to-move convention, counter units,
rule assumptions, and treatment of special rights before interpreting a probe.
A checksum establishes file integrity, not chess correctness. A downloaded
table entry should supply a candidate certificate or regression oracle, rather
than become an axiom. A win without a move limit need not survive a draw claim.

### Recent verification preprint

[Alexander Pavlov, *Capture-Quiet Decomposition: A Verification Theorem for
Chess Endgame Tablebases*, arXiv:2604.07907 (2026)](https://arxiv.org/abs/2604.07907)
proposes decomposing verification into terminal, material-changing, and quiet
positions. The [v1 HTML](https://arxiv.org/html/2604.07907v1)
uses a longer title and reports experiments on 517 endgames. These are the
author's preprint claims; this survey has not audited the proof or reproduced
the experiments. It is an exploratory reference, not a verified dependency.

**Independent design requirement.** A proposed checker must rule out cyclic
“winning” certificates. Merely assigning mutually supporting labels to a cycle
does not show mate is reachable. Require ranks decreasing toward mate, or prove
that the accepted labeling is the appropriate least fixed point. Promotions also
require care: they change material class without decreasing piece count, so
induction solely on the number of pieces is insufficient for all transitions.

## 4. Rules, dead positions, and history

The [FIDE Laws effective 1 January 2023](https://handbook.fide.com/chapter/E012023)
are the normative reference used here. Articles 5.2.2, 9.2–9.3, and 9.6 distinguish
dead positions, claimable draws, and automatic draws. Threefold repetition and
50 moves concern claims; fivefold repetition and 75 moves can end play
automatically. Checkmate on the last move takes precedence over the latter
move-count draw. Repetition identity includes side to move and relevant move
rights, not just placement.

A dead position means neither player can mate by any series of legal moves.
This is stronger than neither player being able to force mate: cooperative play
can matter. A material shortcut therefore needs a soundness theorem against
possible future mating sequences, not only minimax analysis.

**Proposed lemmas.** Prove soundness for each recognized material class; show
repetition-key equality preserves the relevant legal possibilities; distinguish
current-state and intended-move claims; and prove a board strategy lifts to game
play only when earlier automatic endings and opponent claims are excluded or
handled. A fresh FEN's observed history does not reconstruct its actual past.

## 5. Geometry and chessboard combinatorics

### Invariants and distances

The following are elementary mathematical targets proposed here, independent of
competitive play:

* Bishop paths preserve coordinate-sum parity. The project already proves the
  one-step version; derive preservation along paths.
* Knight steps reverse parity. Thus the knight graph is bipartite and every
  closed walk has even length.
* The empty-board king distance is `max (|Δfile|, |Δrank|)`: each step changes
  either coordinate by at most one, and simultaneous diagonal progress attains
  the bound. Prove shortest-path correctness for `Square.kingDistance`.
* Reflection preserves appropriate piece geometry. Extend to legal positions
  only after proving compatibility with blockers, pawn direction, colors,
  castling, and en passant.

None of these by itself proves a winning strategy. In particular, the empty-board
king metric is not a path length through enemy attacks and occupied squares.

### Schwenk's closed knight tours

[Allen J. Schwenk, *Which Rectangular Chessboards Have a Knight's Tour?*,
Mathematics Magazine 64(5) (1991), 325–332](https://doi.org/10.1080/0025570X.1991.11977627)
([paper](https://ic.unicamp.br/~rezende/ensino/mc358/knighttour.pdf))
classifies **closed** tours. For positive integers `m ≤ n`, one exists exactly
when none of these obstructions holds:

1. Both dimensions are odd.
2. `m ∈ {1, 2, 4}`.
3. `m = 3` and `n ∈ {4, 6, 8}`.

The proof combines parity and structural obstructions with constructive splicing
and finitely many base tours. An open Hamiltonian path has different conditions.
Useful checks are 8×8 (closed tour exists), 5×5 (no closed tour), and 4×8 (no
closed tour despite equal color counts). A practical first Lean result is a
sound checker for one explicit tour; the full rectangular classification needs
generalized coordinates and a larger constructive proof.

### Nonattacking queens

[Michael Simkin, *The number of n-queens configurations*,
arXiv:2107.13460](https://arxiv.org/abs/2107.13460)
proves the asymptotic enumeration
`Q(n) = ((1 ± o(1)) n exp(-α))^n`, with
`α = 1.942 ± 0.003`. The proof uses entropy, limiting objects called queenons,
and randomized construction.

This is placement combinatorics, not the outcome of chess. A much smaller
formalization target is the equivalence between nonattacking placements of `n`
queens and permutations whose two diagonal-coordinate functions have no
collisions. Prove an enumerator sound and complete before interpreting counts.
The asymptotic theorem would need substantial mathematics beyond this project's
current standard-library scope.

## 6. Combinatorial game theory and zugzwang

[Noam D. Elkies, *On Numbers and Endgames: Combinatorial Game Theory in Chess
Endgames*, Games of No Chance (1996), 135–150](https://arxiv.org/abs/math/9905198)
applies combinatorial game theory to constructed chess endings, including mutual
zugzwang and noninteger game values. The [author's chess bibliography](https://people.math.harvard.edu/~elkies/chess.html)
also lists *Higher Nimbers in Pawn Endgames on Large Chessboards* (2002).

The applicability is conditional: normal-play sums assume components with a
specific terminal convention and suitable independence. Long-range pieces,
check, stalemate, and draws obstruct a direct identification of arbitrary chess
positions with such sums. A surreal or combinatorial game value is not an engine
score in pawn units.

**Proposed target.** Formalize a restricted pawn subsystem and prove that moving
in one component cannot affect the legal moves or payoff of another before
using a sum theorem. Model “pass” as an explicit counterfactual operation when
defining zugzwang; it is not a legal orthodox move.

## 7. Search complexity and generalized chess

[Claude E. Shannon, *Programming a Computer for Playing Chess*, Philosophical
Magazine 41 (1950), 256–275](https://doi.org/10.1080/14786445008521796)
([paper](https://d1yx3ys82bpsa0.cloudfront.net/chess/programming-a-computer-for-playing-chess.shannon.062303002.pdf))
develops the computational viewpoint of move search and evaluation. Its familiar
game-tree scale estimate is not an exact count or a proof that exhaustive
solution is impossible. A useful formal target is equality of exhaustive
depth-limited minimax and alpha-beta results under a shared terminal/evaluation
semantics; heuristic leaf values do not thereby become true chess values.

[Aviezri S. Fraenkel and David Lichtenstein, *Computing a Perfect Strategy for
n × n Chess Requires Time Exponential in n*, JCTA 31(2) (1981),
199–214](https://doi.org/10.1016/0097-3165(81)90016-9)
proves EXPTIME-completeness for their generalized chess problem. The proof
requires both an upper bound and a hardness reduction.

The theorem concerns a family of variable-size inputs and the paper's rule
conventions. It is not a complexity classification of the single fixed 8×8
starting position. In particular, do not silently add a fixed move cap to the
generalized game and assume the same reduction still works. Formalizing it
would require a scalable board model, encodings, and reduction gadgets; that is
a separate research project from proving orthodox endgames.

## 8. Infinite chess and ordinal progress

[Dan Brumleve, Joel David Hamkins, and Philipp Schlicht, *The Mate-in-n Problem
of Infinite Chess Is Decidable* (2012)](https://arxiv.org/abs/1201.5597)
proves decidability uniformly in finite-piece positions and `n`, using a
Presburger-arithmetic description. This bounded problem does not immediately
decide whether mate can be forced with no supplied bound.

[C. D. A. Evans and Joel David Hamkins, *Transfinite Game Values in Infinite
Chess*, Integers 14 (2014), G2](https://arxiv.org/abs/1302.4377)
constructs transfinite values and proves that all countable ordinals occur in
three-dimensional infinite chess when infinite configurations are allowed.
[Evans, Hamkins, and Norman Lewis Perlmutter, *A Position in Infinite Chess
with Game Value ω⁴*](https://arxiv.org/abs/1510.08155)
subsequently supplies a two-dimensional construction of that value.

For these open-game values, White minimizes the ordinal to reach mate, while
Black can delay. A winning position can allow arbitrarily long finite delays
without permitting infinite survival. Infinite branching is why the finite-
branching argument in §1 need not supply a uniform natural-number bound.

**2026 update.** [Matthew Bolan and Andreas Tsevas, *Universality of Infinite
Chess*, arXiv:2602.14277v1](https://arxiv.org/html/2602.14277v1)
reports a simulation of every open Gale–Stewart game with draws by a position on
`ℤ²` with infinitely many pieces. It yields every countable ordinal as a game
value, including via a kings-and-pawns construction. This is a preprint result;
the survey has not checked its full construction. Do not present the older
two-dimensional unrestricted ordinal-value question as still open without
acknowledging this paper. Its theorem does not establish the same conclusion for
finite-piece configurations or ordinary 8×8 chess.

For this repository, well-founded natural-number or lexicographic progress is
the practical starting point. Ordinal ranks belong to an explicitly different
board and rule model.

## 9. What this repository already supplies

These observations come from reading the current working tree, including its
uncommitted strategy modules; they are not claims about a published release.

| Current definition or theorem | What it establishes | Boundary |
| --- | --- | --- |
| `bishop_preserves_parity` in `Geometry.lean` | One diagonal displacement preserves parity | Occupancy and legal play absent |
| `Position.play_preserves_localConsistency` in `Move.lean` | Successful play preserves the validation predicate | Local consistency is not historical reachability |
| `Position.mem_legalMoves_iff` in `Move.lean` | Enumeration agrees with accepted transitions | Agreement with FIDE remains a modeling obligation |
| `GameState.checkUniqueBoardMoveLine_sound` in `GameForced.lean` | Accepted supplied lines witness uniquely legal live steps and an ending | Does not search or cover strategic choices |
| `ForcesMate` in `Strategy.lean` | Inductive board-level mate under a fixed strategy and arbitrary defender replies | No repetition or draw-claim semantics |
| `forcesMate_of_round_progress` in `Strategy.lean` | Round progress with decreasing `Nat` rank implies `ForcesMate` | Concrete strategy and progress hypotheses still required |
| `deadByMaterial` and draw queries in `History.lean` | Executable conservative material recognition and observed-history thresholds | No complete dead-position decision procedure |
| `Square.kingDistance` in `KingPawn.lean` | Defines the Chebyshev metric expression | Definition alone is not a shortest-path theorem |

The mathematical strength of a result depends on its statement. In particular,
the existing forced-line checker requires a unique legal move for both sides;
a strategy proof generally needs one selected attacking move and **all** legal
defensive replies, even when several are available.

## 10. Recommended proof program

The following is a proposed sequence, not a claim that the listed lemmas are
already proved or that they can be ported without changing definitions.

1. **Finish small geometry interfaces.** Prove bishop-path parity, knight parity,
   and shortest-path correctness of king distance. Include a same-square bishop
   near miss and king paths obstructed by attacks to keep the scope explicit.
2. **Prove a finite mate-certificate checker sound.** Each attacker node supplies
   a legal move; each live defender node covers every legal reply. Attach a
   decreasing rank. Prove acceptance implies `ForcesMate`; reject missing
   replies, cycles, illegal moves, and stalemate terminals.
3. **Define an explicit KRK domain.** State piece counts, king separation, turn,
   legality, rook survival assumptions, and disabled special rights. Prove the
   domain invariant or identify exactly which transitions leave it. A defender
   able to capture an unprotected rook is a necessary near miss.
4. **Prove one KRK strategy.** Separate rook safety, continued defender mobility
   outside mate, confinement, approach, and progress over complete rounds or
   bounded phases. Supply these to the existing progress theorem. Do not assume
   room decreases after every move or import the literature's numerical bound
   without proving it for the actual implementation.
5. **Lift to history-aware games.** Add a game-level strategic predicate and
   account for counters, observed repetitions, and optional claims as actions.
   Test an otherwise winning setup with a nearly exhausted move counter and a
   history already permitting a defender's draw claim.
6. **Add small retrograde certificates.** Begin with a transition-closed pawnless
   universe including relevant capture descendants. Prove encoding correctness,
   attractor soundness, and the residual drawing invariant. Use an external
   generator only to propose data checked by Lean.

For each key result, guard `#print axioms`, include representative chess examples
and near misses, and retain the distinction between a theorem and an executable
regression check. Put shared chess results in `Chess/`, notation adapters in `ChessNotation/`,
tactical analysis in `ChessTactics/`, and KRK proofs in `ChessKingRookKing/`. Expose public modules and
their regressions through the corresponding library and test entry points. Use the
pinned toolchain and standard library unless a specific proof obligation justifies
another dependency.

## Reading order and limitations

Start with the 2019 KRK paper for a human-readable strategy proof architecture,
then Hurd for certified state-set computation, Thompson for indexing and
retrograde practice, and the FIDE articles for the semantic boundary. Read
Schwenk for an independent constructive geometry project; Elkies for restricted
endgame algebra; generalized and infinite chess for longer-term theory.

This survey does not establish exhaustive coverage of chess formalizations,
verify the availability of historical proof artifacts, or replay external
proof-assistant developments. Publication years refer to the works, not search
engine crawl dates. The two 2026 preprints are included for currency and require
independent scrutiny before their results become project assumptions.
