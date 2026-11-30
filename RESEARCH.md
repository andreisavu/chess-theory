# Chess research

## Open proof obligations

1. Prove shortest-path correctness for king distance and extend bishop and knight parity to paths. [Square geometry](Chess/Square.lean) · [Parity proofs](Chess/Geometry.lean)
2. Certify finite mating strategies. Check the chosen attacker move, every defender reply, and descent to mate. [Strategy framework](Chess/Strategy.lean)
3. Complete a KRK strategy from the existing placement, barrier, squeeze, and finishing lemmas. Prove rook survival and progress across rounds, including replies that attack the rook. [KRK modules](ChessKingRookKing.lean) · [Squeeze near misses](ChessKingRookKingTests/Squeeze.lean)
4. Lift board strategies to games with repetition history, move clocks, and optional claims. [Game rules](Chess/GameState.lean) · [Clock and repetition examples](ChessNotationTests/History.lean)
5. Verify a small retrograde certificate over a pawnless domain closed under legal moves and captures. Prove the winning attractor and residual draw classification. [Legal transitions](Chess/Move.lean)

## Reading list

Surveyed 29 November 2026. Start with the Isabelle KRK strategy proof for move selection and Hurd for certified tablebases. The 2026 preprints are research leads.

**Determinacy and finite winning strategies**

- [Schwalbe and Walker, *Zermelo and the Early History of Game Theory*, Games and Economic Behavior 34 (2001), 123–137](https://doi.org/10.1006/game.2000.0794)

**Verified endgames**

- [Joe Hurd, *Formal Verification of Chess Endgame Databases*, TPHOLs emerging trends proceedings (2005), 85–100](https://gilith.com/papers/chess.pdf)
- [Marko Maliković, Mirko Čubrilo, and Predrag Janičić, *Formalization of a Strategy for the KRK Chess Endgame*, CECIIS (2012)](https://poincare.matf.bg.ac.rs/~janicic/papers/2012-ceciis-chess.pdf)
- [Predrag Janičić, Filip Marić, and Marko Maliković, *Computer-Assisted Proving of Combinatorial Conjectures Over Finite Domains: A Case Study of a Chess Conjecture*, LMCS 15(1), article 34 (2019)](https://arxiv.org/abs/1801.07528)

**Retrograde analysis**

- [Ken Thompson, *Retrograde Analysis of Certain Endgames*, ICCA Journal 9(3) (1986), 131–139](https://doi.org/10.3233/ICG-1986-9302)
- [original Syzygy generator documentation](https://github.com/syzygy1/tb/blob/master/README.md)
- [Alexander Pavlov, *Capture-Quiet Decomposition: A Verification Theorem for Chess Endgame Tablebases*, arXiv:2604.07907 (2026)](https://arxiv.org/abs/2604.07907)

**Rules and adjudication**

- [FIDE Laws effective 1 January 2023](https://handbook.fide.com/chapter/E012023)

**Board geometry**

- [Allen J. Schwenk, *Which Rectangular Chessboards Have a Knight's Tour?*, Mathematics Magazine 64(5) (1991), 325–332](https://doi.org/10.1080/0025570X.1991.11977627)
- [Michael Simkin, *The number of n-queens configurations*, arXiv:2107.13460](https://arxiv.org/abs/2107.13460)

**Endgame algebra**

- [Noam D. Elkies, *On Numbers and Endgames: Combinatorial Game Theory in Chess Endgames*, Games of No Chance (1996), 135–150](https://arxiv.org/abs/math/9905198)

**Generalized chess and search**

- [Claude E. Shannon, *Programming a Computer for Playing Chess*, Philosophical Magazine 41 (1950), 256–275](https://doi.org/10.1080/14786445008521796)
- [Aviezri S. Fraenkel and David Lichtenstein, *Computing a Perfect Strategy for n × n Chess Requires Time Exponential in n*, JCTA 31(2) (1981), 199–214](https://doi.org/10.1016/0097-3165(81)90016-9)

**Infinite chess**

- [Dan Brumleve, Joel David Hamkins, and Philipp Schlicht, *The Mate-in-n Problem of Infinite Chess Is Decidable* (2012)](https://arxiv.org/abs/1201.5597)
- [C. D. A. Evans and Joel David Hamkins, *Transfinite Game Values in Infinite Chess*, Integers 14 (2014), G2](https://arxiv.org/abs/1302.4377)
- [Evans, Hamkins, and Norman Lewis Perlmutter, *A Position in Infinite Chess with Game Value ω⁴*](https://arxiv.org/abs/1510.08155)
- [Matthew Bolan and Andreas Tsevas, *Universality of Infinite Chess*, arXiv:2602.14277v1](https://arxiv.org/html/2602.14277v1)
