# Abstract

This is a Lean 4 / Mathlib formalization of Anna Ananova and Rama Cont,
*A pathwise Ito formula for weakly differentiable functions*,
**revised to arXiv:2608.07365v3** (<https://arxiv.org/abs/2608.07365v3>).
Rama Cont audited and corrected the paper using an earlier version of this
formalization, which covered v2; v3 acknowledges it. This report formalizes v3.

The formalization proves, sorry-free and with no axioms beyond Lean's
standard `propext`, `Classical.choice` and `Quot.sound`, every numbered
result of v3: the Sobolev pointwise estimates (Theorems 2.1 and 2.3, Lemma
2.2, with the corrected second estimate of Theorem 2.1); Theorems 2.6 and 2.9;
Föllmer's change of variable for $C^2$ functions (Proposition 3.1, Corollary
3.2); Lemma 4.2, Definition 4.3 and Remarks 4.4 and 4.5; the pathwise Itô
formula with the trace of the weak Hessian (Theorem 5.1); convergence of
weighted occupation measures along Brownian paths under mesh summability
(Theorem 5.2); the Sobolev trace along Brownian paths (Corollary 5.3); the
Föllmer–Protter formula with a general local Itô integral (Proposition 5.4);
convergence of pathwise Riemann sums (Proposition 5.5) and Remark 5.6; and
Lemmas A.1, A.2 and C.1 with Appendix B.

Theorem 5.2 is proved twice. An **alternative proof** (`theorem_5_2`),
developed for this formalization (whose novelty in the literature is
unknown), uses truncation, $L^2$ orthogonality, Chebyshev and
Borel–Cantelli, and verifies the statement. The **original authors' proof**
(`theorem_5_2_original`, with the identical statement) follows Appendix B's
martingale $L^r$ argument with Doob's $L^r$ inequality, and verifies the
authors' argument. Where any other Lean proof takes a different route from
the paper (martingale representation replaced by a direct limit of Itô
integrals in Proposition 5.4, a trapezoid decomposition in Proposition 5.5,
von Bahr–Esseen instead of discrete BDG, Pólya's theorem for uniformity in
$t$, continuous rather than smooth approximants), the route verifies the v3
statement, and the difference is recorded in the Introduction and in the
module notes.

No counterexample to a theorem of v3, read with the conventions the authors
use, was found. Modelling choices and readings (representatives,
measurability, $L^p_{\rm loc}$, indexing) are listed in the Introduction.

Library, writeup and holes board:
<https://github.com/catskillsresearch/ananova-cont-2026>.
