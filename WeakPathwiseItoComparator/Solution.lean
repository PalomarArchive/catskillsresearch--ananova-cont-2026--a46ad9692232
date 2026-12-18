/-
Copyright (c) 2026 Lars Warren Ericson
Released under Apache-2.0 license as described in file LICENSE.
-/
module

public import WeakPathwiseIto

/-!
# Palomar Solution

Imports the `WeakPathwiseIto/` library. The comparator matches the compared
declarations named in `WeakPathwiseItoComparator/Challenge.lean` / `comparator.json`
against these proved theorems:

* Theorem 5.1 (compared parts only): `theorem_5_1` (change-of-variable identity, eq. (14)),
  `theorem_5_1_tendsto` (existence of the two limits (11) and (12)), and `theorem_5_1_unique`
  (independence of the two limits). The weak-Hessian trace and its norm identity
  (`theorem_5_1_trace`, eqs. (9)–(10)), total-variation convergence, and the Stieltjes
  representation of covariation (`theorem_5_1_covariation`, eq. (13)) are library results in
  `WeakPathwiseIto/Main/Theorem51.lean` outside the Comparator selection.
* Theorem 5.2: `theorem_5_2` (alternative proof developed for this formalization; novelty in the literature unknown) and `theorem_5_2_original` (the original authors' proof,
  Appendix B), with the same statement. The statement matches Ananova & Cont's revised
  Theorem 5.2 verbatim, while the Lean proof `theorem_5_2` delivers a BDG-free route which is shorter
  because it builds on existing Mathlib results.
* Corollary 5.3: `corollary_5_3`
* Proposition 5.4: `proposition_5_4`
* Proposition 5.5: `proposition_5_5`

The statements follow arXiv:2608.07365v3.

The `WeakPathwiseIto/` library is sorry-free and declares no Lean `axiom`; every
listed theorem depends only on propext, Classical.choice and Quot.sound.
-/
@[expose] public section
