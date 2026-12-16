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

* Theorem 5.1: `theorem_5_1`, `theorem_5_1_tendsto`, `theorem_5_1_unique`
* Theorem 5.2: `theorem_5_2` (novel proof) and `theorem_5_2_original` (the original authors' proof,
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
