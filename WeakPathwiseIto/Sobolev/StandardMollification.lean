/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache-2.0 license as described in file LICENSE.
-/
module

public import Mathlib
public import WeakPathwiseIto.Basic.Rd

/-!
# Standard mollifications

The sequence of standard mollifications `F_m = η_m * F`, `η_m(x) = m^d η(m x)`, used in
Corollary 5.3 of arXiv:2608.07365v3. The paper does not fix a particular `η`; we allow any
smooth, nonnegative `η` supported in the open unit ball with `∫ η = 1` (this includes the
classical bump `C exp(1/(|x|^2 - 1))`).
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Set

namespace WeakPathwiseIto

/-- A standard mollifier: `η ∈ C^∞(ℝ^d)`, `η ≥ 0`, `supp η ⊆ B(0, 1)` and `∫ η = 1`. -/
structure IsStandardMollifier {d : ℕ} (η : Rd d → ℝ) : Prop where
  smooth : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) η
  nonneg : ∀ x, 0 ≤ η x
  support_subset : Function.support η ⊆ Metric.ball 0 1
  integral_eq_one : ∫ x, η x = 1

/-- The rescaled mollifier `η_m(x) = m^d η(m x)`. -/
def mollifierScale {d : ℕ} (η : Rd d → ℝ) (m : ℕ) (x : Rd d) : ℝ :=
  (m : ℝ) ^ d * η ((m : ℝ) • x)

/-- The standard mollification `F_m = η_m * F`, `F_m(x) = ∫ F(y) η_m(x - y) dy`
(used for `m ≥ 1`). -/
def standardMollification {d : ℕ} (η : Rd d → ℝ) (F : Rd d → ℝ) (m : ℕ) (x : Rd d) : ℝ :=
  ∫ y, F y * mollifierScale η m (x - y)

end WeakPathwiseIto
