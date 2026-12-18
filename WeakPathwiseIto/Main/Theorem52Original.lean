/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache-2.0 license as described in file LICENSE.
-/
module

public import Mathlib
public import WeakPathwiseIto.Appendix.AppendixBOriginal
public import WeakPathwiseIto.Main.Theorem52

/-!
# Theorem 5.2 (v3): the original authors' proof

`theorem_5_2_original` has exactly the statement of `theorem_5_2` (eqs. (17)–(20)), but is proved by
the **original authors' proof** of Ananova–Cont (v3, Appendix B): the martingale differences
`D_i(h) = Y_i(h) - E_x[Y_i(h) | 𝓕_{t_i}]`, the martingale moment inequality eq. (39)
(`vonBahrEsseen.eq_39`), conditional Jensen and Borel–Cantelli (eq. (40), `appendix_B_original.eq_40`),
and the conditional-mean domination with the martingale step for `V_i(h)` (eq. (41),
`appendix_B_original.eq_41`). The density step (approximation by `h_j ∈ C_c`) and the localization
to `L^p_loc` are shared with the alternative proof (`appendix_B.theorem_5_2_of_eq_41`), which takes eq. (41)
as a hypothesis; `theorem_5_2_original` supplies it by the original route, so its proof does not use
the alternative truncation argument (`appendix_B.eq_41`).
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Set ProbabilityTheory
open scoped ENNReal NNReal
open WeakPathwiseIto.discreteOccupationDensity

namespace WeakPathwiseIto

variable {d : ℕ} {T : ℝ}

/-- **Theorem 5.2** (Convergence of weighted occupation measures), **original authors' proof**
(Ananova–Cont v3, Appendix B). Same statement as `theorem_5_2`: let 1 < p < ∞ and let π satisfy
eq. (16) with r = min(p, 2). For each finite-valued (Borel) function h in L^p_loc(R^d) there exists a
polar set E_h such that, for every x ∉ E_h, almost surely (17), (18), (19), (20) hold. -/
theorem theorem_5_2_original (hd : 0 < d) (hT : 0 < T) {p : ℝ} (hp : 1 < p) {π : ℕ → Partition T}
    (hπ : MeshSummable π (min p 2)) {h : Rd d → ℝ} (hm : Measurable h)
    (hh : ∀ R : ℝ, MemLp ((Metric.closedBall (0 : Rd d) R).indicator h) (ENNReal.ofReal p)) :
    ∃ E : Set (Rd d), IsBrownianPolar d T E ∧ ∀ x ∉ E,
      ∀ᵐ ω ∂CanonicalWienerSpace.P (T := T) x,
        TendstoUniformlyOn (fun n t => ∑ i ∈ Finset.univ.filter (fun i => (π n).right i ≤ t),
            ∫ z, h z * piece (CanonicalWienerSpace.B ((π n).left i) ω) (CanonicalWienerSpace.B ((π n).right i) ω) z)
          (fun t => d * ∫ s in (0 : ℝ)..t, h (CanonicalWienerSpace.B s ω)) atTop (Icc 0 T) ∧
        (IntegrableOn (fun s => h (CanonicalWienerSpace.B s ω)) (Icc 0 T) ∧
          occupationSeminorm π (CanonicalWienerSpace.path ω) h =
            ENNReal.ofReal (d * ∫ s in (0 : ℝ)..T, |h (CanonicalWienerSpace.B s ω)|)) ∧
        TendstoUniformlyOn (fun n t => ∑ i ∈ Finset.univ.filter (fun i => (π n).right i ≤ t),
            ((π n).right i - (π n).left i) * h (CanonicalWienerSpace.B ((π n).right i) ω))
          (fun t => ∫ s in (0 : ℝ)..t, h (CanonicalWienerSpace.B s ω)) atTop (Icc 0 T) ∧
        TendstoUniformlyOn (fun n t => ∑ i ∈ Finset.univ.filter (fun i => (π n).right i ≤ t),
            ‖CanonicalWienerSpace.B ((π n).right i) ω - CanonicalWienerSpace.B ((π n).left i) ω‖ ^ 2 * h (CanonicalWienerSpace.B ((π n).right i) ω))
          (fun t => d * ∫ s in (0 : ℝ)..t, h (CanonicalWienerSpace.B s ω)) atTop (Icc 0 T) :=
  appendix_B.theorem_5_2_of_eq_41 (appendix_B_original.eq_41 hd hT) hT hp hπ hm hh

/-- **Subgoal**: the two proofs prove literally the same proposition. -/
theorem theorem_5_2_original_eq_theorem_5_2 (hd : 0 < d) (hT : 0 < T) {p : ℝ} (hp : 1 < p)
    {π : ℕ → Partition T} (hπ : MeshSummable π (min p 2)) {h : Rd d → ℝ} (hm : Measurable h)
    (hh : ∀ R : ℝ, MemLp ((Metric.closedBall (0 : Rd d) R).indicator h) (ENNReal.ofReal p)) :
    theorem_5_2_original hd hT hp hπ hm hh = theorem_5_2 hd hT hp hπ hm hh := rfl

end WeakPathwiseIto
