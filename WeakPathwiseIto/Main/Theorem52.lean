/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache-2.0 license as described in file LICENSE.
-/
module

public import Mathlib
public import WeakPathwiseIto.Appendix.AppendixBLocal

/-!
# Theorem 5.2 (v3): convergence of weighted occupation measures

arXiv:2608.07365v3, Section 5.2, Theorem 5.2 (eqs. (17)-(20)), proved in Appendix B.

This file holds an **alternative proof** developed for this formalization (whose novelty in the literature is unknown; truncation / L^2 /
Borel-Cantelli), not the paper's Appendix B argument (discrete martingale L^r moment
inequalities, eqs. (39)-(40)). The route: eq. (36) one-step moments, eqs. (37)-(38), the
fluctuation step by truncation at level 1 and exact L^2 orthogonality, eq. (41) via truncation of
Mh at |pi_n|^{-1}, the smooth case for continuous h, uniformity in t by monotonicity, density of
continuous compactly supported functions in L^r, localization to L^p_loc, and eq. (18) from (17).
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
open WeakPathwiseIto.discreteOccupationDensity

namespace WeakPathwiseIto

variable {d : ℕ} {T : ℝ}

/-- **Subgoal** (Theorem 5.2 from eq. (41)): the conclusion of Theorem 5.2 (eqs. (17)–(20)) follows from
eq. (41) in the form `Eq41Statement d T` by the density step and the localization of Appendix B
(shared by the alternative proof `theorem_5_2` and the original authors' proof `theorem_5_2_original`). -/
theorem appendix_B.theorem_5_2_of_eq_41 (h41 : appendix_B.Eq41Statement d T) (hT : 0 < T) {p : ℝ} (hp : 1 < p) {π : ℕ → Partition T}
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
          (fun t => d * ∫ s in (0 : ℝ)..t, h (CanonicalWienerSpace.B s ω)) atTop (Icc 0 T) := by
  have hma : Measurable fun z => |h z| := hm.abs
  have hha : ∀ R : ℝ, MemLp ((Metric.closedBall (0 : Rd d) R).indicator fun z => |h z|)
      (ENNReal.ofReal p) := fun R => by
    have he : (Metric.closedBall (0 : Rd d) R).indicator (fun z => |h z|) =
        fun z => ‖(Metric.closedBall (0 : Rd d) R).indicator h z‖ := by
      funext z
      by_cases hz : z ∈ Metric.closedBall (0 : Rd d) R <;> simp [hz, Real.norm_eq_abs]
    rw [he]
    exact (hh R).norm
  obtain ⟨E1, hE1, H1⟩ := appendix_B.exists_polar_ae_tendstoUniformlyOn_loc h41 hT hp hπ hm hh
  obtain ⟨E2, hE2, H2⟩ := appendix_B.exists_polar_ae_tendstoUniformlyOn_loc h41 hT hp hπ hma hha
  refine ⟨E1 ∪ E2, appendix_B.isBrownianPolar_union hE1 hE2, fun x hx => ?_⟩
  simp only [mem_union, not_or] at hx
  filter_upwards [H1 x hx.1, H2 x hx.2] with ω h1 h2
  obtain ⟨hI, -, h17, h19, h20⟩ := h1
  obtain ⟨-, hY, h17a, -, -⟩ := h2
  refine ⟨h17, ⟨(integrableOn_Icc_iff_integrableOn_Ioc).2 hI, ?_⟩, h19, h20⟩
  have hlim := h17a.tendsto_at (right_mem_Icc.2 hT.le)
  have hfilt : ∀ n, Finset.univ.filter (fun i : Fin (π n).m => (π n).right i ≤ T) =
      Finset.univ := fun n => Finset.filter_true_of_mem fun i _ => ((π n).t_mem _).2
  simp only [hfilt] at hlim
  refine appendix_B.occupationSeminorm_eq_of_tendsto hm ?_ hlim
  filter_upwards [hY] with n hn
  simpa only [Real.enorm_eq_ofReal_abs, abs_abs, CanonicalWienerSpace.path] using hn


/-- **Theorem 5.2** (Convergence of weighted occupation measures). Let 1 < p < infinity and let pi
satisfy eq. (16) with r = min(p, 2). For each finite-valued (Borel) function h in L^p_loc(R^d)
there exists a polar set E_h such that, for every x not in E_h, almost surely:
(17) sup_{0 <= t <= T} |sum_{t_{i+1} <= t} int h(z) L_B^{n,i}(z) dz - d int_0^t h(B(s)) ds| -> 0;
(18) ||h||_{W^0_{B,pi}} = d int_0^T |h(B(s))| ds < infinity;
(19) sum_{t_{i+1} <= t} Delta t_i h(b_{i+1}) -> int_0^t h(B(s)) ds and
(20) sum_{t_{i+1} <= t} |Delta_i B|^2 h(b_{i+1}) -> d int_0^t h(B(s)) ds, uniformly in t in [0, T].

Proof: an **alternative proof** developed for this formalization (truncation / L^2 / Borel-Cantelli; novelty in the literature unknown),
not the paper's Appendix B argument; see the module docstring. The statement matches
Ananova & Cont's revised Theorem 5.2 verbatim, while the Lean proof delivers a
BDG-free route which is shorter because it
builds on existing Mathlib results. The original authors' proof of the same statement is
`theorem_5_2_original`. -/
theorem theorem_5_2 (hd : 0 < d) (hT : 0 < T) {p : ℝ} (hp : 1 < p) {π : ℕ → Partition T}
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
  appendix_B.theorem_5_2_of_eq_41 (appendix_B.eq_41_statement hd hT) hT hp hπ hm hh

end WeakPathwiseIto
