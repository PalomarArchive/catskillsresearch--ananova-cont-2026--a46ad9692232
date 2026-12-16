/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache-2.0 license as described in file LICENSE.
-/
module

public import Mathlib
public import WeakPathwiseIto.Main.Proposition55Covariation
public import WeakPathwiseIto.Main.Proposition54

/-!
# Proposition 5.5 (convergence of pathwise Riemann sums)

Proposition 5.5 of arXiv:2608.07365v3. This file currently holds eq. (direct-covariation) with the
continuity of `F(B(·))` discharged by Proposition 5.4 (eq. (weak-Brownian-Ito)), under
`M₂ < ∞` (Remark 5.6) and hence under Assumption 1. eq. (direct-integral) and the assembled
`proposition_5_5` are still to be added (see STATUS: trapezoid decomposition of the Taylor sums).
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal RealInnerProductSpace

namespace WeakPathwiseIto

namespace proposition_5_5

variable {d : ℕ} {T : ℝ}

/-- **Proposition 5.5, eq. (direct-covariation)** under `M₂ = sup_{n, i ≥ 1} Δt_i^n/Δt_{i-1}^n < ∞`
(Remark 5.6). Under the hypotheses of Corollary 5.3, for a finite-valued Borel representative `G`
of `∇F` agreeing with its precise representative at Lebesgue points, there is a polar set `E` such
that for `x ∉ E`, almost surely, `sup_{t ≤ T} |C_n(t) - [∇F(B), B]_π(t)| → 0`, with
`C_n(t) = ∑_{t_{i+1} ≤ t} (∇F(b_{i+1}) - ∇F(b_i))·Δ_i B`. The continuity of `F(B(·))` needed for
the first interval comes from Proposition 5.4. -/
theorem ae_tendstoUniformlyOn_cov (hd : 0 < d) (hT : 0 < T) {p : ℝ} (hp : 1 < p)
    {π : ℕ → Partition T} (hπ : MeshSummable π (min p 2))
    (hM : BddAbove (successiveRatioBound.ratios π)) {η : Rd d → ℝ} (hη : IsStandardMollifier η)
    {F : Rd d → ℝ} (hFp : MemW 2 (ENNReal.ofReal p) F) (hF1 : MemW 2 1 F)
    {G : Rd d → Rd d} (hG : IsWeakGradient F G) (hGm : Measurable G)
    (hGv : ∀ z, (∀ i, IsLebesguePoint (fun w => Rd.coord i (G w)) z) →
      G z = preciseRepresentative.vec G z)
    {H : Rd d → (Rd d →L[ℝ] Rd d)} (hH : IsWeakHessian F H) (hHs : StronglyMeasurable H) :
    ∃ E : Set (Rd d), IsBrownianPolar d T E ∧ ∀ x ∉ E,
      ∀ᵐ ω ∂CanonicalWienerSpace.P (T := T) x,
        ∃ S : ApproximatingSequence π (CanonicalWienerSpace.path ω) (preciseRepresentative F) H,
          S.seq = standardMollification η F ∧
          TendstoUniformlyOn (fun n t => ∑ i ∈ Finset.univ.filter (fun i => (π n).right i ≤ t),
              ⟪G (CanonicalWienerSpace.B ((π n).right i) ω) -
                  G (CanonicalWienerSpace.B ((π n).left i) ω),
                CanonicalWienerSpace.B ((π n).right i) ω -
                  CanonicalWienerSpace.B ((π n).left i) ω⟫)
            (weakCovariation S) atTop (Icc 0 T) := by
  obtain ⟨E1, hE1, h1⟩ := exists_polar_ae_tendstoUniformlyOn_cov hd hT hp hπ hM hη hFp hF1 hG hGv
    hH hHs
  obtain ⟨E2, hE2, h2⟩ := proposition_5_4.ae_continuousOn hd hT hp hπ hη hFp hF1
  refine ⟨E1 ∪ E2, appendix_B.isBrownianPolar_union hE1 hE2, fun x hx => ?_⟩
  filter_upwards [h1 x (fun h => hx (Or.inl h)), h2 x (fun h => hx (Or.inr h)) G hG hGm H hH hHs]
    with ω hω hc
  exact hω hc

end proposition_5_5

end WeakPathwiseIto

