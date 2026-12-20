/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache-2.0 license as described in file LICENSE.
-/
module

public import Mathlib
public import WeakPathwiseIto.Main.Proposition55

/-!
# Remark 5.6

Remark 5.6 of arXiv:2608.07365v3: in the proof of Proposition 5.5, balancedness of the partition
(Assumption 1, eq. (27)) enters only when the left endpoint contributions in eq. (endpoint-control)
are estimated, and the weaker bound `M₂ := sup_{n, i ≥ 1} Δt_i^n / Δt_{i-1}^n < ∞` is enough
there; successive meshes need not satisfy any restriction on `|π_{n+1}|/|π_n|`. Neither
balancedness nor the bound on `M₂` is needed for the right endpoint sums, nor for the generalized
integral of Proposition 5.4.

The pieces formalized here:

* `remark_5_6_balanced`: Assumption 1 implies `M₂ < ∞` (so the weakened hypothesis is weaker);
* `remark_5_6_endpoint_control`: eq. (endpoint-control) under `M₂ < ∞` and eq. (16) only;
* `remark_5_6`: Proposition 5.5 (eqs. (direct-integral), (direct-covariation)) under `M₂ < ∞`
  and eq. (16) only (no Assumption 1), with the two halves `remark_5_6_integral`,
  `remark_5_6_covariation`;
* `remark_5_6_right_endpoint_sums`: the right endpoint sums (19), (20) converge under eq. (16)
  alone (no balance, no `M₂`);
* `remark_5_6_covariation_pathwise`: the generalized covariation of Proposition 5.4, eq. (25),
  needs only eq. (16).
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal RealInnerProductSpace

namespace WeakPathwiseIto

variable {d : ℕ} {T : ℝ}

/-- **Remark 5.6** (first sentence, comparison of the hypotheses): Assumption 1 (balanced
partitions, eq. (27)) implies `M₂ = sup_{n, i ≥ 1} Δt_i^n / Δt_{i-1}^n < ∞`. -/
theorem remark_5_6_balanced {π : ℕ → Partition T} (h : BalancedPartitions π) :
    BddAbove (successiveRatioBound.ratios π) :=
  proposition_5_5.bddAbove_ratios_of_balanced h

/-- **Remark 5.6** (balancedness is used only for the left endpoint terms): eq. (endpoint-control)
holds under eq. (16) and `M₂ < ∞` alone. -/
theorem remark_5_6_endpoint_control (hd : 0 < d) (hT : 0 < T) {p : ℝ} (hp : 1 < p)
    {π : ℕ → Partition T} (hπ : MeshSummable π (min p 2))
    (hM : BddAbove (successiveRatioBound.ratios π)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : Rd d → ℝ) (G : Rd d → Rd d) (H : Rd d → (Rd d →L[ℝ] Rd d)),
      MemW 2 1 f → IsWeakGradient f G → IsWeakHessian f H → Measurable (fun z => ‖H z‖) →
      ∫⁻ z, ‖H z‖ₑ ^ p ≠ ∞ →
      ∃ E : Set (Rd d), IsBrownianPolar d T E ∧ ∀ x ∉ E,
        ∀ᵐ ω ∂CanonicalWienerSpace.P (T := T) x,
          (IsBoundedUnder (· ≤ ·) atTop (fun n => proposition_5_5.covRemSum G (π n) ω) ∧
            limsup (fun n => proposition_5_5.covRemSum G (π n) ω) atTop ≤
              C * (d * (1 + successiveRatioBound π) *
                ∫ s in (0 : ℝ)..T, proposition_5_5.maxFn H (CanonicalWienerSpace.B s ω))) ∧
          (IsBoundedUnder (· ≤ ·) atTop (fun n => proposition_5_5.taylorRemSum f G (π n) ω) ∧
            limsup (fun n => proposition_5_5.taylorRemSum f G (π n) ω) atTop ≤
              C * (d * (1 + successiveRatioBound π) *
                ∫ s in (0 : ℝ)..T, proposition_5_5.maxFn H (CanonicalWienerSpace.B s ω))) :=
  proposition_5_5.exists_polar_ae_limsup_le hd hT hp hπ hM

/-- **Remark 5.6** (main statement): Proposition 5.5 (eqs. (direct-integral) and
(direct-covariation)) holds with Assumption 1 replaced by `M₂ := sup_{n, i ≥ 1} Δt_i^n/Δt_{i-1}^n < ∞`
(successive meshes need not satisfy any restriction on `|π_{n+1}|/|π_n|`). -/
theorem remark_5_6 (hd : 0 < d) (hT : 0 < T) {p : ℝ} (hp : 1 < p)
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
              ⟪G (CanonicalWienerSpace.B ((π n).left i) ω),
                CanonicalWienerSpace.B ((π n).right i) ω -
                  CanonicalWienerSpace.B ((π n).left i) ω⟫)
            (weakPathwiseIntegral S) atTop (Icc 0 T) ∧
          TendstoUniformlyOn (fun n t => ∑ i ∈ Finset.univ.filter (fun i => (π n).right i ≤ t),
              ⟪G (CanonicalWienerSpace.B ((π n).right i) ω) -
                  G (CanonicalWienerSpace.B ((π n).left i) ω),
                CanonicalWienerSpace.B ((π n).right i) ω -
                  CanonicalWienerSpace.B ((π n).left i) ω⟫)
            (weakCovariation S) atTop (Icc 0 T) :=
  proposition_5_5.ae_tendstoUniformlyOn hd hT hp hπ hM hη hFp hF1 hG hGm hGv hH hHs

/-- **Remark 5.6** (eq. (direct-covariation) with `M₂ < ∞` in place of Assumption 1). Under the
hypotheses of Corollary 5.3 and `M₂ < ∞`, for a Borel representative `G` of `∇F` that is finite-valued
and coincides with the precise representative at every Lebesgue point, off a polar set of starting points,
almost surely `sup_{t ≤ T} |C_n(t) - [∇F(B), B]_π(t)| → 0`. -/
theorem remark_5_6_covariation (hd : 0 < d) (hT : 0 < T) {p : ℝ} (hp : 1 < p)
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
            (weakCovariation S) atTop (Icc 0 T) :=
  proposition_5_5.ae_tendstoUniformlyOn_cov hd hT hp hπ hM hη hFp hF1 hG hGm hGv hH hHs

/-- **Remark 5.6** (eq. (direct-integral) with `M₂ < ∞` in place of Assumption 1). -/
theorem remark_5_6_integral (hd : 0 < d) (hT : 0 < T) {p : ℝ} (hp : 1 < p)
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
              ⟪G (CanonicalWienerSpace.B ((π n).left i) ω),
                CanonicalWienerSpace.B ((π n).right i) ω -
                  CanonicalWienerSpace.B ((π n).left i) ω⟫)
            (weakPathwiseIntegral S) atTop (Icc 0 T) :=
  proposition_5_5.ae_tendstoUniformlyOn_integral hd hT hp hπ hM hη hFp hF1 hG hGm hGv hH hHs

/-- **Remark 5.6** (last sentence, right endpoint sums): the right endpoint sums (19) and (20)
converge uniformly on `[0, T]` under the mesh summability (16) alone, with neither Assumption 1
nor `M₂ < ∞`. -/
theorem remark_5_6_right_endpoint_sums (hd : 0 < d) (hT : 0 < T) {p : ℝ} (hp : 1 < p)
    {π : ℕ → Partition T} (hπ : MeshSummable π (min p 2)) {h : Rd d → ℝ} (hm : Measurable h)
    (hh : ∀ R : ℝ, MemLp ((Metric.closedBall (0 : Rd d) R).indicator h) (ENNReal.ofReal p)) :
    ∃ E : Set (Rd d), IsBrownianPolar d T E ∧ ∀ x ∉ E,
      ∀ᵐ ω ∂CanonicalWienerSpace.P (T := T) x,
        TendstoUniformlyOn (fun n t => ∑ i ∈ Finset.univ.filter (fun i => (π n).right i ≤ t),
            ((π n).right i - (π n).left i) * h (CanonicalWienerSpace.B ((π n).right i) ω))
          (fun t => ∫ s in (0 : ℝ)..t, h (CanonicalWienerSpace.B s ω)) atTop (Icc 0 T) ∧
        TendstoUniformlyOn (fun n t => ∑ i ∈ Finset.univ.filter (fun i => (π n).right i ≤ t),
            ‖CanonicalWienerSpace.B ((π n).right i) ω - CanonicalWienerSpace.B ((π n).left i) ω‖ ^ 2 *
              h (CanonicalWienerSpace.B ((π n).right i) ω))
          (fun t => d * ∫ s in (0 : ℝ)..t, h (CanonicalWienerSpace.B s ω)) atTop (Icc 0 T) := by
  obtain ⟨E, hE, H⟩ := theorem_5_2 hd hT hp hπ hm hh
  exact ⟨E, hE, fun x hx => (H x hx).mono fun ω h => ⟨h.2.2.1, h.2.2.2⟩⟩

/-- **Remark 5.6** (last sentence, Proposition 5.4): the generalized covariation of Proposition 5.4,
eq. (25) `[∇F(B), B]_π(t) = ∫_0^t ΔF(B(s)) ds`, holds under the mesh summability (16) alone. -/
theorem remark_5_6_covariation_pathwise (hd : 0 < d) (hT : 0 < T) {p : ℝ} (hp : 1 < p)
    {π : ℕ → Partition T} (hπ : MeshSummable π (min p 2)) {η : Rd d → ℝ}
    (hη : IsStandardMollifier η) {F : Rd d → ℝ} (hFp : MemW 2 (ENNReal.ofReal p) F)
    (hF1 : MemW 2 1 F) :
    ∃ E : Set (Rd d), IsBrownianPolar d T E ∧ ∀ x ∉ E,
      ∀ H : Rd d → (Rd d →L[ℝ] Rd d), IsWeakHessian F H → StronglyMeasurable H →
        ∀ᵐ ω ∂CanonicalWienerSpace.P (T := T) x,
          ∃ S : ApproximatingSequence π (CanonicalWienerSpace.path ω) (preciseRepresentative F) H,
            S.seq = standardMollification η F ∧ ∀ t ∈ Icc 0 T,
              weakCovariation S t =
                ∫ s in (0 : ℝ)..t, weakLaplacian H (CanonicalWienerSpace.B s ω) :=
  proposition_5_4.ae_weakCovariation_eq hd hT hp hπ hη hFp hF1

end WeakPathwiseIto
