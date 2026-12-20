/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache-2.0 license as described in file LICENSE.
-/
module

public import Mathlib
public import WeakPathwiseIto.Main.Proposition55Covariation
public import WeakPathwiseIto.Main.Proposition54
public import WeakPathwiseIto.Main.BalancedPartitions

/-!
# Proposition 5.5 (convergence of pathwise Riemann sums)

Proposition 5.5 of arXiv:2608.07365v3 (`prop:direct-sums`). Under the assumptions of
Corollary 5.3 and Assumption 1 (balanced partitions, eq. (27)), take a Borel representative `G` of `∇F` that is
finite-valued and coincides with the precise representative at every Lebesgue point; then there is a
polar set `E` such that for every `x ∉ E`, almost surely,

* eq. (direct-integral): `sup_{t ≤ T} |S_n(t) - ∫_0^t ∇F(B) d^π B| → 0`,
  `S_n(t) = ∑_{t_{i+1} ≤ t} ∇F(b_i)·Δ_i B`;
* eq. (direct-covariation): `sup_{t ≤ T} |C_n(t) - [∇F(B), B]_π(t)| → 0`,
  `C_n(t) = ∑_{t_{i+1} ≤ t} (∇F(b_{i+1}) - ∇F(b_i))·Δ_i B`,

the sums being over completed partition intervals. The limits are the weak pathwise integral and
the generalized covariation of Theorem 5.1 along the standard mollifications (as in Corollary 5.3);
they do not involve `G`, so they are independent of the representative
(`proposition_5_5.independent_of_representative`).

The proof (`proposition_5_5.ae_tendstoUniformlyOn`) uses only `M₂ < ∞` (Remark 5.6), which follows
from Assumption 1 (`proposition_5_5.bddAbove_ratios_of_balanced`). eq. (direct-integral) is derived
from eq. (direct-covariation) by the trapezoid decomposition
`S_n = F(B(t)) - F(x) - (straddling increment) - ½ C_n - ∑ (trapezoid errors)` together with
Theorem 5.1 (see `exists_polar_ae_tendstoUniformlyOn_cov`): continuity of `F(B(·))` on `[0, T]`
(from Proposition 5.4) controls the straddling interval `t_k < t < t_{k+1}` uniformly in `t` and
controls `F(b_1^n) - F(x)` on the first interval, while the right-endpoint gradient term in the
first trapezoid error is controlled by a Taylor estimate based at `b_1^n`, finiteness of the
Hessian potential at `x` (Lemma A.1), and the weighted right-endpoint convergence
`|b_1^n - x|^2 M|∇²F|(b_1^n) → 0` from Theorem 5.2 eq. (20).
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal RealInnerProductSpace

namespace WeakPathwiseIto

variable {d : ℕ} {T : ℝ}

namespace proposition_5_5

/-- **Proposition 5.5** under `M₂ = sup_{n, i ≥ 1} Δt_i^n/Δt_{i-1}^n < ∞` (the hypothesis the proof
actually uses, Remark 5.6): eqs. (direct-integral) and (direct-covariation). Continuity of `F(B(·))` on `[0, T]` comes from Proposition 5.4 and controls both the
straddling interval `t_k < t < t_{k+1}` uniformly in `t` and the increment `F(b_1^n) - F(x)` on
the first interval (the first right-endpoint gradient term is controlled via a right-endpoint
Taylor estimate, finiteness of the Hessian potential at `x`, and Theorem 5.2 eq. (20)). -/
theorem ae_tendstoUniformlyOn (hd : 0 < d) (hT : 0 < T) {p : ℝ} (hp : 1 < p)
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
            (weakCovariation S) atTop (Icc 0 T) := by
  obtain ⟨E1, hE1, h1⟩ := exists_polar_ae_tendstoUniformlyOn_cov hd hT hp hπ hM hη hFp hF1 hG hGv
    hH hHs
  obtain ⟨E2, hE2, h2⟩ := proposition_5_4.ae_continuousOn hd hT hp hπ hη hFp hF1
  refine ⟨E1 ∪ E2, appendix_B.isBrownianPolar_union hE1 hE2, fun x hx => ?_⟩
  filter_upwards [h1 x (fun h => hx (Or.inl h)), h2 x (fun h => hx (Or.inr h)) G hG hGm H hH hHs]
    with ω hω hc
  obtain ⟨S, hS, hcov, hint⟩ := hω hc
  exact ⟨S, hS, hint, hcov⟩

/-- **Proposition 5.5, eq. (direct-covariation)** under `M₂ < ∞` (Remark 5.6). -/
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
  obtain ⟨E, hE, h⟩ := ae_tendstoUniformlyOn hd hT hp hπ hM hη hFp hF1 hG hGm hGv hH hHs
  exact ⟨E, hE, fun x hx => (h x hx).mono fun ω ⟨S, hS, _, hcov⟩ => ⟨S, hS, hcov⟩⟩

/-- **Proposition 5.5, eq. (direct-integral)** under `M₂ < ∞` (Remark 5.6). -/
theorem ae_tendstoUniformlyOn_integral (hd : 0 < d) (hT : 0 < T) {p : ℝ} (hp : 1 < p)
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
            (weakPathwiseIntegral S) atTop (Icc 0 T) := by
  obtain ⟨E, hE, h⟩ := ae_tendstoUniformlyOn hd hT hp hπ hM hη hFp hF1 hG hGm hGv hH hHs
  exact ⟨E, hE, fun x hx => (h x hx).mono fun ω ⟨S, hS, hint, _⟩ => ⟨S, hS, hint⟩⟩

/-- **Subgoal** (Proposition 5.5): approximating sequences with the same functions coincide (all
other fields are propositions). -/
theorem approximatingSequence_ext {π : ℕ → Partition T} {ω : ℝ → Rd d} {F : Rd d → ℝ}
    {H : Rd d → (Rd d →L[ℝ] Rd d)} {S S' : ApproximatingSequence π ω F H} (h : S.seq = S'.seq) :
    S = S' := by
  cases S; cases S'
  cases h
  rfl

end proposition_5_5

/-- **Proposition 5.5** (arXiv:2608.07365v3, `prop:direct-sums`). Under the assumptions of
Corollary 5.3 (`0 < d`, `0 < T`, `1 < p`, the mesh summability (16) with `r = min(p, 2)`, a standard
mollifier `η`, `F ∈ W^{2,p} ∩ W^{2,1}`), suppose in addition that `π` satisfies Assumption 1
(balanced partitions, eq. (27)). Let `G` be a Borel representative of `∇F` that is finite-valued and coincides
with the precise representative at every Lebesgue point, and define
`S_n(t) = ∑_{t_{i+1} ≤ t} G(b_i)·Δ_i B` and `C_n(t) = ∑_{t_{i+1} ≤ t} (G(b_{i+1}) - G(b_i))·Δ_i B`
(completed partition intervals). Then there is a polar set `E` such that, for every `x ∉ E`,
almost surely (with `∫_0^· ∇F(B) d^π B` and `[∇F(B), B]_π` the limits of Theorem 5.1 along the
standard mollifications `S` of `F`, as in Corollary 5.3)

* eq. (direct-integral): `sup_{0 ≤ t ≤ T} |S_n(t) - ∫_0^t ∇F(B(s)) d^π B(s)| → 0`;
* eq. (direct-covariation): `sup_{0 ≤ t ≤ T} |C_n(t) - [∇F(B), B]_π(t)| → 0`.

The weak Hessian `H` (any strongly measurable one) only fixes the type of the approximating
sequence. -/
theorem proposition_5_5 (hd : 0 < d) (hT : 0 < T) {p : ℝ} (hp : 1 < p)
    {π : ℕ → Partition T} (hπ : MeshSummable π (min p 2))
    (hbal : BalancedPartitions π) {η : Rd d → ℝ} (hη : IsStandardMollifier η)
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
  proposition_5_5.ae_tendstoUniformlyOn hd hT hp hπ (proposition_5_5.bddAbove_ratios_of_balanced hbal)
    hη hFp hF1 hG hGm hGv hH hHs

namespace proposition_5_5

/-- **Proposition 5.5** (last sentences: independence of the representative). For two
finite-valued Borel representatives `G, G'` of `∇F` agreeing with the precise representative at
Lebesgue points, off a polar set of starting points, almost surely the sums `S_n, C_n` built from
`G` and those built from `G'` converge uniformly on `[0, T]` to the same limits. -/
theorem independent_of_representative (hd : 0 < d) (hT : 0 < T) {p : ℝ} (hp : 1 < p)
    {π : ℕ → Partition T} (hπ : MeshSummable π (min p 2))
    (hbal : BalancedPartitions π) {η : Rd d → ℝ} (hη : IsStandardMollifier η)
    {F : Rd d → ℝ} (hFp : MemW 2 (ENNReal.ofReal p) F) (hF1 : MemW 2 1 F)
    {G : Rd d → Rd d} (hG : IsWeakGradient F G) (hGm : Measurable G)
    (hGv : ∀ z, (∀ i, IsLebesguePoint (fun w => Rd.coord i (G w)) z) →
      G z = preciseRepresentative.vec G z)
    {H : Rd d → (Rd d →L[ℝ] Rd d)} (hH : IsWeakHessian F H) (hHs : StronglyMeasurable H)
    {G' : Rd d → Rd d} (hG' : IsWeakGradient F G') (hGm' : Measurable G')
    (hGv' : ∀ z, (∀ i, IsLebesguePoint (fun w => Rd.coord i (G' w)) z) →
      G' z = preciseRepresentative.vec G' z) :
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
            (weakCovariation S) atTop (Icc 0 T) ∧
          TendstoUniformlyOn (fun n t => ∑ i ∈ Finset.univ.filter (fun i => (π n).right i ≤ t),
              ⟪G' (CanonicalWienerSpace.B ((π n).left i) ω),
                CanonicalWienerSpace.B ((π n).right i) ω -
                  CanonicalWienerSpace.B ((π n).left i) ω⟫)
            (weakPathwiseIntegral S) atTop (Icc 0 T) ∧
          TendstoUniformlyOn (fun n t => ∑ i ∈ Finset.univ.filter (fun i => (π n).right i ≤ t),
              ⟪G' (CanonicalWienerSpace.B ((π n).right i) ω) -
                  G' (CanonicalWienerSpace.B ((π n).left i) ω),
                CanonicalWienerSpace.B ((π n).right i) ω -
                  CanonicalWienerSpace.B ((π n).left i) ω⟫)
            (weakCovariation S) atTop (Icc 0 T) := by
  obtain ⟨E1, hE1, h1⟩ := proposition_5_5 hd hT hp hπ hbal hη hFp hF1 hG hGm hGv hH hHs
  obtain ⟨E2, hE2, h2⟩ := proposition_5_5 hd hT hp hπ hbal hη hFp hF1 hG' hGm' hGv' hH hHs
  refine ⟨E1 ∪ E2, appendix_B.isBrownianPolar_union hE1 hE2, fun x hx => ?_⟩
  filter_upwards [h1 x (fun h => hx (Or.inl h)), h2 x (fun h => hx (Or.inr h))] with ω hω hω'
  obtain ⟨S, hS, hint, hcov⟩ := hω
  obtain ⟨S', hS', hint', hcov'⟩ := hω'
  have e : S' = S := approximatingSequence_ext (hS'.trans hS.symm)
  subst e
  exact ⟨S', hS', hint, hcov, hint', hcov'⟩

end proposition_5_5

end WeakPathwiseIto
