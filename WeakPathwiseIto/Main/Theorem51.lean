/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache-2.0 license as described in file LICENSE.
-/
module

public import Mathlib
public import WeakPathwiseIto.Smooth.HasQuadraticVariation
public import WeakPathwiseIto.Smooth.PathOscillation
public import WeakPathwiseIto.Sobolev.IsWeakHessian
public import WeakPathwiseIto.Sobolev.PreciseRepresentative
public import WeakPathwiseIto.Occupation.PathwiseSobolevSpace
public import WeakPathwiseIto.Occupation.WeightedOccupationMeasure
public import WeakPathwiseIto.Main.WeakPathwiseIntegral
public import WeakPathwiseIto.Main.WeakCovariation
public import WeakPathwiseIto.Main.Theorem51Steps
public import WeakPathwiseIto.Main.Theorem51Trace

/-! # Theorem 5.1 (pathwise integration and weak change-of-variable formula)

The statement is split into its parts: the trace of the weak Hessian (eqs. (9), (10)), the limits
(11) and (12), their independence of the approximating sequence, the total-variation convergence
in (12) with the trace representation (13), and the change of variable formula (14). Throughout,
`F ∈ W^2_{ω,π}` (Definition 4.3), `H` is a weak Hessian of `F`, and `(F_m)` is a sequence
satisfying Definition 4.3, i.e. an `ApproximatingSequence` for the precise representative `F̃` of
`F` (eq. (3)) and `H`. An element of `L^1(μ^T_ω; 𝕊^d)` is represented by a `μ^T_ω`-integrable
matrix field that is symmetric `μ^T_ω`-almost everywhere; uniqueness is up to `μ^T_ω`-a.e.
equality, and `L^1(μ^T_ω)` convergence is convergence of `∫ |∇²F_m - 𝒯| dμ^T_ω` to `0`. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal RealInnerProductSpace

namespace WeakPathwiseIto

variable {T : ℝ} {d : ℕ} {π : ℕ → Partition T} {ω : ℝ → Rd d}

/-- **Theorem 5.1** (trace of the weak Hessian, eqs. (9) and (10)). Let
`ω ∈ Q^π([0,T]; ℝ^d)` satisfy (6) and `F ∈ W^2_{ω,π}`. For any sequence `(F_m)_{m ≥ 1}` satisfying
Definition 4.3 there exists a unique `𝒯_{ω,π}(∇²F) ∈ L^1(μ^T_ω; 𝕊^d)` with
`∇²F_m → 𝒯_{ω,π}(∇²F)` in `L^1(μ^T_ω)` (9). This trace of the weak Hessian is independent of the
approximating sequence and satisfies `‖𝒯_{ω,π}(∇²F)‖_{L^1(μ^T_ω)} = ‖∇²F‖_{W^0_{ω,π}}` (10). -/
theorem theorem_5_1_trace (hω : ContinuousOn ω (Icc 0 T)) (hQV : HasQuadraticVariation π ω)
    (hosc : pathOscillation.Vanishes ω π) {F : Rd d → ℝ} (_hF : F ∈ PathwiseSobolevSpace π ω)
    {H : Rd d → (Rd d →L[ℝ] Rd d)} (hH : IsWeakHessian F H)
    (A : ApproximatingSequence π ω (preciseRepresentative F) H) :
    ∃ Tr : Rd d → (Rd d →L[ℝ] Rd d), Integrable Tr (weightedOccupationMeasure hQV) ∧
      (∀ᵐ x ∂weightedOccupationMeasure hQV, ∀ u v : Rd d, ⟪Tr x u, v⟫ = ⟪u, Tr x v⟫) ∧
      Tendsto (fun m => ∫⁻ x, ‖smoothHessian (A.seq m) x - Tr x‖ₑ ∂weightedOccupationMeasure hQV)
        atTop (𝓝 0) ∧
      (∀ Tr' : Rd d → (Rd d →L[ℝ] Rd d),
        AEStronglyMeasurable Tr' (weightedOccupationMeasure hQV) →
        Tendsto (fun m => ∫⁻ x, ‖smoothHessian (A.seq m) x - Tr' x‖ₑ
          ∂weightedOccupationMeasure hQV) atTop (𝓝 0) →
        Tr' =ᵐ[weightedOccupationMeasure hQV] Tr) ∧
      (∀ (H' : Rd d → (Rd d →L[ℝ] Rd d)), IsWeakHessian F H' →
        ∀ A' : ApproximatingSequence π ω (preciseRepresentative F) H',
        Tendsto (fun m => ∫⁻ x, ‖smoothHessian (A'.seq m) x - Tr x‖ₑ
          ∂weightedOccupationMeasure hQV) atTop (𝓝 0)) ∧
      ∫⁻ x, ‖Tr x‖ₑ ∂weightedOccupationMeasure hQV = occupationSeminorm π ω H := by
  obtain ⟨Tr, hi, hs, ht⟩ := theorem_5_1.exists_trace hω hQV hosc hH A
  refine ⟨Tr, hi, hs, ht, fun Tr' hTr' h' =>
    theorem_5_1.trace_ae_eq hω hQV hosc hH hH A A hTr' hi.aestronglyMeasurable h' ht,
    fun H' hH' A' => ?_, theorem_5_1.lintegral_trace_eq hω hQV hosc hH A hi.aestronglyMeasurable ht⟩
  obtain ⟨Tr', hi', -, ht'⟩ := theorem_5_1.exists_trace hω hQV hosc hH' A'
  have he := theorem_5_1.trace_ae_eq hω hQV hosc hH' hH A' A hi'.aestronglyMeasurable
    hi.aestronglyMeasurable ht' ht
  refine ht'.congr fun m => lintegral_congr_ae ?_
  filter_upwards [he] with x hx
  rw [hx]

/-- **Theorem 5.1** (existence of the limits (11) and (12)). For every `t ∈ [0, T]` the limits
`∫_0^t ∇F(ω(s)) d^π ω(s) := lim_m ∫_0^t ∇F_m(ω(s)) d^π ω(s)` and
`[∇F(ω), ω]_π(t) := lim_m [∇F_m(ω), ω]_π(t)` exist. -/
theorem theorem_5_1_tendsto (hω : ContinuousOn ω (Icc 0 T)) (hQV : HasQuadraticVariation π ω)
    (hosc : pathOscillation.Vanishes ω π) {F : Rd d → ℝ} (_hF : F ∈ PathwiseSobolevSpace π ω)
    {H : Rd d → (Rd d →L[ℝ] Rd d)} (hH : IsWeakHessian F H)
    (A : ApproximatingSequence π ω (preciseRepresentative F) H) :
    ∀ t ∈ Icc 0 T,
      Tendsto (fun m => follmerIntegral π (gradient (A.seq m)) ω t) atTop
          (𝓝 (weakPathwiseIntegral A t)) ∧
        Tendsto (fun m => pathwiseCovariation π (gradient (A.seq m)) ω t) atTop
          (𝓝 (weakCovariation A t)) := by
  intro t ht
  have hI := theorem_5_1.tendsto_integral hω hQV hosc hH A ht
  refine ⟨?_, theorem_5_1.tendsto_covariation hω hQV hosc hH A ht⟩
  rw [weakPathwiseIntegral, hI.limUnder_eq]
  exact hI

/-- **Theorem 5.1** (independence of the approximating sequence): the limits (11) and (12) do
not depend on the sequence `(F_m)` satisfying Definition 4.3 (nor on the version of the weak
Hessian). -/
theorem theorem_5_1_unique (hω : ContinuousOn ω (Icc 0 T)) (hQV : HasQuadraticVariation π ω)
    (hosc : pathOscillation.Vanishes ω π) {F : Rd d → ℝ} (_hF : F ∈ PathwiseSobolevSpace π ω)
    {H H' : Rd d → (Rd d →L[ℝ] Rd d)} (hH : IsWeakHessian F H) (hH' : IsWeakHessian F H')
    (A : ApproximatingSequence π ω (preciseRepresentative F) H)
    (A' : ApproximatingSequence π ω (preciseRepresentative F) H') :
    ∀ t ∈ Icc 0 T, weakPathwiseIntegral A' t = weakPathwiseIntegral A t ∧
      weakCovariation A' t = weakCovariation A t := by
  intro t ht
  obtain ⟨hH'm, hH'H⟩ := theorem_5_1.isWeakHessian_ae hH' hH
  obtain ⟨C, hC⟩ := theorem_5_1.abs_covariation_sub_le hω hQV hosc
  have hu := theorem_5_1.tendsto_covariation hω hQV hosc hH A ht
  have hv := theorem_5_1.tendsto_covariation hω hQV hosc hH' A' ht
  set s : ℕ → ℝ≥0∞ := fun m =>
    occupationSeminorm π ω (fun x => smoothHessian (A.seq m) x - H x) with hs
  set s' : ℕ → ℝ≥0∞ := fun m =>
    occupationSeminorm π ω (fun x => smoothHessian (A'.seq m) x - H' x) with hs'
  have hr : Tendsto (fun m => (s m).toReal) atTop (𝓝 0) := by
    have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp A.tendsto_hessian
    rw [ENNReal.toReal_zero] at this
    exact this
  have hr' : Tendsto (fun m => (s' m).toReal) atTop (𝓝 0) := by
    have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp A'.tendsto_hessian
    rw [ENNReal.toReal_zero] at this
    exact this
  have hfin : ∀ᶠ m in atTop, s m ≠ ⊤ :=
    (A.tendsto_hessian.eventually (gt_mem_nhds zero_lt_one)).mono fun m h => ne_top_of_lt h
  have hfin' : ∀ᶠ m in atTop, s' m ≠ ⊤ :=
    (A'.tendsto_hessian.eventually (gt_mem_nhds zero_lt_one)).mono fun m h => ne_top_of_lt h
  have hdiff : Tendsto (fun m => pathwiseCovariation π (gradient (A'.seq m)) ω t -
      pathwiseCovariation π (gradient (A.seq m)) ω t) atTop (𝓝 0) := by
    have hbd : Tendsto (fun m => (C : ℝ) * ((s' m).toReal + (s m).toReal)) atTop (𝓝 0) := by
      simpa using (hr'.add hr).const_mul (C : ℝ)
    refine squeeze_zero_norm' ?_ hbd
    filter_upwards [hfin, hfin', eventually_ge_atTop 1] with m hsm hsm' hm
    have h := hC (A'.seq m) (A.seq m) H' H (A'.smooth m hm) (A.smooth m hm) hH'm hH'H t ht
    have hne : (C : ℝ≥0∞) * (s' m + s m) ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.coe_ne_top (ENNReal.add_ne_top.2 ⟨hsm', hsm⟩)
    have := (ENNReal.ofReal_le_iff_le_toReal hne).1 h
    rw [ENNReal.toReal_mul, ENNReal.toReal_add hsm' hsm, ENNReal.coe_toReal] at this
    rw [Real.norm_eq_abs]
    exact this
  have hcov : weakCovariation A' t = weakCovariation A t := by
    have h2 := hv.sub hu
    have := tendsto_nhds_unique h2 hdiff
    linarith
  refine ⟨?_, hcov⟩
  have hI := theorem_5_1.tendsto_integral hω hQV hosc hH A ht
  have hI' := theorem_5_1.tendsto_integral hω hQV hosc hH' A' ht
  rw [weakPathwiseIntegral, weakPathwiseIntegral, hI.limUnder_eq, hI'.limUnder_eq, hcov]

/-- **Theorem 5.1** (total-variation convergence in (12) and the trace representation (13)). For
any representative `𝒯` of the trace `𝒯_{ω,π}(∇²F)` (eq. (9)), the convergence in (12) holds in
total variation on `[0, T]`, and for `t ∈ [0, T]`
`[∇F(ω), ω]_π(t) = ∫_0^t ⟨𝒯_{ω,π}(∇²F)(ω(s)), d[ω]_π(s)⟩` (13), the matrix Stieltjes integral
`∑_{i,j} ∫_0^t 𝒯_{ij}(ω(s)) d[ω]_{π,ij}(s)` (computed by polarization). Consequently the
generalized covariation is continuous and of finite variation on `[0, T]`, and equals zero at
time zero. -/
theorem theorem_5_1_covariation (hω : ContinuousOn ω (Icc 0 T)) (hQV : HasQuadraticVariation π ω)
    (hosc : pathOscillation.Vanishes ω π) {F : Rd d → ℝ} (hF : F ∈ PathwiseSobolevSpace π ω)
    {H : Rd d → (Rd d →L[ℝ] Rd d)} (hH : IsWeakHessian F H)
    (A : ApproximatingSequence π ω (preciseRepresentative F) H) {Tr : Rd d → (Rd d →L[ℝ] Rd d)}
    (hTr : AEStronglyMeasurable Tr (weightedOccupationMeasure hQV))
    (hlim : Tendsto (fun m => ∫⁻ x, ‖smoothHessian (A.seq m) x - Tr x‖ₑ
      ∂weightedOccupationMeasure hQV) atTop (𝓝 0)) :
    Tendsto (fun m => eVariationOn (fun t => pathwiseCovariation π (gradient (A.seq m)) ω t -
      weakCovariation A t) (Icc 0 T)) atTop (𝓝 0) ∧
    (∀ t ∈ Icc 0 T, weakCovariation A t =
      hQV.matrixIntegral (fun u i j => Rd.coord i (Tr (ω u) (Rd.basisVec j))) t) ∧
    ContinuousOn (weakCovariation A) (Icc 0 T) ∧
    BoundedVariationOn (weakCovariation A) (Icc 0 T) ∧
    weakCovariation A 0 = 0 := by
  obtain ⟨Tr0, hi0, -, ht0, huniq, -, -⟩ := theorem_5_1_trace hω hQV hosc hF hH A
  have hTr0 : Tr =ᵐ[weightedOccupationMeasure hQV] Tr0 := huniq Tr hTr hlim
  have he := hTr.ae_eq_mk
  have hSi : Integrable (hTr.mk Tr) (weightedOccupationMeasure hQV) :=
    hi0.congr (hTr0.symm.trans he)
  have hSlim : Tendsto (fun m => ∫⁻ x, ‖smoothHessian (A.seq m) x - hTr.mk Tr x‖ₑ
      ∂weightedOccupationMeasure hQV) atTop (𝓝 0) := by
    refine hlim.congr fun m => lintegral_congr_ae ?_
    filter_upwards [he] with x hx
    rw [hx]
  obtain ⟨hrep, htv, hcont, hbv, h0⟩ := theorem_5_1.covariation_trace hω hQV hosc hH A
    hTr.stronglyMeasurable_mk hSi hSlim
  refine ⟨htv, fun t ht => ?_, hcont, hbv, h0⟩
  rw [hrep t ht]
  exact (theorem_5_1.matrixIntegral_congr_ae hω hQV he ht.2).symm

/-- **Theorem 5.1** (pathwise integration and weak change-of-variable formula, eq. (14)). Let
`ω ∈ Q^π([0,T]; ℝ^d)` satisfy (6), `F ∈ W^2_{ω,π}` and `(F_m)` satisfy Definition 4.3. Then for
all `t ∈ [0, T]`, with `F` evaluated through its precise representative (3),
`F(ω(t)) - F(ω(0)) = ∫_0^t ∇F(ω(s)) d^π ω(s) + ½ [∇F(ω), ω]_π(t)`. -/
theorem theorem_5_1 (hω : ContinuousOn ω (Icc 0 T)) (hQV : HasQuadraticVariation π ω)
    (hosc : pathOscillation.Vanishes ω π) {F : Rd d → ℝ} (_hF : F ∈ PathwiseSobolevSpace π ω)
    {H : Rd d → (Rd d →L[ℝ] Rd d)} (hH : IsWeakHessian F H)
    (A : ApproximatingSequence π ω (preciseRepresentative F) H) :
    ∀ t ∈ Icc 0 T, preciseRepresentative F (ω t) - preciseRepresentative F (ω 0) =
      weakPathwiseIntegral A t + 1 / 2 * weakCovariation A t := by
  intro t ht
  have hI := theorem_5_1.tendsto_integral hω hQV hosc hH A ht
  rw [weakPathwiseIntegral, hI.limUnder_eq]
  ring

end WeakPathwiseIto
