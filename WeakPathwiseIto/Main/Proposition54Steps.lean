/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache-2.0 license as described in file LICENSE.
-/
module

public import Mathlib
public import WeakPathwiseIto.Main.Corollary53
public import WeakPathwiseIto.Main.Theorem51
public import WeakPathwiseIto.Sobolev.WeakLaplacian

/-!
# Proposition 5.4: steps

Helper results for Proposition 5.4 of arXiv:2608.07365v3 (relation with the Föllmer-Protter
formula). This file holds the pathwise part, eq. (25): along Brownian paths the generalized
covariation of Theorem 5.1 is the time integral of the weak Laplacian,
`[∇F(B), B]_π(t) = ∫_0^t ΔF(B(s)) ds`, obtained from eq. (13) (trace representation), eq. (22)
(Corollary 5.3) and `[B]_π(t) = t I_d`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal RealInnerProductSpace

namespace WeakPathwiseIto

namespace proposition_5_4

variable {d : ℕ} {T : ℝ} {π : ℕ → Partition T}

/-- **Subgoal** (Proposition 5.4, eq. (25)): a scalar quadratic variation `[x]_π(t) = c t` on
`[0, T]` has Stieltjes measure `c` times Lebesgue measure on `(0, T]`. -/
theorem stieltjesMeasure_restrict {x : ℝ → ℝ} (h : HasScalarQuadraticVariation π x) {c : ℝ}
    (hc : 0 ≤ c) (hqv : ∀ t ∈ Icc 0 T, h.qv t = c * t) :
    h.stieltjesMeasure.restrict (Ioc 0 T) = ENNReal.ofReal c • volume.restrict (Ioc 0 T) := by
  have hT : 0 ≤ T := (π 0).nonneg
  have hext : ∀ t, h.qvExt t = c * max 0 (min t T) := fun t => by
    unfold HasScalarQuadraticVariation.qvExt
    exact hqv _ ⟨le_max_left _ _, max_le hT (min_le_right _ _)⟩
  have hcont : Continuous h.qvExt := by
    have : h.qvExt = fun t => c * max 0 (min t T) := funext hext
    rw [this]
    fun_prop
  set F := h.qvExt_monotone.stieltjesFunction with hFdef
  have hF : ∀ t, F t = h.qvExt t := fun t => by
    rw [hFdef, Monotone.stieltjesFunction_eq]
    exact (h.qvExt_monotone.continuousWithinAt_Ioi_iff_rightLim_eq).1 hcont.continuousWithinAt
  have hmeas : h.stieltjesMeasure = F.measure := rfl
  refine Measure.ext_of_Ioc' _ _ (fun a b _ => ?_) (fun a b _ => ?_)
  · rw [Measure.restrict_apply measurableSet_Ioc, hmeas]
    refine ne_top_of_le_ne_top ?_ (measure_mono inter_subset_left)
    rw [StieltjesFunction.measure_Ioc]
    exact ENNReal.ofReal_ne_top
  · rw [Measure.restrict_apply measurableSet_Ioc, Measure.smul_apply,
      Measure.restrict_apply measurableSet_Ioc, Ioc_inter_Ioc, smul_eq_mul, hmeas,
      StieltjesFunction.measure_Ioc, hF, hF, hext, hext, Real.volume_Ioc]
    set a' := a ⊔ 0
    set b' := b ⊓ T
    have ha0 : 0 ≤ a' := le_max_right _ _
    have hbT : b' ≤ T := min_le_right _ _
    rcases le_or_gt a' b' with hab | hab
    · rw [min_eq_left hbT, max_eq_right (ha0.trans hab), min_eq_left (hab.trans hbT),
        max_eq_right ha0, ← mul_sub, ENNReal.ofReal_mul hc]
    · have hle : max 0 (min b' T) ≤ max 0 (min a' T) :=
        max_le_max le_rfl (min_le_min hab.le le_rfl)
      rw [ENNReal.ofReal_of_nonpos (by linarith : b' - a' ≤ 0), mul_zero,
        ENNReal.ofReal_of_nonpos (sub_nonpos.2 (mul_le_mul_of_nonneg_left hle hc))]

/-- **Subgoal** (Proposition 5.4, eq. (25)): `∫_0^t g d[x]_π = c ∫_0^t g(u) du` when
`[x]_π(t) = c t`. -/
theorem integral_eq {x : ℝ → ℝ} (h : HasScalarQuadraticVariation π x) {c : ℝ} (hc : 0 ≤ c)
    (hqv : ∀ t ∈ Icc 0 T, h.qv t = c * t) (g : ℝ → ℝ) {t : ℝ} (ht : t ∈ Icc 0 T) :
    h.integral g t = c * ∫ u in Ioc 0 t, g u := by
  unfold HasScalarQuadraticVariation.integral
  have hsub : Ioc 0 t ⊆ Ioc 0 T := Ioc_subset_Ioc_right ht.2
  rw [← Measure.restrict_restrict_of_subset hsub, stieltjesMeasure_restrict h hc hqv,
    Measure.restrict_smul, Measure.restrict_restrict_of_subset hsub, integral_smul_measure,
    ENNReal.toReal_ofReal hc, smul_eq_mul]

/-- **Subgoal** (Proposition 5.4): `|e_i + e_j|^2 = 4` if `i = j` and `2` otherwise. -/
theorem norm_basisVec_add_sq (i j : Fin d) :
    ‖Rd.basisVec (d := d) i + Rd.basisVec j‖ ^ 2 = if i = j then 4 else 2 := by
  rw [@norm_add_sq_real]
  by_cases hij : i = j
  · subst hij
    simp [Rd.basisVec]
    norm_num
  · simp [Rd.basisVec, hij, EuclideanSpace.inner_single_left]
    norm_num

/-- **Subgoal** (Proposition 5.4, eq. (25)): along a Brownian path with `[B]_π = t I_d` the matrix
Stieltjes integral is `∫_0^t ⟨G(u), d[B]_π(u)⟩ = ∑_i ∫_0^t G_{ii}(u) du`. -/
theorem matrixIntegral_eq {ω : CanonicalWienerSpace d T}
    (hQV : HasQuadraticVariation π (CanonicalWienerSpace.path ω))
    (hq1 : ∀ i : Fin d, ∀ t ∈ Icc 0 T, Tendsto (fun n => discreteQuadraticVariation (π n)
        (fun s => ⟪CanonicalWienerSpace.path ω s, Rd.basisVec i⟫) t) atTop
        (𝓝 (‖Rd.basisVec (d := d) i‖ ^ 2 * t)))
    (hq2 : ∀ i j : Fin d, ∀ t ∈ Icc 0 T, Tendsto (fun n => discreteQuadraticVariation (π n)
        (fun s => ⟪CanonicalWienerSpace.path ω s, Rd.basisVec i + Rd.basisVec j⟫) t) atTop
        (𝓝 (‖Rd.basisVec (d := d) i + Rd.basisVec j‖ ^ 2 * t)))
    (G : ℝ → Fin d → Fin d → ℝ) {t : ℝ} (ht : t ∈ Icc 0 T) :
    hQV.matrixIntegral G t = ∑ i, ∫ u in Ioc 0 t, G u i i := by
  have hpair : ∀ i j, ∀ s ∈ Icc 0 T,
      (hQV.pair i j).qv s = ‖Rd.basisVec (d := d) i + Rd.basisVec j‖ ^ 2 * s := fun i j s hs => by
    have h1 := (hQV.pair i j).tendsto s hs
    have h2 := hq2 i j s hs
    have hfun : (fun r => Rd.coord i (CanonicalWienerSpace.path ω r) +
        Rd.coord j (CanonicalWienerSpace.path ω r)) =
        fun r => ⟪CanonicalWienerSpace.path ω r, Rd.basisVec i + Rd.basisVec j⟫ :=
      funext fun r => by simp only [Rd.coord, inner_add_right]
    exact tendsto_nhds_unique (h1.congr fun n => by rw [hfun]) h2
  have hcoord : ∀ i, ∀ s ∈ Icc 0 T, (hQV.coord i).qv s = 1 * s := fun i s hs => by
    rw [one_mul]
    exact corollary_5_3.qv_eq hQV hq1 i hs
  unfold HasQuadraticVariation.matrixIntegral
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i]
  · rw [integral_eq (hQV.pair i i) (c := 4) (by norm_num)
        (fun s hs => by rw [hpair i i s hs, norm_basisVec_add_sq, ite_eq_left rfl]) _ ht,
      integral_eq (hQV.coord i) (c := 1) zero_le_one (hcoord i) _ ht]
    ring
  · intro j _ hji
    rw [integral_eq (hQV.pair i j) (c := 2) (by norm_num)
        (fun s hs => by rw [hpair i j s hs, norm_basisVec_add_sq, ite_eq_right (fun h => hji h.symm)]) _ ht,
      integral_eq (hQV.coord i) (c := 1) zero_le_one (hcoord i) _ ht,
      integral_eq (hQV.coord j) (c := 1) zero_le_one (hcoord j) _ ht]
    ring
  · intro h
    exact absurd (Finset.mem_univ i) h

/-- **Subgoal** (Proposition 5.4, eq. (25)): for a fixed Brownian path carrying the full
quadratic variation `[B]_π = t I_d` and an approximating sequence whose Hessians converge in
`L^1(μ)` to `H`, the generalized covariation equals `∫_0^t ΔF(B(s)) ds`. -/
theorem weakCovariation_eq_of {ω : CanonicalWienerSpace d T}
    (hT : 0 < T) (hd : 0 < d) (hmesh : Tendsto (fun n => (π n).mesh) atTop (𝓝 0))
    (hQV : HasQuadraticVariation π (CanonicalWienerSpace.path ω))
    (hq1 : ∀ i : Fin d, ∀ t ∈ Icc 0 T, Tendsto (fun n => discreteQuadraticVariation (π n)
        (fun s => ⟪CanonicalWienerSpace.path ω s, Rd.basisVec i⟫) t) atTop
        (𝓝 (‖Rd.basisVec (d := d) i‖ ^ 2 * t)))
    (hq2 : ∀ i j : Fin d, ∀ t ∈ Icc 0 T, Tendsto (fun n => discreteQuadraticVariation (π n)
        (fun s => ⟪CanonicalWienerSpace.path ω s, Rd.basisVec i + Rd.basisVec j⟫) t) atTop
        (𝓝 (‖Rd.basisVec (d := d) i + Rd.basisVec j‖ ^ 2 * t)))
    {F : Rd d → ℝ} (hF : F ∈ PathwiseSobolevSpace π (CanonicalWienerSpace.path ω))
    {H : Rd d → (Rd d →L[ℝ] Rd d)} (hH : IsWeakHessian F H) (hHs : StronglyMeasurable H)
    (S : ApproximatingSequence π (CanonicalWienerSpace.path ω) (preciseRepresentative F) H)
    (hint : Integrable H (weightedOccupationMeasure hQV))
    (hlim : Tendsto (fun m => ∫⁻ z, ‖smoothHessian (S.seq m) z - H z‖ₑ
      ∂weightedOccupationMeasure hQV) atTop (𝓝 0)) :
    ∀ t ∈ Icc 0 T, weakCovariation S t =
      ∫ s in (0 : ℝ)..t, weakLaplacian H (CanonicalWienerSpace.B s ω) := by
  have hω := appendix_B.continuousOn_path ω
  have hosc := pathOscillation.vanishes_of_mesh hω hmesh
  obtain ⟨-, hcov, -⟩ := theorem_5_1_covariation hω hQV hosc hF hH S
    hHs.aestronglyMeasurable hlim
  have hBm : Measurable fun s => CanonicalWienerSpace.B (d := d) (T := T) s ω :=
    (brownianHitting.measurable_B_uncurry (d := d) hT.le).comp (measurable_id.prodMk measurable_const)
  -- `H(B(·))` is integrable on `(0, T]`
  have hHB : IntegrableOn (fun s => H (CanonicalWienerSpace.B s ω)) (Ioc 0 T) := by
    refine ⟨(hHs.comp_measurable hBm).aestronglyMeasurable, ?_⟩
    have h1 := hint.2
    unfold HasFiniteIntegral at h1
    rw [corollary_5_3.lintegral_weightedOccupationMeasure hT.le hQV hq1
      hHs.measurable.enorm] at h1
    exact ENNReal.lt_top_of_mul_ne_top_right h1.ne
      (ENNReal.ofReal_pos.2 (by exact_mod_cast hd)).ne'
  have hcm : ∀ i : Fin d, Continuous fun A : Rd d →L[ℝ] Rd d => Rd.coord i (A (Rd.basisVec i)) :=
    fun i => by
      unfold Rd.coord
      fun_prop
  have hbd : ∀ (i : Fin d) (A : Rd d →L[ℝ] Rd d), ‖Rd.coord i (A (Rd.basisVec i))‖ ≤ ‖A‖ :=
    fun i A => by
      have hn : ‖Rd.basisVec (d := d) i‖ = 1 := by simp [Rd.basisVec]
      unfold Rd.coord
      rw [Real.norm_eq_abs]
      calc |⟪A (Rd.basisVec i), Rd.basisVec i⟫| ≤ ‖A (Rd.basisVec i)‖ * ‖Rd.basisVec (d := d) i‖ :=
            abs_real_inner_le_norm _ _
        _ ≤ ‖A‖ * ‖Rd.basisVec (d := d) i‖ * ‖Rd.basisVec (d := d) i‖ := by
            gcongr
            exact A.le_opNorm _
        _ = ‖A‖ := by rw [hn, mul_one, mul_one]
  have hci : ∀ i : Fin d, IntegrableOn
      (fun s => Rd.coord i (H (CanonicalWienerSpace.B s ω) (Rd.basisVec i))) (Ioc 0 T) :=
    fun i => hHB.norm.mono' ((hcm i).measurable.comp (hHs.measurable.comp hBm)).aestronglyMeasurable
      (ae_of_all _ fun s => hbd i _)
  intro t ht
  rw [hcov t ht, matrixIntegral_eq hQV hq1 hq2 _ ht, intervalIntegral.integral_of_le ht.1]
  unfold weakLaplacian
  rw [integral_finsetSum _ fun i _ => (hci i).mono_set (Ioc_subset_Ioc_right ht.2)]
  rfl

/-- **Proposition 5.4, eq. (25)** (pathwise part). Under the hypotheses of Corollary 5.3, off a
polar set of starting points, for every Borel version `H` of the weak Hessian, `P_x`-a.s. the
standard mollifications form an approximating sequence along `B` and
`[∇F(B), B]_π(t) = ∫_0^t ΔF(B(s)) ds` for all `t ∈ [0, T]`. -/
theorem ae_weakCovariation_eq (hd : 0 < d) (hT : 0 < T) {p : ℝ} (hp : 1 < p)
    (hπ : MeshSummable π (min p 2)) {η : Rd d → ℝ} (hη : IsStandardMollifier η)
    {F : Rd d → ℝ} (hFp : MemW 2 (ENNReal.ofReal p) F) (hF1 : MemW 2 1 F) :
    ∃ E : Set (Rd d), IsBrownianPolar d T E ∧ ∀ x ∉ E,
      ∀ H : Rd d → (Rd d →L[ℝ] Rd d), IsWeakHessian F H → StronglyMeasurable H →
        ∀ᵐ ω ∂CanonicalWienerSpace.P (T := T) x,
          ∃ S : ApproximatingSequence π (CanonicalWienerSpace.path ω) (preciseRepresentative F) H,
            S.seq = standardMollification η F ∧ ∀ t ∈ Icc 0 T,
              weakCovariation S t =
                ∫ s in (0 : ℝ)..t, weakLaplacian H (CanonicalWienerSpace.B s ω) := by
  obtain ⟨E, hE, hC⟩ := corollary_5_3 hd hT hp hπ hη hFp hF1
  refine ⟨E, hE, fun x hx H hH hHs => ?_⟩
  obtain ⟨A, hAm, hA1, hA, htr⟩ := hC x hx
  have hP := CanonicalWienerSpace.isProbabilityMeasure_P (d := d) (T := T) x
  have hAae : ∀ᵐ ω ∂CanonicalWienerSpace.P (T := T) x, ω ∈ A :=
    (prob_compl_eq_zero_iff hAm).2 hA1
  have hsum := hπ.summable_mesh (lt_min hp one_lt_two) (min_le_right _ _)
  have hmesh := appendix_B.tendsto_mesh_of_meshSummable hπ (lt_min hp one_lt_two) (min_le_right _ _)
  have hq1 := ae_all_iff.2 fun i : Fin d =>
    appendix_B.ae_tendsto_discreteQV_inner hT hsum x (Rd.basisVec i)
  have hq2 := ae_all_iff.2 fun i : Fin d => ae_all_iff.2 fun j : Fin d =>
    appendix_B.ae_tendsto_discreteQV_inner hT hsum x (Rd.basisVec i + Rd.basisVec j)
  filter_upwards [hAae, htr H hH hHs, hq1, hq2, appendix_B.ae_hasQuadraticVariation hT hsum x]
    with ω hωA htrω hq1ω hq2ω hQVω
  obtain ⟨hQV, -⟩ := hQVω
  obtain ⟨hFS, hS⟩ := hA ω hωA
  obtain ⟨S, hSseq⟩ := hS H hH
  obtain ⟨hint, hlim, -⟩ := htrω hωA hQV
  refine ⟨S, hSseq, weakCovariation_eq_of hT hd hmesh hQV hq1ω hq2ω hFS hH hHs S hint ?_⟩
  rw [hSseq]
  exact hlim

end proposition_5_4

end WeakPathwiseIto
