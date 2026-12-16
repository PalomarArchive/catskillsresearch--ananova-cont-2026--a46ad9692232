/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache-2.0 license as described in file LICENSE.
-/
module

public import Mathlib
public import WeakPathwiseIto.Appendix.NormalizedQuadraticDensity
public import WeakPathwiseIto.Bessel.HittingSteps
public import WeakPathwiseIto.Main.ItoL2Theory

/-!
# Theorem 5.2 (v3), Appendix B: Gaussian increments and independence of the past

Infrastructure for the proof of Theorem 5.2 (both the novel proof and the original authors'
proof): under `ℙ_x`, the increment `B(t) - B(s)` has law `p_{t-s}(u) du` and is independent of
`𝓕_s`, so expectations of functions of an `𝓕_s`-measurable variable and the increment
factor through the Gaussian density (Fubini). This replaces conditional expectations
`E_x[· | 𝓕_{t_i}]` in Appendix B by explicit integrals against `p_{Δt_i}`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Set ProbabilityTheory
open scoped ENNReal NNReal

namespace WeakPathwiseIto

namespace appendix_B

variable {d : ℕ} {T : ℝ}

/-- **Subgoal** (Theorem 5.2, Appendix B: Gaussian increments): the Gaussian density
`u ↦ p_s(u)` is Borel. -/
theorem measurable_heatKernel (s : ℝ) :
    Measurable fun u : Rd d => ENNReal.ofReal (heatKernel d s u) := by
  unfold heatKernel
  fun_prop

/-- **Subgoal** (Theorem 5.2, Appendix B: Gaussian increments): the image of `∏_i N(0, s)` under
`v ↦ (v_1, …, v_d) ∈ ℝ^d` is `p_s(u) du`. -/
theorem map_toLp_pi_gaussianReal {s : ℝ≥0} (hs : 0 < s) :
    (Measure.pi fun _ : Fin d => gaussianReal 0 s).map (WithLp.toLp 2) =
      volume.withDensity fun u : Rd d => ENNReal.ofReal (heatKernel d s u) := by
  have hmp := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)).symm
  ext A hA
  have hA' : MeasurableSet (WithLp.toLp 2 ⁻¹' A : Set (Fin d → ℝ)) :=
    (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurable hA
  rw [Measure.map_apply (f := WithLp.toLp 2) (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurable hA,
    brownianHitting.pi_gaussianReal_eq_withDensity hs.ne', withDensity_apply _ hA',
    withDensity_apply _ hA]
  simp_rw [brownianHitting.prod_gaussianPDF_eq_heatKernel hs]
  rw [← lintegral_indicator hA', ← lintegral_indicator hA]
  have := hmp.lintegral_comp_emb (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurableEmbedding
    (A.indicator fun z : Rd d => ENNReal.ofReal (heatKernel d s z))
  rw [← this]
  rfl

/-- **Subgoal** (Theorem 5.2, Appendix B: Gaussian increments): under `ℙ_x`, for
`0 ≤ s < t ≤ T`, the increment `B(t) - B(s)` has law `p_{t-s}(u) du`, i.e. `N(0, (t-s) I_d)`. -/
theorem hasLaw_increment_heatKernel (x : Rd d) {s t : ℝ} (hs : 0 ≤ s) (hst : s < t)
    (ht : t ≤ T) :
    HasLaw (fun ω => CanonicalWienerSpace.B t ω - CanonicalWienerSpace.B s ω)
      (volume.withDensity fun u : Rd d => ENNReal.ofReal (heatKernel d (t - s) u))
      (CanonicalWienerSpace.P (T := T) x) := by
  obtain ⟨Ω', _, Q, W, hW, hQ, hB, hind, hP⟩ := CanonicalWienerSpace.isLaw_P (T := T) x
  set g : Ω' → CanonicalWienerSpace d T := fun ω' =>
    CanonicalWienerSpace.ofCoords x (fun i t => W i t ω') fun i => hW i ω' with hgdef
  have hg : AEMeasurable g Q := by
    refine CanonicalWienerSpace.aemeasurable_of_aemeasurable_eval fun r => ?_
    simp only [hgdef, CanonicalWienerSpace.ofCoords, ContinuousMap.coe_mk]
    exact aemeasurable_const.add (Finset.aemeasurable_fun_sum _ fun i _ =>
      ((hB i).toIsPreBrownianReal.aemeasurable _).smul_const _)
  have htI : t ∈ Icc 0 T := ⟨hs.trans hst.le, ht⟩
  have hsI : s ∈ Icc 0 T := ⟨hs, hst.le.trans ht⟩
  have hF : Measurable fun ω : CanonicalWienerSpace d T =>
      CanonicalWienerSpace.B t ω - CanonicalWienerSpace.B s ω :=
    (proposition_5_3.measurable_B t).sub (proposition_5_3.measurable_B s)
  set Y : Fin d → Ω' → ℝ := fun i ω' => W i t.toNNReal ω' - W i s.toNNReal ω' with hY
  have hcomp : (fun ω => CanonicalWienerSpace.B t ω - CanonicalWienerSpace.B s ω) ∘ g =
      fun ω' => WithLp.toLp 2 fun i => Y i ω' := by
    funext ω'
    simp only [Function.comp, hgdef]
    rw [lemma_A_1.B_ofCoords _ _ _ htI, lemma_A_1.B_ofCoords _ _ _ hsI, add_sub_add_left_eq_sub,
      ← Finset.sum_sub_distrib]
    ext j
    simp [Rd.basisVec, hY, Finset.sum_apply, Pi.single_apply]
  have hYind : iIndepFun Y Q :=
    hind.comp (fun _ (f : ℝ≥0 → ℝ) => f t.toNNReal - f s.toNNReal)
      fun _ => (measurable_pi_apply _).sub (measurable_pi_apply _)
  have hv : nndist (t.toNNReal : ℝ) (s.toNNReal : ℝ) = (t - s).toNNReal := by
    ext
    simp only [coe_nndist, Real.dist_eq, Real.coe_toNNReal _ htI.1, Real.coe_toNNReal _ hs]
    rw [abs_of_pos (by linarith), Real.coe_toNNReal _ (by linarith)]
  have hYlaw : ∀ i, HasLaw (Y i) (gaussianReal 0 (t - s).toNNReal) Q := by
    intro i
    have h := (hB i).toIsPreBrownianReal.hasLaw_sub t.toNNReal s.toNNReal
    convert h using 2
    exact hv.symm
  have h1 := hYind.hasLaw_pi hYlaw
  have hts : 0 < (t - s).toNNReal := by simpa using hst
  have h2 : HasLaw (fun v : Fin d → ℝ => WithLp.toLp 2 v)
      (volume.withDensity fun u : Rd d => ENNReal.ofReal (heatKernel d (t - s) u))
      (Measure.pi fun _ : Fin d => gaussianReal 0 (t - s).toNNReal) := by
    refine ⟨(MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurable.aemeasurable, ?_⟩
    rw [map_toLp_pi_gaussianReal hts, Real.coe_toNNReal _ (by linarith)]
  have hlaw := h2.comp h1
  rw [hP]
  refine ⟨hF.aemeasurable, ?_⟩
  rw [AEMeasurable.map_map_of_aemeasurable hF.aemeasurable hg, hcomp]
  exact hlaw.map_eq

/-- **Subgoal** (Theorem 5.2, Appendix B: independence of the past and Fubini): under `ℙ_x`,
for `0 ≤ s < t ≤ T`, an `𝓕_s`-measurable `Z` and a measurable `Φ ≥ 0`,
`E_x Φ(Z, B(t) - B(s)) = E_x ∫ p_{t-s}(u) Φ(Z, u) du`. This is the form in which the paper's
conditional expectations `E_x[· | 𝓕_{t_i^n}]` are used. -/
theorem lintegral_past_increment (x : Rd d) {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) (ht : t ≤ T)
    {α : Type*} [MeasurableSpace α] {Z : CanonicalWienerSpace d T → α}
    (hZ : Measurable[IsItoIntegral.naturalSigma d T s] Z) {Φ : α × Rd d → ℝ≥0∞}
    (hΦ : Measurable Φ) :
    ∫⁻ ω, Φ (Z ω, CanonicalWienerSpace.B t ω - CanonicalWienerSpace.B s ω)
        ∂CanonicalWienerSpace.P (T := T) x =
      ∫⁻ ω, (∫⁻ u : Rd d, ENNReal.ofReal (heatKernel d (t - s) u) * Φ (Z ω, u))
        ∂CanonicalWienerSpace.P (T := T) x := by
  have hP := CanonicalWienerSpace.isProbabilityMeasure_P (T := T) x
  set P := CanonicalWienerSpace.P (T := T) x
  set D : CanonicalWienerSpace d T → Rd d := fun ω =>
    CanonicalWienerSpace.B t ω - CanonicalWienerSpace.B s ω with hD
  have hDm : Measurable D :=
    (proposition_5_3.measurable_B t).sub (proposition_5_3.measurable_B s)
  have hZm : Measurable Z := hZ.mono (itoL2.naturalSigma_le s) le_rfl
  have hind : IndepFun Z D P := by
    rw [IndepFun_iff_Indep]
    exact indep_of_indep_of_le_left
      (proposition_5_3.indep_naturalSigma_increment x hs hst.le ht) hZ.comap_le
  have hlaw := hasLaw_increment_heatKernel x hs hst ht
  have hmap : P.map (fun ω => (Z ω, D ω)) = (P.map Z).prod (P.map D) :=
    (indepFun_iff_map_prod_eq_prod_map_map hZm.aemeasurable hDm.aemeasurable).1 hind
  calc ∫⁻ ω, Φ (Z ω, D ω) ∂P = ∫⁻ q, Φ q ∂(P.map fun ω => (Z ω, D ω)) :=
        (lintegral_map hΦ (hZm.prodMk hDm)).symm
    _ = ∫⁻ a, ∫⁻ u, Φ (a, u) ∂(P.map D) ∂(P.map Z) := by
        rw [hmap, lintegral_prod _ hΦ.aemeasurable]
    _ = ∫⁻ a, (∫⁻ u : Rd d, ENNReal.ofReal (heatKernel d (t - s) u) * Φ (a, u)) ∂(P.map Z) := by
        rw [hlaw.map_eq]
        refine lintegral_congr fun a => ?_
        exact lintegral_withDensity_eq_lintegral_mul _ (measurable_heatKernel _)
          (hΦ.comp measurable_prodMk_left)
    _ = _ := by
        rw [lintegral_map _ hZm]
        exact (Measurable.lintegral_prod_right' (((measurable_heatKernel _).comp
          measurable_snd).mul hΦ))

end appendix_B

end WeakPathwiseIto
