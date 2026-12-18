/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache-2.0 license as described in file LICENSE.
-/
module

public import Mathlib
public import WeakPathwiseIto.Appendix.AppendixBDomination

/-!
# Theorem 5.2 (v3), Appendix B: fluctuation of time integrals (alternative proof, toward eq. (41))

For a Borel `G` with `0 ≤ G ≤ K` the differences `D_i = k_i(G) - V_i(G)` of the conditional means
`k_i(G) = ∫_0^{Δt_i} P_u G(b_i) du` and the time integrals `V_i(G) = ∫_{t_i}^{t_{i+1}} G(B(s)) ds` are
orthogonal in `L²(P_x)`, with `E D_i² ≤ E V_i²`. The paper (before eq. (41)) treats the martingale
`∑_i (V_i - k_i)` with a martingale moment inequality; here, after truncating `G` at level
`K_n = |π_n|^{-1}`, plain `L²` orthogonality, Cauchy–Schwarz and Borel–Cantelli suffice.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Set ProbabilityTheory
open scoped ENNReal NNReal

namespace WeakPathwiseIto

namespace appendix_B

variable {d : ℕ} {T : ℝ}

/-- **Subgoal** (Theorem 5.2, Appendix B): `V_i(G)` is `𝓕_{t_{i+1}}`-measurable. -/
theorem measurable_timeIntegral_naturalSigma (π : Partition T) (i : Fin π.m) {G : Rd d → ℝ≥0∞}
    (hG : Measurable G) :
    Measurable[IsItoIntegral.naturalSigma d T (π.right i)] (timeIntegral G π i) := by
  have hb : π.right i ∈ Icc 0 T := π.t_mem i.succ
  have ha : π.left i ∈ Icc 0 T := π.t_mem i.castSucc
  have hT : (0 : ℝ) ≤ T := hb.1.trans hb.2
  let c : ℝ → Icc (0 : ℝ) T := fun r => Set.projIcc 0 T hT (min r (π.right i))
  have hcc : Continuous c := continuous_projIcc.comp (continuous_id.min continuous_const)
  have hcb : ∀ r, ((c r : Icc (0 : ℝ) T) : ℝ) ≤ π.right i := fun r => by
    simp only [c, Set.coe_projIcc]
    exact max_le hb.1 ((min_le_right _ _).trans (min_le_right _ _))
  let _ : MeasurableSpace (CanonicalWienerSpace d T) := IsItoIntegral.naturalSigma d T (π.right i)
  have hmeas : ∀ r, Measurable fun ω : CanonicalWienerSpace d T => ω (c r) := by
    intro r
    have h := itoL2.measurable_B_naturalSigma (d := d) (T := T) (c r).2 (hcb r)
    have he : CanonicalWienerSpace.B (d := d) (T := T) ((c r : Icc (0 : ℝ) T) : ℝ) =
        fun ω => ω (c r) := by
      funext ω; simp [CanonicalWienerSpace.B]
    rwa [he] at h
  have hj : Measurable (Function.uncurry fun (r : ℝ) (ω : CanonicalWienerSpace d T) => ω (c r)) :=
    measurable_uncurry_of_continuous_of_measurable (fun ω => ω.continuous.comp hcc) hmeas
  have hf : Measurable fun q : ℝ × CanonicalWienerSpace d T => G (q.2 (c q.1)) := hG.comp hj
  have hl := hf.lintegral_prod_left' (μ := volume.restrict (Ioc (π.left i) (π.right i)))
  convert hl using 1
  funext ω
  unfold timeIntegral
  refine setLIntegral_congr_fun measurableSet_Ioc (fun r hr => ?_)
  have hr' : r ∈ Icc (0 : ℝ) T := ⟨ha.1.trans hr.1.le, hr.2.trans hb.2⟩
  have hcr : c r = ⟨r, hr'⟩ := by
    apply Subtype.ext
    simp only [c, Set.coe_projIcc]
    rw [min_eq_left hr.2, min_eq_right hr'.2, max_eq_right hr'.1]
  simp only [hcr, CanonicalWienerSpace.B, hr', dite_true]

/-- **Subgoal** (Theorem 5.2, Appendix B): `V_i(G)` is measurable. -/
theorem measurable_timeIntegral (π : Partition T) (i : Fin π.m) {G : Rd d → ℝ≥0∞}
    (hG : Measurable G) : Measurable (timeIntegral G π i) :=
  (measurable_timeIntegral_naturalSigma π i hG).mono (itoL2.naturalSigma_le _) le_rfl

/-- **Subgoal** (Theorem 5.2, Appendix B): `k_i(G)` is `𝓕_u`-measurable for `u ≥ t_i`. -/
theorem measurable_heatMean_naturalSigma (π : Partition T) (i : Fin π.m) {u : ℝ}
    (hu : π.left i ≤ u) {G : Rd d → ℝ≥0∞} (hG : Measurable G) :
    Measurable[IsItoIntegral.naturalSigma d T u] (heatMean G π i) := by
  have hF := (measurable_heatSemigroup_uncurry (d := d) hG).lintegral_prod_left'
    (μ := volume.restrict (Ioc 0 (π.right i - π.left i)))
  exact hF.comp (itoL2.measurable_B_naturalSigma (π.t_mem i.castSucc) hu)

/-- **Subgoal** (Theorem 5.2, Appendix B): `k_i(G)` is measurable. -/
theorem measurable_heatMean (π : Partition T) (i : Fin π.m) {G : Rd d → ℝ≥0∞}
    (hG : Measurable G) : Measurable (heatMean G π i) :=
  (measurable_heatMean_naturalSigma π i le_rfl hG).mono (itoL2.naturalSigma_le _) le_rfl

/-- **Subgoal** (Theorem 5.2, Appendix B): `P_u g ≤ K` when `g ≤ K` (`u > 0`). -/
theorem heatSemigroup_le_const {u : ℝ} (hu : 0 < u) {g : Rd d → ℝ≥0∞} {K : ℝ≥0∞}
    (hgK : ∀ z, g z ≤ K) (y : Rd d) : brownianHitting.heatSemigroup d u g y ≤ K := by
  rw [← lintegral_heatKernel_mul_add]
  calc ∫⁻ v, ENNReal.ofReal (heatKernel d u v) * g (y + v)
      ≤ ∫⁻ v, ENNReal.ofReal (heatKernel d u v) * K :=
        lintegral_mono fun v => mul_le_mul' le_rfl (hgK _)
    _ = (∫⁻ v, ENNReal.ofReal (heatKernel d u v)) * K :=
        lintegral_mul_const _ (measurable_heatKernel u)
    _ = K := by
        have h := (isProbabilityMeasure_incLaw (d := d) hu).measure_univ
        rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h
        rw [h, one_mul]

/-- **Subgoal** (Theorem 5.2, Appendix B): `V_i(G) ≤ K Δt_i` when `G ≤ K`. -/
theorem timeIntegral_le {G : Rd d → ℝ≥0∞} {K : ℝ≥0∞} (hGK : ∀ z, G z ≤ K) (π : Partition T)
    (i : Fin π.m) (ω : CanonicalWienerSpace d T) :
    timeIntegral G π i ω ≤ K * ENNReal.ofReal (π.right i - π.left i) := by
  unfold timeIntegral
  calc ∫⁻ r in Ioc (π.left i) (π.right i), G (CanonicalWienerSpace.B r ω)
      ≤ ∫⁻ r in Ioc (π.left i) (π.right i), K := lintegral_mono fun r => hGK _
    _ = _ := by rw [setLIntegral_const, Real.volume_Ioc]

/-- **Subgoal** (Theorem 5.2, Appendix B): `k_i(G) ≤ K Δt_i` when `G ≤ K`. -/
theorem heatMean_le {G : Rd d → ℝ≥0∞} {K : ℝ≥0∞} (hGK : ∀ z, G z ≤ K) (π : Partition T)
    (i : Fin π.m) (ω : CanonicalWienerSpace d T) :
    heatMean G π i ω ≤ K * ENNReal.ofReal (π.right i - π.left i) := by
  unfold heatMean
  calc ∫⁻ u in Ioc 0 (π.right i - π.left i),
        brownianHitting.heatSemigroup d u G (CanonicalWienerSpace.B (π.left i) ω)
      ≤ ∫⁻ u in Ioc 0 (π.right i - π.left i), K :=
        setLIntegral_mono measurable_const fun u hu => heatSemigroup_le_const hu.1 hGK _
    _ = _ := by rw [setLIntegral_const, Real.volume_Ioc, sub_zero]

section fluct

variable {G : Rd d → ℝ≥0∞} {K : ℝ≥0∞}

/-- The real fluctuation `D_i = k_i(G) - V_i(G)` of the time integral about its conditional mean. -/
def timeFluct (G : Rd d → ℝ≥0∞) (π : Partition T) (i : Fin π.m) (ω : CanonicalWienerSpace d T) :
    ℝ :=
  (heatMean G π i ω).toReal - (timeIntegral G π i ω).toReal

/-- **Subgoal** (Theorem 5.2, Appendix B): `0 ≤ V_i(G) ≤ K Δt_i` in `ℝ`. -/
theorem toReal_timeIntegral_le (hGK : ∀ z, G z ≤ K) (hK : K ≠ ⊤) (π : Partition T) (i : Fin π.m)
    (ω : CanonicalWienerSpace d T) :
    (timeIntegral G π i ω).toReal ≤ (K * ENNReal.ofReal (π.right i - π.left i)).toReal :=
  ENNReal.toReal_mono (ENNReal.mul_ne_top hK ENNReal.ofReal_ne_top) (timeIntegral_le hGK π i ω)

/-- **Subgoal** (Theorem 5.2, Appendix B): `0 ≤ k_i(G) ≤ K Δt_i` in `ℝ`. -/
theorem toReal_heatMean_le (hGK : ∀ z, G z ≤ K) (hK : K ≠ ⊤) (π : Partition T) (i : Fin π.m)
    (ω : CanonicalWienerSpace d T) :
    (heatMean G π i ω).toReal ≤ (K * ENNReal.ofReal (π.right i - π.left i)).toReal :=
  ENNReal.toReal_mono (ENNReal.mul_ne_top hK ENNReal.ofReal_ne_top) (heatMean_le hGK π i ω)

/-- **Subgoal** (Theorem 5.2, Appendix B): `|D_i| ≤ K Δt_i`. -/
theorem abs_timeFluct_le (hGK : ∀ z, G z ≤ K) (hK : K ≠ ⊤) (π : Partition T) (i : Fin π.m)
    (ω : CanonicalWienerSpace d T) :
    |timeFluct G π i ω| ≤ (K * ENNReal.ofReal (π.right i - π.left i)).toReal :=
  abs_sub_le_of_nonneg_of_le ENNReal.toReal_nonneg (toReal_heatMean_le hGK hK π i ω)
    ENNReal.toReal_nonneg (toReal_timeIntegral_le hGK hK π i ω)

/-- **Subgoal** (Theorem 5.2, Appendix B): `E[W V_i] = E[W k_i]` in `ℝ` for
`𝓕_{t_i}`-measurable `W ≥ 0`, `G ≤ K < ∞`. -/
theorem integral_mul_timeIntegral_eq_of_nonneg (x : Rd d) (π : Partition T) (i : Fin π.m)
    {W : CanonicalWienerSpace d T → ℝ}
    (hW : Measurable[IsItoIntegral.naturalSigma d T (π.left i)] W) (hW0 : ∀ ω, 0 ≤ W ω)
    (hG : Measurable G) (hGK : ∀ z, G z ≤ K) (hK : K ≠ ⊤) :
    ∫ ω, W ω * (timeIntegral G π i ω).toReal ∂CanonicalWienerSpace.P (T := T) x =
      ∫ ω, W ω * (heatMean G π i ω).toReal ∂CanonicalWienerSpace.P (T := T) x := by
  have hWm : Measurable W := hW.mono (itoL2.naturalSigma_le _) le_rfl
  have hc : K * ENNReal.ofReal (π.right i - π.left i) ≠ ⊤ :=
    ENNReal.mul_ne_top hK ENNReal.ofReal_ne_top
  have hVt : ∀ ω, timeIntegral G π i ω ≠ ⊤ := fun ω =>
    ne_top_of_le_ne_top hc (timeIntegral_le hGK π i ω)
  have hkt : ∀ ω, heatMean G π i ω ≠ ⊤ := fun ω => ne_top_of_le_ne_top hc (heatMean_le hGK π i ω)
  rw [integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall fun ω => mul_nonneg (hW0 ω) ENNReal.toReal_nonneg)
      (hWm.mul (measurable_timeIntegral π i hG).ennreal_toReal).aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall fun ω => mul_nonneg (hW0 ω) ENNReal.toReal_nonneg)
      (hWm.mul (measurable_heatMean π i hG).ennreal_toReal).aestronglyMeasurable]
  congr 1
  have h := lintegral_mul_timeIntegral_eq x π i (Z := fun ω => ENNReal.ofReal (W ω))
    hW.ennreal_ofReal hG
  simp_rw [ENNReal.ofReal_mul (hW0 _), ENNReal.ofReal_toReal (hVt _),
    ENNReal.ofReal_toReal (hkt _)]
  exact h

/-- **Subgoal** (Theorem 5.2, Appendix B): `E[Z V_i] = E[Z k_i]` in `ℝ` for bounded
`𝓕_{t_i}`-measurable `Z`, `G ≤ K < ∞`. -/
theorem integral_mul_timeIntegral_eq_real (x : Rd d) (π : Partition T) (i : Fin π.m)
    {Z : CanonicalWienerSpace d T → ℝ}
    (hZ : Measurable[IsItoIntegral.naturalSigma d T (π.left i)] Z) {C : ℝ}
    (hZC : ∀ ω, |Z ω| ≤ C) (hG : Measurable G) (hGK : ∀ z, G z ≤ K) (hK : K ≠ ⊤) :
    ∫ ω, Z ω * (timeIntegral G π i ω).toReal ∂CanonicalWienerSpace.P (T := T) x =
      ∫ ω, Z ω * (heatMean G π i ω).toReal ∂CanonicalWienerSpace.P (T := T) x := by
  have hP := CanonicalWienerSpace.isProbabilityMeasure_P (T := T) x
  set c := (K * ENNReal.ofReal (π.right i - π.left i)).toReal
  have hint : ∀ W : CanonicalWienerSpace d T → ℝ, Measurable W → (∀ ω, |W ω| ≤ C) →
      ∀ A : CanonicalWienerSpace d T → ℝ≥0∞, Measurable A → (∀ ω, (A ω).toReal ≤ c) →
      Integrable (fun ω => W ω * (A ω).toReal) (CanonicalWienerSpace.P (T := T) x) :=
    fun W hW hWC A hA hAc => Integrable.of_bound (hW.mul hA.ennreal_toReal).aestronglyMeasurable
      (C * c) (Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
        exact mul_le_mul (hWC ω) (hAc ω) ENNReal.toReal_nonneg ((abs_nonneg _).trans (hWC ω)))
  have hpos : Measurable[IsItoIntegral.naturalSigma d T (π.left i)] fun ω => max (Z ω) 0 :=
    hZ.max measurable_const
  have hneg : Measurable[IsItoIntegral.naturalSigma d T (π.left i)] fun ω => max (-Z ω) 0 :=
    hZ.neg.max measurable_const
  have hposm := hpos.mono (itoL2.naturalSigma_le _) le_rfl
  have hnegm := hneg.mono (itoL2.naturalSigma_le _) le_rfl
  have hbp : ∀ ω, |max (Z ω) 0| ≤ C := fun ω => by
    have h := abs_le.1 (hZC ω); have hC := (abs_nonneg _).trans (hZC ω)
    exact abs_le.2 ⟨by linarith [le_max_right (Z ω) 0], max_le h.2 hC⟩
  have hbn : ∀ ω, |max (-Z ω) 0| ≤ C := fun ω => by
    have h := abs_le.1 (hZC ω); have hC := (abs_nonneg _).trans (hZC ω)
    exact abs_le.2 ⟨by linarith [le_max_right (-Z ω) 0], max_le (by linarith) hC⟩
  have hsplit : ∀ A : CanonicalWienerSpace d T → ℝ≥0∞, (fun ω => Z ω * (A ω).toReal) =
      fun ω => max (Z ω) 0 * (A ω).toReal - max (-Z ω) 0 * (A ω).toReal := by
    intro A; funext ω; rw [← sub_mul, max_zero_sub_eq_self]
  have hVm := measurable_timeIntegral π i hG
  have hkm := measurable_heatMean π i hG
  have hVc := toReal_timeIntegral_le hGK hK π i
  have hkc := toReal_heatMean_le hGK hK π i
  rw [hsplit, hsplit, integral_sub (hint _ hposm hbp _ hVm hVc) (hint _ hnegm hbn _ hVm hVc),
    integral_sub (hint _ hposm hbp _ hkm hkc) (hint _ hnegm hbn _ hkm hkc),
    integral_mul_timeIntegral_eq_of_nonneg x π i hpos (fun _ => le_max_right _ _) hG hGK hK,
    integral_mul_timeIntegral_eq_of_nonneg x π i hneg (fun _ => le_max_right _ _) hG hGK hK]

/-- **Subgoal** (Theorem 5.2, Appendix B): `D_i` is `𝓕_{t_{i+1}}`-measurable. -/
theorem measurable_timeFluct_naturalSigma (π : Partition T) (i : Fin π.m) {u : ℝ}
    (hu : π.right i ≤ u) (hG : Measurable G) :
    Measurable[IsItoIntegral.naturalSigma d T u] (timeFluct G π i) :=
  (measurable_heatMean_naturalSigma π i ((π.left_lt_right i).le.trans hu) hG).ennreal_toReal.sub
    ((measurable_timeIntegral_naturalSigma π i hG).mono (itoL2.naturalSigma_mono hu)
      le_rfl).ennreal_toReal

/-- **Subgoal** (Theorem 5.2, Appendix B): `D_i` is measurable. -/
theorem measurable_timeFluct (π : Partition T) (i : Fin π.m) (hG : Measurable G) :
    Measurable (timeFluct G π i) :=
  (measurable_timeFluct_naturalSigma π i le_rfl hG).mono (itoL2.naturalSigma_le _) le_rfl

/-- **Subgoal** (Theorem 5.2, Appendix B, orthogonality): `E[D_i D_j] = 0` for `i < j`. -/
theorem integral_timeFluct_mul_timeFluct (x : Rd d) (π : Partition T) {i j : Fin π.m}
    (hij : i < j) (hG : Measurable G) (hGK : ∀ z, G z ≤ K) (hK : K ≠ ⊤) :
    ∫ ω, timeFluct G π i ω * timeFluct G π j ω ∂CanonicalWienerSpace.P (T := T) x = 0 := by
  have hP := CanonicalWienerSpace.isProbabilityMeasure_P (T := T) x
  have hle : π.right i ≤ π.left j := π.strictMono.monotone (Fin.succ_le_castSucc_iff.2 hij)
  have hZ := measurable_timeFluct_naturalSigma π i hle hG
  have hZm := measurable_timeFluct π i hG
  set C := (K * ENNReal.ofReal (π.right i - π.left i)).toReal
  set c := (K * ENNReal.ofReal (π.right j - π.left j)).toReal
  have hZC : ∀ ω, |timeFluct G π i ω| ≤ C := abs_timeFluct_le hGK hK π i
  have hint : ∀ A : CanonicalWienerSpace d T → ℝ≥0∞, Measurable A → (∀ ω, (A ω).toReal ≤ c) →
      Integrable (fun ω => timeFluct G π i ω * (A ω).toReal) (CanonicalWienerSpace.P (T := T) x) :=
    fun A hA hAc => Integrable.of_bound (hZm.mul hA.ennreal_toReal).aestronglyMeasurable
      (C * c) (Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
        exact mul_le_mul (hZC ω) (hAc ω) ENNReal.toReal_nonneg ((abs_nonneg _).trans (hZC ω)))
  have he : (fun ω => timeFluct G π i ω * timeFluct G π j ω) = fun ω =>
      timeFluct G π i ω * (heatMean G π j ω).toReal -
        timeFluct G π i ω * (timeIntegral G π j ω).toReal := by
    funext ω; unfold timeFluct; ring
  rw [he, integral_sub (hint _ (measurable_heatMean π j hG) (toReal_heatMean_le hGK hK π j))
    (hint _ (measurable_timeIntegral π j hG) (toReal_timeIntegral_le hGK hK π j)),
    integral_mul_timeIntegral_eq_real x π j hZ hZC hG hGK hK, sub_self]

/-- **Subgoal** (Theorem 5.2, Appendix B): `E D_i² ≤ E V_i²` (since `E[k_i V_i] = E k_i²`). -/
theorem integral_timeFluct_sq_le (x : Rd d) (π : Partition T) (i : Fin π.m)
    (hG : Measurable G) (hGK : ∀ z, G z ≤ K) (hK : K ≠ ⊤) :
    ∫ ω, timeFluct G π i ω ^ 2 ∂CanonicalWienerSpace.P (T := T) x ≤
      ∫ ω, (timeIntegral G π i ω).toReal ^ 2 ∂CanonicalWienerSpace.P (T := T) x := by
  have hP := CanonicalWienerSpace.isProbabilityMeasure_P (T := T) x
  set c := (K * ENNReal.ofReal (π.right i - π.left i)).toReal
  have hVm := (measurable_timeIntegral π i hG).ennreal_toReal
  have hkm := (measurable_heatMean π i hG).ennreal_toReal
  have hk := (measurable_heatMean_naturalSigma π i le_rfl hG).ennreal_toReal
  have hVc : ∀ ω, |(timeIntegral G π i ω).toReal| ≤ c := fun ω => by
    rw [abs_of_nonneg ENNReal.toReal_nonneg]; exact toReal_timeIntegral_le hGK hK π i ω
  have hkc : ∀ ω, |(heatMean G π i ω).toReal| ≤ c := fun ω => by
    rw [abs_of_nonneg ENNReal.toReal_nonneg]; exact toReal_heatMean_le hGK hK π i ω
  have hI : ∀ f g : CanonicalWienerSpace d T → ℝ, Measurable f → Measurable g →
      (∀ ω, |f ω| ≤ c) → (∀ ω, |g ω| ≤ c) →
      Integrable (fun ω => f ω * g ω) (CanonicalWienerSpace.P (T := T) x) :=
    fun f g hf hg hfc hgc => Integrable.of_bound (hf.mul hg).aestronglyMeasurable (c * c)
      (Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (hfc ω) (hgc ω) (abs_nonneg _) ((abs_nonneg _).trans (hfc ω)))
  have hVV := hI _ _ hVm hVm hVc hVc
  have hkk := hI _ _ hkm hkm hkc hkc
  have hkV := hI _ _ hkm hVm hkc hVc
  have hcross := integral_mul_timeIntegral_eq_real x π i hk hkc hG hGK hK
  have he : (fun ω => timeFluct G π i ω ^ 2) = fun ω =>
      ((timeIntegral G π i ω).toReal * (timeIntegral G π i ω).toReal -
        (heatMean G π i ω).toReal * (heatMean G π i ω).toReal) +
      2 * ((heatMean G π i ω).toReal * (heatMean G π i ω).toReal -
        (heatMean G π i ω).toReal * (timeIntegral G π i ω).toReal) := by
    funext ω; unfold timeFluct; ring
  have he2 : (fun ω => (timeIntegral G π i ω).toReal ^ 2) = fun ω =>
      (timeIntegral G π i ω).toReal * (timeIntegral G π i ω).toReal := by
    funext ω; ring
  have hA : Integrable (fun ω => (timeIntegral G π i ω).toReal * (timeIntegral G π i ω).toReal -
      (heatMean G π i ω).toReal * (heatMean G π i ω).toReal) (CanonicalWienerSpace.P (T := T) x) :=
    hVV.sub hkk
  have hB : Integrable (fun ω => 2 * ((heatMean G π i ω).toReal * (heatMean G π i ω).toReal -
      (heatMean G π i ω).toReal * (timeIntegral G π i ω).toReal))
      (CanonicalWienerSpace.P (T := T) x) := (hkk.sub hkV).const_mul 2
  rw [he, he2, integral_add hA hB, integral_const_mul,
    integral_sub hkk hkV, integral_sub hVV hkk, hcross, sub_self, mul_zero, add_zero]
  have h0 : 0 ≤ ∫ ω, (heatMean G π i ω).toReal * (heatMean G π i ω).toReal
      ∂CanonicalWienerSpace.P (T := T) x := integral_nonneg fun ω => mul_self_nonneg _
  linarith

end fluct

section main

/-- **Subgoal** (Theorem 5.2, Appendix B, Cauchy–Schwarz on a set of times):
`(∫_s f)² ≤ |s| ∫_s f²`. -/
theorem sq_setLIntegral_le {s : Set ℝ} {f : ℝ → ℝ≥0∞} (hf : AEMeasurable f (volume.restrict s)) :
    (∫⁻ r in s, f r) ^ 2 ≤ volume s * ∫⁻ r in s, f r ^ 2 := by
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict s) Real.HolderConjugate.two_two hf
    (aemeasurable_const (b := (1 : ℝ≥0∞)))
  simp only [Pi.mul_apply, mul_one, ENNReal.one_rpow, lintegral_const, Measure.restrict_apply_univ,
    one_mul] at h
  refine (pow_le_pow_left' h 2).trans (le_of_eq ?_)
  rw [mul_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_natCast (volume s ^ (1 / 2 : ℝ)),
    ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
  norm_num
  rw [mul_comm]

/-- **Subgoal** (Theorem 5.2, Appendix B): `E V_i(G)² ≤ Δt_i E V_i(G²)` (Cauchy–Schwarz). -/
theorem lintegral_timeIntegral_sq_le (x : Rd d) (π : Partition T) (i : Fin π.m)
    {G : Rd d → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ ω, timeIntegral G π i ω ^ 2 ∂CanonicalWienerSpace.P (T := T) x ≤
      ENNReal.ofReal (π.right i - π.left i) *
        ∫⁻ ω, timeIntegral (fun z => G z ^ 2) π i ω ∂CanonicalWienerSpace.P (T := T) x := by
  have hT : (0 : ℝ) ≤ T := (π.t_mem i.succ).1.trans (π.t_mem i.succ).2
  have hBu := brownianHitting.measurable_B_uncurry (d := d) hT
  rw [← lintegral_const_mul _ (measurable_timeIntegral π i (hG.pow_const 2))]
  refine lintegral_mono fun ω => ?_
  unfold timeIntegral
  have h := sq_setLIntegral_le (s := Ioc (π.left i) (π.right i))
    (f := fun r => G (CanonicalWienerSpace.B r ω))
    (hG.comp (hBu.comp (measurable_id.prodMk measurable_const))).aemeasurable
  rwa [Real.volume_Ioc] at h

/-- **Subgoal** (Theorem 5.2, Appendix B, alternative proof): for `0 ≤ G ≤ K < ∞`,
`E(∑_i D_i)² ≤ |π| ∫_0^T P_s(G²)(x) ds` (orthogonality, `E D_i² ≤ E V_i²`, Cauchy–Schwarz). -/
theorem lintegral_sq_sum_timeFluct_le (x : Rd d) (π : Partition T) {G : Rd d → ℝ≥0∞}
    {K : ℝ≥0∞} (hG : Measurable G) (hGK : ∀ z, G z ≤ K) (hK : K ≠ ⊤) :
    ∫⁻ ω, ENNReal.ofReal ((∑ i, timeFluct G π i ω) ^ 2) ∂CanonicalWienerSpace.P (T := T) x ≤
      ENNReal.ofReal π.mesh *
        ∫⁻ s in Ioc 0 T, brownianHitting.heatSemigroup d s (fun z => G z ^ 2) x := by
  have hP := CanonicalWienerSpace.isProbabilityMeasure_P (T := T) x
  set P := CanonicalWienerSpace.P (T := T) x
  have hT : (0 : ℝ) ≤ T := (π.t_mem 0).1.trans (π.t_mem 0).2
  set c : Fin π.m → ℝ := fun i => (K * ENNReal.ofReal (π.right i - π.left i)).toReal
  have hint : ∀ i j, Integrable (fun ω => timeFluct G π i ω * timeFluct G π j ω) P := fun i j =>
    Integrable.of_bound ((measurable_timeFluct π i hG).mul
      (measurable_timeFluct π j hG)).aestronglyMeasurable (c i * c j)
      (Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (abs_timeFluct_le hGK hK π i ω) (abs_timeFluct_le hGK hK π j ω)
          (abs_nonneg _) ((abs_nonneg _).trans (abs_timeFluct_le hGK hK π i ω)))
  have hint2 : Integrable (fun ω => (∑ i, timeFluct G π i ω) ^ 2) P := by
    simp_rw [sq, Finset.sum_mul_sum]
    exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hint i j
  have hsq : ∫ ω, (∑ i, timeFluct G π i ω) ^ 2 ∂P = ∑ i, ∫ ω, timeFluct G π i ω ^ 2 ∂P := by
    simp_rw [sq, Finset.sum_mul_sum]
    rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => hint i j)]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [integral_finsetSum _ (fun j _ => hint i j), Finset.sum_eq_single i]
    · intro j _ hji
      rcases lt_or_gt_of_ne hji with h | h
      · simp_rw [mul_comm (timeFluct G π i _)]
        exact integral_timeFluct_mul_timeFluct x π h hG hGK hK
      · exact integral_timeFluct_mul_timeFluct x π h hG hGK hK
    · intro hi'
      exact absurd (Finset.mem_univ i) hi'
  have hVsq : ∀ i, Integrable (fun ω => (timeIntegral G π i ω).toReal ^ 2) P := fun i =>
    Integrable.of_bound ((measurable_timeIntegral π i hG).ennreal_toReal.pow_const 2).aestronglyMeasurable
      (c i ^ 2) (Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ ENNReal.toReal_nonneg (toReal_timeIntegral_le hGK hK π i ω) 2)
  have hVt : ∀ i ω, timeIntegral G π i ω ≠ ⊤ := fun i ω =>
    ne_top_of_le_ne_top (ENNReal.mul_ne_top hK ENNReal.ofReal_ne_top) (timeIntegral_le hGK π i ω)
  have hG2 : Measurable fun z => G z ^ 2 := hG.pow_const 2
  calc ∫⁻ ω, ENNReal.ofReal ((∑ i, timeFluct G π i ω) ^ 2) ∂P
      = ENNReal.ofReal (∫ ω, (∑ i, timeFluct G π i ω) ^ 2 ∂P) :=
        (ofReal_integral_eq_lintegral_ofReal hint2
          (Eventually.of_forall fun _ => sq_nonneg _)).symm
    _ ≤ ENNReal.ofReal (∑ i, ∫ ω, (timeIntegral G π i ω).toReal ^ 2 ∂P) := by
        rw [hsq]
        exact ENNReal.ofReal_le_ofReal (Finset.sum_le_sum fun i _ =>
          integral_timeFluct_sq_le x π i hG hGK hK)
    _ = ∑ i, ∫⁻ ω, timeIntegral G π i ω ^ 2 ∂P := by
        rw [ENNReal.ofReal_sum_of_nonneg fun i _ => integral_nonneg fun _ => sq_nonneg _]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [ofReal_integral_eq_lintegral_ofReal (hVsq i)
          (Eventually.of_forall fun _ => sq_nonneg _)]
        refine lintegral_congr fun ω => ?_
        rw [ENNReal.ofReal_pow ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (hVt i ω)]
    _ ≤ ∑ i, ENNReal.ofReal π.mesh * ∫⁻ ω, timeIntegral (fun z => G z ^ 2) π i ω ∂P :=
        Finset.sum_le_sum fun i _ => (lintegral_timeIntegral_sq_le x π i hG).trans
          (mul_le_mul' (ENNReal.ofReal_le_ofReal (π.gap_le_mesh i)) le_rfl)
    _ = ENNReal.ofReal π.mesh * ∫⁻ ω, ∑ i, timeIntegral (fun z => G z ^ 2) π i ω ∂P := by
        rw [← Finset.mul_sum,
          lintegral_finsetSum' _ fun i _ => (measurable_timeIntegral π i hG2).aemeasurable]
    _ ≤ ENNReal.ofReal π.mesh *
          ∫⁻ ω, (∫⁻ r in Ioc 0 T, G (CanonicalWienerSpace.B r ω) ^ 2) ∂P :=
        mul_le_mul' le_rfl (lintegral_mono fun ω => sum_timeIntegral_le _ π ω)
    _ = _ := by rw [lintegral_timeIntegral_eq x hT hG2]

/-- **Subgoal** (Theorem 5.2, Appendix B): `min(y, K)² ≤ K^{2-r} y^r` for `0 ≤ r ≤ 2`. -/
theorem min_sq_le_rpow {r : ℝ} (hr0 : 0 ≤ r) (hr2 : r ≤ 2) (K y : ℝ≥0∞) :
    min y K ^ 2 ≤ K ^ (2 - r) * y ^ r := by
  rcases le_total y K with hy | hy
  · rw [min_eq_left hy]
    calc y ^ 2 = y ^ (2 - r) * y ^ r := by
          rw [← ENNReal.rpow_add_of_nonneg (x := y) (2 - r) r (by linarith) hr0, sub_add_cancel,
            ENNReal.rpow_two]
      _ ≤ K ^ (2 - r) * y ^ r := mul_le_mul' (ENNReal.rpow_le_rpow hy (by linarith)) le_rfl
  · rw [min_eq_right hy]
    calc K ^ 2 = K ^ (2 - r) * K ^ r := by
          rw [← ENNReal.rpow_add_of_nonneg (x := K) (2 - r) r (by linarith) hr0, sub_add_cancel,
            ENNReal.rpow_two]
      _ ≤ K ^ (2 - r) * y ^ r := mul_le_mul' le_rfl (ENNReal.rpow_le_rpow hy hr0)

/-- **Subgoal** (Theorem 5.2, Appendix B, alternative proof, bounded part of the time-integral
comparison): truncate `G` at levels `K_n < ∞` with `∑_n |π_n| K_n^{2-r} < ∞` (e.g. `K_n = |π_n|^{-1}`
under eq. (16)). If `∫_0^T P_s(G^r)(x) ds < ∞`, then `P_x`-a.s.
`∑_i (k_i(G ∧ K_n) - V_i(G ∧ K_n)) → 0`. -/
theorem ae_tendsto_sum_timeFluct_min (x : Rd d) (π : ℕ → Partition T) {r : ℝ} (hr0 : 0 ≤ r)
    (hr2 : r ≤ 2) {K : ℕ → ℝ≥0∞} (hKt : ∀ n, K n ≠ ⊤)
    (hK : ∑' n, ENNReal.ofReal (π n).mesh * K n ^ (2 - r) ≠ ∞) {G : Rd d → ℝ≥0∞}
    (hG : Measurable G)
    (hU : ∫⁻ s in Ioc 0 T, brownianHitting.heatSemigroup d s (fun z => G z ^ r) x ≠ ∞) :
    ∀ᵐ ω ∂CanonicalWienerSpace.P (T := T) x,
      Tendsto (fun n => ∑ i, timeFluct (fun z => min (G z) (K n)) (π n) i ω) atTop (𝓝 0) := by
  set P := CanonicalWienerSpace.P (T := T) x
  set U := ∫⁻ s in Ioc 0 T, brownianHitting.heatSemigroup d s (fun z => G z ^ r) x
  have hGn : ∀ n, Measurable fun z => min (G z) (K n) := fun n => hG.min measurable_const
  set A : ℕ → CanonicalWienerSpace d T → ℝ≥0∞ := fun n ω =>
    ENNReal.ofReal ((∑ i, timeFluct (fun z => min (G z) (K n)) (π n) i ω) ^ 2) with hA
  have hAm : ∀ n, Measurable (A n) := fun n =>
    ((Finset.measurable_sum _ fun i _ => measurable_timeFluct (π n) i (hGn n)).pow_const
      2).ennreal_ofReal
  have hle : ∀ n, ∫⁻ ω, A n ω ∂P ≤ ENNReal.ofReal (π n).mesh * K n ^ (2 - r) * U := by
    intro n
    have hKr : K n ^ (2 - r) ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by linarith) (hKt n)
    refine (lintegral_sq_sum_timeFluct_le x (π n) (hGn n) (fun z => min_le_right _ _)
      (hKt n)).trans ?_
    rw [mul_assoc]
    refine mul_le_mul' le_rfl ?_
    calc ∫⁻ s in Ioc 0 T, brownianHitting.heatSemigroup d s (fun z => min (G z) (K n) ^ 2) x
        ≤ ∫⁻ s in Ioc 0 T, K n ^ (2 - r) *
            brownianHitting.heatSemigroup d s (fun z => G z ^ r) x := by
          refine lintegral_mono fun s => ?_
          unfold brownianHitting.heatSemigroup
          rw [← lintegral_const_mul' _ _ hKr]
          exact lintegral_mono fun z => by
            rw [mul_left_comm]
            exact mul_le_mul' le_rfl (min_sq_le_rpow hr0 hr2 _ _)
      _ = K n ^ (2 - r) * U := lintegral_const_mul' _ _ hKr
  have hZ : ∀ᵐ ω ∂P, Tendsto (fun n => A n ω) atTop (𝓝 0) := by
    refine ae_tendsto_zero_of_tsum_lintegral_lt_top (fun n => (hAm n).aemeasurable) ?_
    calc ∑' n, ∫⁻ ω, A n ω ∂P ≤ ∑' n, ENNReal.ofReal (π n).mesh * K n ^ (2 - r) * U :=
          ENNReal.tsum_le_tsum hle
      _ = (∑' n, ENNReal.ofReal (π n).mesh * K n ^ (2 - r)) * U := ENNReal.tsum_mul_right
      _ < ∞ := ENNReal.mul_lt_top (lt_top_iff_ne_top.2 hK) (lt_top_iff_ne_top.2 hU)
  filter_upwards [hZ] with ω hω
  have h1 : Tendsto (fun n => Real.sqrt (A n ω).toReal) atTop (𝓝 0) := by
    have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hω
    simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto 0).comp this
  refine squeeze_zero_norm (fun n => le_of_eq ?_) h1
  rw [Real.norm_eq_abs, hA]
  dsimp only
  rw [ENNReal.toReal_ofReal (sq_nonneg _), Real.sqrt_sq_eq_abs]

end main

section limsup

/-- **Subgoal** (Theorem 5.2, Appendix B): `k_i` is additive in `G`. -/
theorem heatMean_add {f g : Rd d → ℝ≥0∞} (hf : Measurable f) (π : Partition T)
    (i : Fin π.m) (ω : CanonicalWienerSpace d T) :
    heatMean (fun z => f z + g z) π i ω = heatMean f π i ω + heatMean g π i ω := by
  have hP : ∀ (u : ℝ) (y : Rd d), brownianHitting.heatSemigroup d u (fun z => f z + g z) y =
      brownianHitting.heatSemigroup d u f y + brownianHitting.heatSemigroup d u g y := by
    intro u y
    unfold brownianHitting.heatSemigroup
    simp_rw [mul_add]
    exact lintegral_add_left
      (((measurable_heatKernel u).comp (measurable_id.sub measurable_const)).mul hf) _
  unfold heatMean
  simp_rw [hP]
  exact lintegral_add_left ((measurable_heatSemigroup_uncurry (d := d) hf).comp
    (measurable_id.prodMk measurable_const)) _

/-- **Subgoal** (Theorem 5.2, Appendix B): `k_i` is monotone in `G`. -/
theorem heatMean_mono {f g : Rd d → ℝ≥0∞} (hfg : ∀ z, f z ≤ g z) (π : Partition T)
    (i : Fin π.m) (ω : CanonicalWienerSpace d T) : heatMean f π i ω ≤ heatMean g π i ω := by
  unfold heatMean brownianHitting.heatSemigroup
  exact lintegral_mono fun u => lintegral_mono fun z => mul_le_mul' le_rfl (hfg z)

/-- **Subgoal** (Theorem 5.2, Appendix B, alternative proof: `∑_i k_i(G)` is asymptotically dominated
by the occupation integral). Let `1 ≤ r ≤ 2`, truncation levels `K_n ∈ (0, ∞)` with
`∑_n K_n^{1-r} < ∞` and `∑_n |π_n| K_n^{2-r} < ∞`, and `∫_0^T P_s(G^r)(x) ds < ∞`. Then `P_x`-a.s.
`limsup_n ∑_i k_i(G) ≤ ∫_0^T G(B(s)) ds`. -/
theorem ae_limsup_sum_heatMean_le (x : Rd d) (hT : 0 ≤ T) (π : ℕ → Partition T) {r : ℝ}
    (hr1 : 1 ≤ r) (hr2 : r ≤ 2) {K : ℕ → ℝ≥0∞} (hK0 : ∀ n, K n ≠ 0) (hKt : ∀ n, K n ≠ ⊤)
    (hK1 : ∑' n, K n ^ (1 - r) ≠ ∞) (hK2 : ∑' n, ENNReal.ofReal (π n).mesh * K n ^ (2 - r) ≠ ∞)
    {G : Rd d → ℝ≥0∞} (hG : Measurable G)
    (hU : ∫⁻ s in Ioc 0 T, brownianHitting.heatSemigroup d s (fun z => G z ^ r) x ≠ ∞) :
    ∀ᵐ ω ∂CanonicalWienerSpace.P (T := T) x,
      limsup (fun n => ∑ i, heatMean G (π n) i ω) atTop ≤
        ∫⁻ s in Ioc 0 T, G (CanonicalWienerSpace.B s ω) := by
  filter_upwards [ae_tendsto_sum_timeFluct_min x π (by linarith) hr2 hKt hK2 hG hU,
    ae_tendsto_sum_heatMean_tsub x hT π hr1 hK0 hKt hK1 hG hU] with ω hD hE
  set I := ∫⁻ s in Ioc 0 T, G (CanonicalWienerSpace.B s ω)
  have hbound : ∀ n, ∑ i, heatMean G (π n) i ω ≤
      ENNReal.ofReal (∑ i, timeFluct (fun z => min (G z) (K n)) (π n) i ω) + I +
        ∑ i, heatMean (fun z => G z - K n) (π n) i ω := by
    intro n
    set Gm : Rd d → ℝ≥0∞ := fun z => min (G z) (K n)
    have hGm : Measurable Gm := hG.min measurable_const
    have hkt : ∀ i, heatMean Gm (π n) i ω ≠ ⊤ := fun i =>
      ne_top_of_le_ne_top (ENNReal.mul_ne_top (hKt n) ENNReal.ofReal_ne_top)
        (heatMean_le (fun z => min_le_right _ _) (π n) i ω)
    have hVt : ∀ i, timeIntegral Gm (π n) i ω ≠ ⊤ := fun i =>
      ne_top_of_le_ne_top (ENNReal.mul_ne_top (hKt n) ENNReal.ofReal_ne_top)
        (timeIntegral_le (fun z => min_le_right _ _) (π n) i ω)
    have h1 : ∀ i, heatMean G (π n) i ω ≤ heatMean Gm (π n) i ω +
        heatMean (fun z => G z - K n) (π n) i ω := fun i => by
      rw [← heatMean_add (f := Gm) (g := fun z => G z - K n) hGm]
      refine heatMean_mono (fun z => ?_) (π n) i ω
      show G z ≤ min (G z) (K n) + (G z - K n)
      rcases le_total (G z) (K n) with h | h
      · rw [min_eq_left h]; exact le_self_add
      · rw [min_eq_right h, add_tsub_cancel_of_le h]
    have h2 : ∑ i, heatMean Gm (π n) i ω ≤
        ENNReal.ofReal (∑ i, timeFluct Gm (π n) i ω) + ∑ i, timeIntegral Gm (π n) i ω := by
      have e1 : ∑ i, heatMean Gm (π n) i ω =
          ENNReal.ofReal (∑ i, (heatMean Gm (π n) i ω).toReal) := by
        rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => ENNReal.toReal_nonneg]
        exact Finset.sum_congr rfl fun i _ => (ENNReal.ofReal_toReal (hkt i)).symm
      have e2 : ∑ i, timeIntegral Gm (π n) i ω =
          ENNReal.ofReal (∑ i, (timeIntegral Gm (π n) i ω).toReal) := by
        rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => ENNReal.toReal_nonneg]
        exact Finset.sum_congr rfl fun i _ => (ENNReal.ofReal_toReal (hVt i)).symm
      have e3 : ∑ i, (heatMean Gm (π n) i ω).toReal =
          ∑ i, timeFluct Gm (π n) i ω + ∑ i, (timeIntegral Gm (π n) i ω).toReal := by
        unfold timeFluct; rw [Finset.sum_sub_distrib]; ring
      rw [e1, e2, e3]
      exact ENNReal.ofReal_add_le
    have h3 : ∑ i, timeIntegral Gm (π n) i ω ≤ I :=
      (sum_timeIntegral_le Gm (π n) ω).trans (lintegral_mono fun s => min_le_left _ _)
    calc ∑ i, heatMean G (π n) i ω
        ≤ ∑ i, (heatMean Gm (π n) i ω + heatMean (fun z => G z - K n) (π n) i ω) :=
          Finset.sum_le_sum fun i _ => h1 i
      _ = ∑ i, heatMean Gm (π n) i ω + ∑ i, heatMean (fun z => G z - K n) (π n) i ω :=
          Finset.sum_add_distrib
      _ ≤ _ := add_le_add (h2.trans (add_le_add le_rfl h3)) le_rfl
  have hR : Tendsto (fun n => ENNReal.ofReal (∑ i, timeFluct (fun z => min (G z) (K n)) (π n) i ω) +
      I + ∑ i, heatMean (fun z => G z - K n) (π n) i ω) atTop (𝓝 (ENNReal.ofReal 0 + I + 0)) :=
    ((ENNReal.tendsto_ofReal hD).add tendsto_const_nhds).add hE
  rw [ENNReal.ofReal_zero, zero_add, add_zero] at hR
  exact (limsup_le_limsup (Eventually.of_forall hbound)).trans (le_of_eq hR.limsup_eq)

end limsup

end appendix_B

end WeakPathwiseIto
