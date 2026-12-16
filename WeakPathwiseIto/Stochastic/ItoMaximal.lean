/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache-2.0 license as described in file LICENSE.
-/
module

public import Mathlib
public import WeakPathwiseIto.Stochastic.GeneralLocalIto

/-! # Maximal inequalities for the Itô integral

* Doob's weak-type inequality for continuous `L²` Itô integrals:
  `ε P(sup_{t ≤ T} |I(t)| > ε) ≤ E |I(T)|` (`meas_sup_gt_le`).
* A Lenglart-type energy bound: `E[1_{sup_{t ≤ T} |I(t)| ≤ ε} ∫_0^T |H|²] ≤ ε²`
  (`lintegral_indicator_energy_le`), by discrete stopping on dyadic grids.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Set ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace

namespace WeakPathwiseIto

namespace itoMaximal

open itoL2 itoIncrement

variable {d : ℕ} {T : ℝ}

/-- **Subgoal** (Itô infrastructure for Prop. 5.4, maximal and energy bounds): Doob's weak-type inequality on a finite grid. -/
theorem meas_sup_finite_le (x : Rd d) {H : ℝ → CanonicalWienerSpace d T → Rd d}
    {I : ℝ → CanonicalWienerSpace d T → ℝ}
    (hI : ∀ t ∈ Icc 0 T, IsL2ItoIntegral x H t (I t)) {N : ℕ} {r : Fin (N + 1) → ℝ}
    (hr : Monotone r) (hr0 : 0 ≤ r 0) (hrT : r (Fin.last N) ≤ T) (ε : ℝ≥0) :
    (ε : ℝ≥0∞) * CanonicalWienerSpace.P (T := T) x {ω | (ε : ℝ≥0∞) ≤ ⨆ j, ‖I (r j) ω‖ₑ} ≤
      ∫⁻ ω, ‖I (r (Fin.last N)) ω‖ₑ ∂CanonicalWienerSpace.P (T := T) x := by
  have _inst := CanonicalWienerSpace.isProbabilityMeasure_P (T := T) x
  set P := CanonicalWienerSpace.P (T := T) x
  obtain ⟨𝓕, M, hM, hM2, hMI⟩ := exists_martingale_sample x hI hr hr0 hrT
  have hall : ∀ᵐ ω ∂P, ∀ j : Fin (N + 1), M (j : ℕ) ω = I (r j) ω :=
    ae_all_iff.2 fun j => hMI j
  have hmax := maximal_ineq (𝒢 := 𝓕) (μ := P) hM.submartingale_norm
    (fun k ω => norm_nonneg (M k ω)) (ε := ε) N
  set S := {ω | (ε : ℝ) ≤ (Finset.range (N + 1)).sup' Finset.nonempty_range_add_one
    fun k => ‖M k ω‖}
  have hsub : {ω | (ε : ℝ≥0∞) ≤ ⨆ j, ‖I (r j) ω‖ₑ} ≤ᵐ[P] S := by
    filter_upwards [hall] with ω hω hmem
    obtain ⟨j, hj⟩ := exists_eq_ciSup_of_finite (f := fun j : Fin (N + 1) => ‖I (r j) ω‖ₑ)
    have h1 : (ε : ℝ≥0∞) ≤ ‖M (j : ℕ) ω‖ₑ := by
      rw [hω j, hj]; exact hmem
    have h2 : (ε : ℝ) ≤ ‖M (j : ℕ) ω‖ := by
      rw [← ofReal_norm, ← ENNReal.ofReal_coe_nnreal] at h1
      exact (ENNReal.ofReal_le_ofReal_iff (norm_nonneg _)).1 h1
    exact Finset.le_sup'_of_le (fun k => ‖M k ω‖) (Finset.mem_range.2 j.2) h2
  have hlast : ∫⁻ ω, ‖M N ω‖ₑ ∂P = ∫⁻ ω, ‖I (r (Fin.last N)) ω‖ₑ ∂P := by
    refine lintegral_congr_ae ((hMI (Fin.last N)).mono fun ω hω => ?_)
    simp only [Fin.val_last] at hω
    show ‖M N ω‖ₑ = ‖I (r (Fin.last N)) ω‖ₑ
    rw [hω]
  calc (ε : ℝ≥0∞) * P {ω | (ε : ℝ≥0∞) ≤ ⨆ j, ‖I (r j) ω‖ₑ} ≤ ε * P S :=
        mul_le_mul_of_nonneg_left (measure_mono_ae hsub) bot_le
    _ ≤ ENNReal.ofReal (∫ ω in S, ‖M N ω‖ ∂P) := hmax
    _ ≤ ∫⁻ ω, ‖M N ω‖ₑ ∂P := by
        rw [ofReal_integral_eq_lintegral_ofReal ((hM.integrable N).norm.integrableOn)
          (Eventually.of_forall fun ω => norm_nonneg _)]
        refine (setLIntegral_le_lintegral _ _).trans (le_of_eq ?_)
        simp only [ofReal_norm]
        rfl
    _ = _ := hlast

/-- **Subgoal** (Itô infrastructure for Prop. 5.4, maximal and energy bounds): **Doob's weak-type inequality** for a continuous `L²` Itô integral:
`ε P(sup_{t ≤ T} |I(t)|² > ε²) ≤ E |I(T)|`. -/
theorem meas_sup_gt_le (x : Rd d) {H : ℝ → CanonicalWienerSpace d T → Rd d}
    {I : ℝ → CanonicalWienerSpace d T → ℝ}
    (hI : ∀ t ∈ Icc 0 T, IsL2ItoIntegral x H t (I t))
    (hc : ∀ᵐ ω ∂CanonicalWienerSpace.P (T := T) x, ContinuousOn (fun t => I t ω) (Icc 0 T))
    (ε : ℝ≥0∞) :
    ε * CanonicalWienerSpace.P (T := T) x {ω | ε ^ 2 < ⨆ t ∈ Icc 0 T, ‖I t ω‖ₑ ^ 2} ≤
      ∫⁻ ω, ‖I T ω‖ₑ ∂CanonicalWienerSpace.P (T := T) x := by
  have _inst := CanonicalWienerSpace.isProbabilityMeasure_P (T := T) x
  set P := CanonicalWienerSpace.P (T := T) x
  rcases lt_or_ge T 0 with hT | hT
  · have : {ω : CanonicalWienerSpace d T | ε ^ 2 < ⨆ t ∈ Icc 0 T, ‖I t ω‖ₑ ^ 2} = ∅ := by
      ext ω; simp [Icc_eq_empty (not_le.2 hT)]
    rw [this, measure_empty, mul_zero]; exact bot_le
  set r : ∀ n : ℕ, Fin (2 ^ n + 1) → ℝ := fun n j => ((j : ℕ) : ℝ) * T / 2 ^ n with hr
  have hrm : ∀ n, Monotone (r n) := fun n i j hij => by
    simp only [hr]; gcongr; exact_mod_cast hij
  have hr0 : ∀ n, 0 ≤ r n 0 := fun n => by simp [hr]
  have hrl : ∀ n, r n (Fin.last (2 ^ n)) = T := fun n => by
    simp only [hr, Fin.val_last]; push_cast; field_simp
  set g : ℕ → CanonicalWienerSpace d T → ℝ≥0∞ := fun n ω =>
    ⨆ j : Fin (2 ^ n + 1), ‖I (r n j) ω‖ₑ ^ 2 with hg
  have hmono : ∀ ω, Monotone fun n => g n ω := fun ω =>
    monotone_iSup_dyadic (T := T) (fun t => I t ω)
  have hae : {ω | ε ^ 2 < ⨆ t ∈ Icc 0 T, ‖I t ω‖ₑ ^ 2} =ᵐ[P]
      ⋃ n, {ω | ε ^ 2 < g n ω} := by
    filter_upwards [hc] with ω hω
    have := iSup_Icc_eq_iSup_dyadic hT hω
    apply propext
    simp only [mem_ofPred_eq, mem_iUnion]
    rw [this]
    exact lt_iSup_iff
  have hUm : Monotone fun n => {ω | ε ^ 2 < g n ω} := fun m n hmn ω hω =>
    lt_of_lt_of_le hω (hmono ω hmn)
  rw [measure_congr hae, hUm.measure_iUnion, ENNReal.mul_iSup]
  refine iSup_le fun n => ?_
  rcases eq_top_or_lt_top ε with rfl | hε
  · have : {ω | (⊤ : ℝ≥0∞) ^ 2 < g n ω} = ∅ := by
      ext ω; simp
    rw [this, measure_empty, mul_zero]; exact bot_le
  have hle := meas_sup_finite_le x hI (hrm n) (hr0 n) (hrl n).le ε.toNNReal
  rw [ENNReal.coe_toNNReal hε.ne, hrl n] at hle
  refine le_trans (mul_le_mul_of_nonneg_left (measure_mono (μ := P) fun ω hω => ?_) bot_le) hle
  simp only [mem_ofPred_eq, hg] at hω ⊢
  rw [← iSup_sq_eq] at hω
  exact (lt_of_pow_lt_pow_left' 2 hω).le

/-- **Subgoal** (Itô infrastructure for Prop. 5.4, maximal and energy bounds): `(⨆ i, a i)² = ⨆ i, a i²` in `ℝ≥0∞`. -/
theorem sq_iSup {ι : Sort*} (a : ι → ℝ≥0∞) : (⨆ i, a i) ^ 2 = ⨆ i, a i ^ 2 :=
  Monotone.map_iSup_of_continuousAt (f := fun y : ℝ≥0∞ => y ^ 2)
    (ENNReal.continuous_pow 2).continuousAt (fun _ _ h => pow_le_pow_left' h 2) (by simp)

/-- **Subgoal** (Itô infrastructure for Prop. 5.4, maximal and energy bounds): `(a + 2 b)² ≤ 9 (a² + b²)` in `ℝ≥0∞`. -/
theorem add_two_mul_sq_le (a b : ℝ≥0∞) : (a + 2 * b) ^ 2 ≤ 9 * (a ^ 2 + b ^ 2) := by
  have h1 : a + 2 * b ≤ 3 * max a b := by
    calc a + 2 * b ≤ max a b + 2 * max a b :=
          add_le_add (le_max_left _ _) (mul_le_mul_of_nonneg_left (le_max_right _ _) bot_le)
      _ = 3 * max a b := by ring
  have h2 : max a b ^ 2 ≤ a ^ 2 + b ^ 2 := by
    rcases max_choice a b with h | h <;> rw [h]
    · exact le_self_add
    · exact le_add_self
  calc (a + 2 * b) ^ 2 ≤ (3 * max a b) ^ 2 := ENNReal.pow_le_pow_left h1
    _ = 9 * max a b ^ 2 := by rw [mul_pow]; norm_num
    _ ≤ 9 * (a ^ 2 + b ^ 2) := mul_le_mul_of_nonneg_left h2 bot_le

/-- **Subgoal** (Itô infrastructure for Prop. 5.4, maximal and energy bounds): Additivity of `∫⁻` over consecutive intervals of a monotone grid. -/
theorem sum_lintegral_Ioc (g : ℝ → ℝ≥0∞) {r : ℕ → ℝ} (hr : Monotone r) (N : ℕ) :
    ∑ j ∈ Finset.range N, ∫⁻ u in Ioc (r j) (r (j + 1)), g u = ∫⁻ u in Ioc (r 0) (r N), g u := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, ← lintegral_union measurableSet_Ioc
      (Ioc_disjoint_Ioc_of_le le_rfl), Ioc_union_Ioc_eq_Ioc (hr (Nat.zero_le N)) (hr N.le_succ)]

open Classical in
/-- **Subgoal** (Itô infrastructure for Prop. 5.4, maximal and energy bounds): Deterministic core of the discrete stopping argument: stopping the increments of `f`
(`f 0 = 0`) at the first index where `|f| > ε`, the stopped sum is bounded by `ε` plus the
largest increment. -/
theorem stopped_sum_bound (f : ℕ → ℝ) (ε : ℝ≥0∞) (h0 : f 0 = 0) (N : ℕ) :
    ((∀ i ≤ N, ‖f i‖ₑ ≤ ε) →
      ∑ j ∈ Finset.range N, (if ∀ i ≤ j, ‖f i‖ₑ ≤ ε then f (j + 1) - f j else 0) = f N) ∧
    ‖∑ j ∈ Finset.range N, (if ∀ i ≤ j, ‖f i‖ₑ ≤ ε then f (j + 1) - f j else 0)‖ₑ ≤
      ε + ⨆ j ∈ Finset.range N, ‖f (j + 1) - f j‖ₑ := by
  induction N with
  | zero => simp [h0]
  | succ N ih =>
    obtain ⟨ih1, ih2⟩ := ih
    have hosc : (⨆ j ∈ Finset.range N, ‖f (j + 1) - f j‖ₑ) ≤
        ⨆ j ∈ Finset.range (N + 1), ‖f (j + 1) - f j‖ₑ :=
      biSup_mono fun j hj => Finset.range_subset_range.2 N.le_succ hj
    have hΔ : ‖f (N + 1) - f N‖ₑ ≤ ⨆ j ∈ Finset.range (N + 1), ‖f (j + 1) - f j‖ₑ :=
      le_iSup₂ (f := fun j (_ : j ∈ Finset.range (N + 1)) => ‖f (j + 1) - f j‖ₑ) N
        (Finset.self_mem_range_succ N)
    rw [Finset.sum_range_succ]
    by_cases ha : ∀ i ≤ N, ‖f i‖ₑ ≤ ε
    · have he : f N + (f (N + 1) - f N) = f (N + 1) := by ring
      rw [ite_eq_left ha, ih1 ha, he]
      refine ⟨fun _ => rfl, ?_⟩
      calc ‖f (N + 1)‖ₑ = ‖f N + (f (N + 1) - f N)‖ₑ := by rw [he]
        _ ≤ ‖f N‖ₑ + ‖f (N + 1) - f N‖ₑ := enorm_add_le _ _
        _ ≤ ε + _ := add_le_add (ha N le_rfl) hΔ
    · rw [ite_eq_right ha, add_zero]
      exact ⟨fun h => absurd (fun i hi => h i (hi.trans N.le_succ)) ha,
        ih2.trans (add_le_add le_rfl hosc)⟩

/-- **Subgoal** (Itô infrastructure for Prop. 5.4, maximal and energy bounds): **Lenglart-type energy bound** (discrete stopping): for a continuous `L²` Itô integral
`I = ∫ H dB` and `ε ≥ 0`, `E[1_{sup_{t ≤ T} |I(t)| ≤ ε} ∫_0^T |H|²] ≤ ε²`. -/
theorem lintegral_indicator_energy_le (x : Rd d) {H : ℝ → CanonicalWienerSpace d T → Rd d}
    {I : ℝ → CanonicalWienerSpace d T → ℝ} (hH : IsProgressive H)
    (hI : ∀ t ∈ Icc 0 T, IsL2ItoIntegral x H t (I t))
    (hc : ∀ᵐ ω ∂CanonicalWienerSpace.P (T := T) x, ContinuousOn (fun t => I t ω) (Icc 0 T))
    (ε : ℝ≥0) :
    ∫⁻ ω, {ω | ∀ t ∈ Icc 0 T, ‖I t ω‖ₑ ≤ ε}.indicator
        (fun ω => ∫⁻ u in Ioc 0 T, ‖H u ω‖ₑ ^ 2) ω ∂CanonicalWienerSpace.P (T := T) x ≤
      (ε : ℝ≥0∞) ^ 2 := by
  classical
  have _inst := CanonicalWienerSpace.isProbabilityMeasure_P (T := T) x
  set P := CanonicalWienerSpace.P (T := T) x
  rcases lt_or_ge T 0 with hT | hT
  · simp [Ioc_eq_empty (not_lt.2 hT.le)]
  have hgI : ∀ n j, itoLocality.grid T n j ∈ Icc 0 T := fun n j =>
    ⟨itoLocality.grid_nonneg hT n j, itoLocality.grid_le n j⟩
  have hver : ∀ n j, ∃ Y : CanonicalWienerSpace d T → ℝ,
      StronglyMeasurable[IsItoIntegral.naturalSigma d T (itoLocality.grid T n j)] Y ∧
        I (itoLocality.grid T n j) =ᵐ[P] Y := fun n j =>
    exists_stronglyMeasurable_version x (hgI n j) le_rfl (hI _ (hgI n j))
  choose Y hYm hYe using hver
  set A : ℕ → ℕ → Set (CanonicalWienerSpace d T) := fun n j => {ω | ∀ i ≤ j, ‖Y n i ω‖ₑ ≤ ε}
    with hAdef
  have hA : ∀ n j, MeasurableSet[IsItoIntegral.naturalSigma d T (itoLocality.grid T n j)]
      (A n j) := by
    intro n j
    have : A n j = ⋂ i ∈ Finset.range (j + 1), {ω | ‖Y n i ω‖ₑ ≤ ε} := by
      ext ω; simp [hAdef]
    rw [this]
    refine Finset.measurableSet_biInter _ fun i hi => ?_
    have hm : StronglyMeasurable[IsItoIntegral.naturalSigma d T (itoLocality.grid T n j)]
        (Y n i) := (hYm n i).mono (naturalSigma_mono
          (itoLocality.grid_mono hT n (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))))
    exact (measurable_enorm.comp hm.measurable) measurableSet_Iic
  have hall : ∀ᵐ ω ∂P, (∀ n j, I (itoLocality.grid T n j) ω = Y n j ω) ∧ I 0 ω = 0 ∧
      ContinuousOn (fun t => I t ω) (Icc 0 T) := by
    have h1 : ∀ᵐ ω ∂P, ∀ n j, I (itoLocality.grid T n j) ω = Y n j ω :=
      ae_all_iff.2 fun n => ae_all_iff.2 fun j => hYe n j
    filter_upwards [h1, ae_eq_zero_at_zero x hT (hI 0 ⟨le_rfl, hT⟩), hc] with ω h1 h2 h3
    exact ⟨h1, h2, h3⟩
  set S : ℕ → CanonicalWienerSpace d T → ℝ := fun n ω => ∑ j ∈ Finset.range (2 ^ n),
    (A n j).indicator (fun ω => I (itoLocality.grid T n (j + 1)) ω -
      I (itoLocality.grid T n j) ω) ω with hSdef
  set o : ℕ → CanonicalWienerSpace d T → ℝ≥0∞ := fun n ω => ⨆ j ∈ Finset.range (2 ^ n),
    ‖I (itoLocality.grid T n (j + 1)) ω - I (itoLocality.grid T n j) ω‖ₑ with hodef
  set s : CanonicalWienerSpace d T → ℝ≥0∞ := fun ω => ⨆ t ∈ Icc 0 T, ‖I t ω‖ₑ with hsdef
  -- the stopped sums are bounded by `ε` plus the largest increment
  have hSo : ∀ n, ∀ᵐ ω ∂P, ‖S n ω‖ₑ ≤ ε + o n ω := by
    intro n
    filter_upwards [hall] with ω hω
    have h := (stopped_sum_bound (fun i => I (itoLocality.grid T n i) ω) ε
      (by simp only [itoLocality.grid_zero T hT, hω.2.1]) (2 ^ n)).2
    refine le_of_eq_of_le ?_ h
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Set.indicator_apply, hAdef, mem_ofPred_eq, ← hω.1 n]
  -- lower bound by the energy on `{sup |I| ≤ ε}`
  have hlow : ∀ n, ∫⁻ ω, {ω | ∀ t ∈ Icc 0 T, ‖I t ω‖ₑ ≤ ε}.indicator
      (fun ω => ∫⁻ u in Ioc 0 T, ‖H u ω‖ₑ ^ 2) ω ∂P ≤ ∫⁻ ω, ‖S n ω‖ₑ ^ 2 ∂P := by
    intro n
    rw [hSdef, lintegral_sq_sum_indicator_sub x hI (itoLocality.grid_mono hT n)
      (itoLocality.grid_nonneg hT n 0) (hA n) (2 ^ n) (itoLocality.grid_le n _)]
    rw [← lintegral_finsetSum' _ fun j _ =>
      (itoLocality.aemeasurable_lintegral_Ioc x hH (itoLocality.grid_nonneg hT n j) _).indicator
        (naturalSigma_le _ _ (hA n j))]
    refine lintegral_mono_ae (hall.mono fun ω hω => ?_)
    by_cases hE : ω ∈ {ω | ∀ t ∈ Icc 0 T, ‖I t ω‖ₑ ≤ ε}
    · rw [Set.indicator_of_mem hE]
      have hmem : ∀ j, ω ∈ A n j := fun j i _ => by
        rw [← hω.1 n i]; exact hE _ (hgI n i)
      simp only [Set.indicator_of_mem (hmem _)]
      rw [sum_lintegral_Ioc (fun u => ‖H u ω‖ₑ ^ 2) (itoLocality.grid_mono hT n),
        itoLocality.grid_zero T hT, itoLocality.grid_last hT]
    · rw [Set.indicator_of_notMem hE]; exact bot_le
  -- domination
  have hos : ∀ n ω, o n ω ≤ 2 * s ω := by
    intro n ω
    refine iSup₂_le fun j _ => ?_
    calc ‖I (itoLocality.grid T n (j + 1)) ω - I (itoLocality.grid T n j) ω‖ₑ
        ≤ ‖I (itoLocality.grid T n (j + 1)) ω‖ₑ + ‖I (itoLocality.grid T n j) ω‖ₑ :=
          enorm_sub_le
      _ ≤ s ω + s ω := add_le_add
          (le_iSup₂ (f := fun t (_ : t ∈ Icc 0 T) => ‖I t ω‖ₑ) _ (hgI n (j + 1)))
          (le_iSup₂ (f := fun t (_ : t ∈ Icc 0 T) => ‖I t ω‖ₑ) _ (hgI n j))
      _ = 2 * s ω := (two_mul _).symm
  have hs2 : ∀ ω, s ω ^ 2 = ⨆ t ∈ Icc 0 T, ‖I t ω‖ₑ ^ 2 := fun ω => by
    simp only [hsdef, sq_iSup]
  have hfin : ∫⁻ ω, (ε + 2 * s ω) ^ 2 ∂P ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ (lintegral_mono fun ω => add_two_mul_sq_le _ _)
    rw [lintegral_const_mul' _ _ (by norm_num), lintegral_add_left measurable_const,
      lintegral_const, measure_univ, mul_one]
    refine ENNReal.mul_ne_top (by norm_num) (ENNReal.add_ne_top.2 ⟨by simp, ?_⟩)
    simp only [hs2]
    refine ne_top_of_le_ne_top ?_ (lintegral_sup_sq_le x hI hc)
    exact ENNReal.mul_ne_top (by norm_num) (hI T ⟨hT, le_rfl⟩).2.2.1.ne
  have hmeas : ∀ n, AEMeasurable (fun ω => ((ε : ℝ≥0∞) + o n ω) ^ 2) P := by
    intro n
    have ho : AEMeasurable (o n) P := by
      refine AEMeasurable.biSup (Finset.range (2 ^ n) : Set ℕ) (Set.to_countable _) fun j _ => ?_
      exact ((hI _ (hgI n (j + 1))).2.1.aestronglyMeasurable.sub
      (hI _ (hgI n j)).2.1.aestronglyMeasurable).aemeasurable.enorm
    exact (ho.const_add _).pow_const 2
  -- the largest increment tends to zero (uniform continuity)
  have hlim0 : ∀ᵐ ω ∂P, Tendsto (fun n => o n ω) atTop (𝓝 0) := by
    filter_upwards [hall] with ω hω
    have hu := (isCompact_Icc (a := (0 : ℝ)) (b := T)).uniformContinuousOn_of_continuous hω.2.2
    rw [Metric.uniformContinuousOn_iff] at hu
    rw [ENNReal.tendsto_nhds_zero]
    intro e he
    have hδ : 0 < (min e 1).toReal := ENNReal.toReal_pos (lt_min he one_pos).ne'
      (ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _))
    obtain ⟨η, hη, hηu⟩ := hu _ hδ
    have hT0 : Tendsto (fun n : ℕ => T / 2 ^ n) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
    filter_upwards [hT0.eventually (gt_mem_nhds hη)] with n hn
    refine iSup₂_le fun j _ => ?_
    have hd : dist (itoLocality.grid T n (j + 1)) (itoLocality.grid T n j) < η := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 (itoLocality.grid_mono hT n j.le_succ))]
      linarith [itoLocality.grid_succ_le hT n j]
    have h := hηu _ (hgI n (j + 1)) _ (hgI n j) hd
    rw [Real.dist_eq] at h
    calc ‖I (itoLocality.grid T n (j + 1)) ω - I (itoLocality.grid T n j) ω‖ₑ
        = ENNReal.ofReal |I (itoLocality.grid T n (j + 1)) ω - I (itoLocality.grid T n j) ω| := by
          rw [← ofReal_norm, Real.norm_eq_abs]
      _ ≤ ENNReal.ofReal (min e 1).toReal := ENNReal.ofReal_le_ofReal h.le
      _ = min e 1 := ENNReal.ofReal_toReal
          (ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _))
      _ ≤ e := min_le_left _ _
  have hlim : Tendsto (fun n => ∫⁻ ω, ((ε : ℝ≥0∞) + o n ω) ^ 2 ∂P) atTop
      (𝓝 ((ε : ℝ≥0∞) ^ 2)) := by
    have h := tendsto_lintegral_of_dominated_convergence' (μ := P)
      (F := fun n ω => ((ε : ℝ≥0∞) + o n ω) ^ 2) (f := fun _ => (ε : ℝ≥0∞) ^ 2)
      (fun ω => ((ε : ℝ≥0∞) + 2 * s ω) ^ 2) hmeas
      (fun n => Eventually.of_forall fun ω =>
        ENNReal.pow_le_pow_left (add_le_add le_rfl (hos n ω))) hfin
      (hlim0.mono fun ω hω => by
        have := ((ENNReal.continuous_pow 2).tendsto _).comp
          ((tendsto_const_nhds (x := (ε : ℝ≥0∞))).add hω)
        simpa [Function.comp_def] using this)
    simpa [lintegral_const, measure_univ] using h
  refine ge_of_tendsto' hlim fun n => (hlow n).trans ?_
  exact lintegral_mono_ae ((hSo n).mono fun ω h => ENNReal.pow_le_pow_left h)


/-- **Subgoal** (Itô infrastructure for Prop. 5.4, maximal and energy bounds): `(a + b)² ≤ 4 (a² + b²)` in `ℝ≥0∞`. -/
theorem add_sq_le_four (a b : ℝ≥0∞) : (a + b) ^ 2 ≤ 4 * (a ^ 2 + b ^ 2) := by
  have h1 : a + b ≤ 2 * max a b := by
    rw [two_mul]; exact add_le_add (le_max_left _ _) (le_max_right _ _)
  have h2 : max a b ^ 2 ≤ a ^ 2 + b ^ 2 := by
    rcases max_choice a b with h | h <;> rw [h]
    · exact le_self_add
    · exact le_add_self
  calc (a + b) ^ 2 ≤ (2 * max a b) ^ 2 := ENNReal.pow_le_pow_left h1
    _ = 4 * max a b ^ 2 := by rw [mul_pow]; norm_num
    _ ≤ 4 * (a ^ 2 + b ^ 2) := mul_le_mul_of_nonneg_left h2 bot_le

/-- **Subgoal** (Itô infrastructure for Prop. 5.4, maximal and energy bounds): `sup_{t ≤ T} |X(t)|²` is a.e. measurable for a.e. continuous `X`. -/
theorem aemeasurable_iSup_Icc {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : ℝ → Ω → ℝ}
    (hX : ∀ t ∈ Icc 0 T, AEMeasurable (X t) μ) (hc : ∀ᵐ ω ∂μ, ContinuousOn (fun t => X t ω) (Icc 0 T)) :
    AEMeasurable (fun ω => ⨆ t ∈ Icc 0 T, ‖X t ω‖ₑ ^ 2) μ := by
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense (Icc (0 : ℝ) T)
  have hm : AEMeasurable (fun ω => ⨆ t ∈ D, ‖X t ω‖ₑ ^ 2) μ :=
    AEMeasurable.biSup D hDc fun t _ => ((hX t t.2).enorm).pow_const 2
  refine hm.congr ?_
  filter_upwards [hc] with ω hω
  have hcont : Continuous fun t : Icc (0 : ℝ) T => ‖X t ω‖ₑ ^ 2 :=
    (ENNReal.continuous_pow 2).comp (continuousOn_iff_continuous_domRestrict.1 hω).enorm
  apply le_antisymm
  · exact iSup₂_le fun t _ => le_iSup₂ (f := fun t (_ : t ∈ Icc (0:ℝ) T) => ‖X t ω‖ₑ ^ 2) t t.2
  · refine iSup₂_le fun t ht => ?_
    set c := ⨆ t ∈ D, ‖X t ω‖ₑ ^ 2
    have hclosed : IsClosed {s : Icc (0 : ℝ) T | ‖X s ω‖ₑ ^ 2 ≤ c} :=
      isClosed_le hcont continuous_const
    have hsub : D ⊆ {s : Icc (0 : ℝ) T | ‖X s ω‖ₑ ^ 2 ≤ c} := fun s hs =>
      le_iSup₂ (f := fun s (_ : s ∈ D) => ‖X s ω‖ₑ ^ 2) s hs
    exact hclosed.closure_subset_iff.2 hsub
      (hDd.closure_eq.symm ▸ mem_univ (⟨t, ht⟩ : Icc (0:ℝ) T))

/-- **Subgoal** (Itô infrastructure for Prop. 5.4, maximal and energy bounds): **Comparison of two general local Itô integrals** (clock `C = ∫_0^· (|θ|² + |θ'|²)` cut at
level `c`): `P(sup_{t ≤ T} |J' - J|² > ε²) ≤ P(C(T) > c) + 4 E[min(∫_0^T |θ' - θ|², 4c)] / ε²`. -/
theorem meas_sup_sub_gt_le (x : Rd d) (hT : 0 ≤ T) {θ θ' : ℝ → CanonicalWienerSpace d T → Rd d}
    {J J' : ℝ → CanonicalWienerSpace d T → ℝ} (hJ : IsGeneralLocalItoIntegral x θ J)
    (hJ' : IsGeneralLocalItoIntegral x θ' J') (c : ℝ≥0) {ε : ℝ≥0∞} (hε0 : ε ≠ 0)
    (hεt : ε ≠ ⊤) :
    CanonicalWienerSpace.P (T := T) x {ω | ε ^ 2 < ⨆ t ∈ Icc 0 T, ‖J' t ω - J t ω‖ₑ ^ 2} ≤
      CanonicalWienerSpace.P (T := T) x {ω | (c : ℝ≥0∞) <
        generalLocalIto.cumul (fun s ω => ‖θ s ω‖ₑ ^ 2 + ‖θ' s ω‖ₑ ^ 2) T ω} +
      4 * (∫⁻ ω, min (generalLocalIto.energy (fun u ω => θ' u ω - θ u ω) T ω) (4 * c)
        ∂CanonicalWienerSpace.P (T := T) x) / ε ^ 2 := by
  have _inst := CanonicalWienerSpace.isProbabilityMeasure_P (T := T) x
  set P := CanonicalWienerSpace.P (T := T) x
  have hθ : IsProgressive θ := hJ.1
  have hθ' : IsProgressive θ' := hJ'.1
  set g : ℝ → CanonicalWienerSpace d T → ℝ≥0∞ := fun s ω => ‖θ s ω‖ₑ ^ 2 + ‖θ' s ω‖ₑ ^ 2
    with hgdef
  have hg : generalLocalIto.IsProgressiveENN g := fun r hr =>
    let _ : MeasurableSpace (CanonicalWienerSpace d T) := IsItoIntegral.naturalSigma d T r
    ((hθ r hr).enorm.pow_const 2).add ((hθ' r hr).enorm.pow_const 2)
  set C := generalLocalIto.cumul g with hCdef
  have hC : generalLocalIto.IsClock C := generalLocalIto.isClock_cumul hg
  have hCθ : ∀ u ω, generalLocalIto.energy θ u ω ≤ C u ω := fun u ω =>
    lintegral_mono fun s => le_self_add
  have hCθ' : ∀ u ω, generalLocalIto.energy θ' u ω ≤ C u ω := fun u ω =>
    lintegral_mono fun s => le_add_self
  have hc : ((c : ℝ≥0∞)) ≠ ⊤ := ENNReal.coe_ne_top
  obtain ⟨K, hK, hKc⟩ := exists_continuous_isL2ItoIntegral x
    (generalLocalIto.isProgressive_clockCut hθ (fun r hr => hC.meas r hr) (c : ℝ≥0∞))
    (generalLocalIto.lintegral_energy_clockCut_lt_top x hC hCθ hc)
  obtain ⟨K', hK', hK'c⟩ := exists_continuous_isL2ItoIntegral x
    (generalLocalIto.isProgressive_clockCut hθ' (fun r hr => hC.meas r hr) (c : ℝ≥0∞))
    (generalLocalIto.lintegral_energy_clockCut_lt_top x hC hCθ' hc)
  have hJK := generalLocalIto.ae_eq_of_clock x hT hJ hC hCθ hc hK hKc
  have hJK' := generalLocalIto.ae_eq_of_clock x hT hJ' hC hCθ' hc hK' hK'c
  set D : ℝ → CanonicalWienerSpace d T → ℝ := fun t => K' t - K t with hDdef
  have hD : ∀ t ∈ Icc 0 T, IsL2ItoIntegral x (fun u ω => generalLocalIto.clockCut θ' C c u ω -
      generalLocalIto.clockCut θ C c u ω) t (D t) := fun t ht =>
    isL2ItoIntegral_sub x (hK' t ht) (hK t ht)
  have hDc : ∀ᵐ ω ∂P, ContinuousOn (fun t => D t ω) (Icc 0 T) := by
    filter_upwards [hKc, hK'c] with ω h1 h2
    exact h2.sub h1
  -- the event splits
  have hsub : {ω | ε ^ 2 < ⨆ t ∈ Icc 0 T, ‖J' t ω - J t ω‖ₑ ^ 2} ≤ᵐ[P]
      ({ω | (c : ℝ≥0∞) < C T ω} ∪ {ω | ε ^ 2 ≤ ⨆ t ∈ Icc 0 T, ‖D t ω‖ₑ ^ 2} :
        Set (CanonicalWienerSpace d T)) := by
    filter_upwards [hJK, hJK'] with ω h1 h2 hω
    by_cases hCT : (c : ℝ≥0∞) < C T ω
    · exact Or.inl hCT
    · refine Or.inr (le_of_lt (lt_of_lt_of_le hω (le_of_eq ?_)))
      refine iSup_congr fun t => iSup_congr fun ht => ?_
      have hCt : C t ω ≤ c := (hC.mono ω ht.2).trans (not_lt.1 hCT)
      rw [h1 t ht hCt, h2 t ht hCt]
      rfl
  -- pointwise energy bound
  have hen : ∀ ω, (∫⁻ u in Ioc 0 T, ‖generalLocalIto.clockCut θ' C c u ω -
      generalLocalIto.clockCut θ C c u ω‖ₑ ^ 2) ≤
      min (generalLocalIto.energy (fun u ω => θ' u ω - θ u ω) T ω) (4 * c) := by
    intro ω
    have hpt : ∀ u, ‖generalLocalIto.clockCut θ' C c u ω - generalLocalIto.clockCut θ C c u ω‖ₑ ^ 2
        = {u | C u ω ≤ c}.indicator (fun u => ‖θ' u ω - θ u ω‖ₑ ^ 2) u := by
      intro u
      by_cases h : C u ω ≤ c
      · simp [generalLocalIto.clockCut, h]
      · simp [generalLocalIto.clockCut, h]
    simp only [hpt]
    refine le_min ?_ ?_
    · exact lintegral_mono fun u => Set.indicator_le_self _ _ u
    · calc ∫⁻ u in Ioc 0 T, {u | C u ω ≤ c}.indicator (fun u => ‖θ' u ω - θ u ω‖ₑ ^ 2) u
          ≤ ∫⁻ u in Ioc 0 T, 4 * {u | C u ω ≤ c}.indicator (fun u => g u ω) u := by
            refine lintegral_mono fun u => ?_
            by_cases h : C u ω ≤ c
            · simp only [Set.indicator_of_mem (show u ∈ {u | C u ω ≤ c} from h), hgdef]
              calc ‖θ' u ω - θ u ω‖ₑ ^ 2 ≤ (‖θ' u ω‖ₑ + ‖θ u ω‖ₑ) ^ 2 :=
                    ENNReal.pow_le_pow_left enorm_sub_le
                _ ≤ 4 * (‖θ' u ω‖ₑ ^ 2 + ‖θ u ω‖ₑ ^ 2) := add_sq_le_four _ _
                _ = 4 * (‖θ u ω‖ₑ ^ 2 + ‖θ' u ω‖ₑ ^ 2) := by rw [add_comm (‖θ' u ω‖ₑ ^ 2)]
            · simp [Set.indicator_of_notMem (show u ∉ {u | C u ω ≤ c} from h)]
        _ = 4 * ∫⁻ u in Ioc 0 T, {u | C u ω ≤ c}.indicator (fun u => g u ω) u :=
            lintegral_const_mul' _ _ (by norm_num)
        _ ≤ 4 * c := mul_le_mul_of_nonneg_left
            (generalLocalIto.lintegral_cut_le (hC.mono ω) (hC.left ω) (fun u => le_rfl) _) bot_le
  -- Markov + Doob
  have hm : AEMeasurable (fun ω => ⨆ t ∈ Icc 0 T, ‖D t ω‖ₑ ^ 2) P :=
    aemeasurable_iSup_Icc (fun t ht => (hD t ht).2.1.aestronglyMeasurable.aemeasurable) hDc
  have hint : ∫⁻ ω, (⨆ t ∈ Icc 0 T, ‖D t ω‖ₑ ^ 2) ∂P ≤
      4 * ∫⁻ ω, min (generalLocalIto.energy (fun u ω => θ' u ω - θ u ω) T ω) (4 * c) ∂P :=
    (lintegral_sup_sq_le x hD hDc).trans (mul_le_mul_of_nonneg_left (lintegral_mono hen) bot_le)
  calc P {ω | ε ^ 2 < ⨆ t ∈ Icc 0 T, ‖J' t ω - J t ω‖ₑ ^ 2}
      ≤ P ({ω | (c : ℝ≥0∞) < C T ω} ∪ {ω | ε ^ 2 ≤ ⨆ t ∈ Icc 0 T, ‖D t ω‖ₑ ^ 2}) :=
        measure_mono_ae hsub
    _ ≤ P {ω | (c : ℝ≥0∞) < C T ω} + P {ω | ε ^ 2 ≤ ⨆ t ∈ Icc 0 T, ‖D t ω‖ₑ ^ 2} :=
        measure_union_le _ _
    _ ≤ P {ω | (c : ℝ≥0∞) < C T ω} + (∫⁻ ω, (⨆ t ∈ Icc 0 T, ‖D t ω‖ₑ ^ 2) ∂P) / ε ^ 2 :=
        add_le_add le_rfl (meas_ge_le_lintegral_div hm (pow_ne_zero 2 hε0) (ENNReal.pow_ne_top hεt))
    _ ≤ _ := by gcongr

end itoMaximal

end WeakPathwiseIto
