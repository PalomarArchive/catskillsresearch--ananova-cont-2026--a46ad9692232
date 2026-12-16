/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache-2.0 license as described in file LICENSE.
-/
module

public import Mathlib
public import WeakPathwiseIto.Stochastic.ItoIncrement

/-! # Locality of the `L²` Itô integral along an adapted clock

Let `C(u, ω) ∈ [0, ∞]` be an adapted clock, nondecreasing and left-continuous in `u` (the
energy `u ↦ ∫_0^u |θ|²` of a progressive integrand is the example used for the general local
Itô integral). If an integrand `H` vanishes whenever `C(u) ≤ c`, then its `L²` Itô integral
`I` vanishes on `{C(t) ≤ c}`, simultaneously for all `t ∈ [0, T]`, almost surely
(`ae_forall_eq_zero_of_clock`). The proof is a discrete stopping argument
(`itoIncrement.lintegral_sq_sum_indicator_sub` on dyadic grids), not the optional stopping
theorem. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Set ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace

namespace WeakPathwiseIto

namespace itoLocality

open itoL2 itoIncrement

variable {d : ℕ} {T : ℝ}

/-- **Subgoal** (Itô infrastructure for Prop. 5.4, locality along a clock): `ω ↦ ∫_a^b |H|²` is a.e. measurable for progressive `H`. -/
theorem aemeasurable_lintegral_Ioc (x : Rd d) {H : ℝ → CanonicalWienerSpace d T → Rd d}
    (hH : IsProgressive H) {a : ℝ} (ha : 0 ≤ a) (b : ℝ) :
    AEMeasurable (fun ω => ∫⁻ u in Ioc a b, ‖H u ω‖ₑ ^ 2) (CanonicalWienerSpace.P (T := T) x) := by
  classical
  have h0 : IsProgressive (fun (_ : ℝ) (_ : CanonicalWienerSpace d T) => (0 : Rd d)) :=
    fun r _ => measurable_const
  have hm := (aemeasurable_lintegral_sub_of_isProgressive x b
    (isProgressive_afterIntegrand hH (A := univ) (a := a) MeasurableSet.univ) h0).1
  refine hm.congr (Eventually.of_forall fun ω => ?_)
  simp only [sub_zero]
  have : ∀ u, ‖afterIntegrand H a univ u ω‖ₑ ^ 2 = (Ioi a).indicator (fun u => ‖H u ω‖ₑ ^ 2) u := by
    intro u
    by_cases hu : a < u
    · simp [afterIntegrand, hu]
    · simp [afterIntegrand, hu]
  simp_rw [this]
  rw [lintegral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
    inter_comm, Ioc_inter_Ioi, max_eq_right ha]

/-- Dyadic grid `r_j = min(j t / 2^k, t)`. -/
def grid (t : ℝ) (k j : ℕ) : ℝ := min ((j : ℝ) * (t / 2 ^ k)) t

/-- **Subgoal** (Itô infrastructure for Prop. 5.4, locality along a clock): helper lemma `grid_mono`. -/
theorem grid_mono {t : ℝ} (_ht : 0 ≤ t) (k : ℕ) : Monotone (grid t k) := fun i j hij =>
  min_le_min_right _ (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hij) (by positivity))

/-- **Subgoal** (Itô infrastructure for Prop. 5.4, locality along a clock): helper lemma `grid_zero`. -/
theorem grid_zero (t : ℝ) (ht : 0 ≤ t) (k : ℕ) : grid t k 0 = 0 := by simp [grid, ht]

/-- **Subgoal** (Itô infrastructure for Prop. 5.4, locality along a clock): helper lemma `grid_last`. -/
theorem grid_last {t : ℝ} (_ht : 0 ≤ t) (k : ℕ) : grid t k (2 ^ k) = t := by
  simp only [grid]; push_cast
  rw [mul_div_cancel₀ _ (by positivity)]; exact min_self t

/-- **Subgoal** (Itô infrastructure for Prop. 5.4, locality along a clock): helper lemma `grid_le`. -/
theorem grid_le {t : ℝ} (k j : ℕ) : grid t k j ≤ t := min_le_right _ _

/-- **Subgoal** (Itô infrastructure for Prop. 5.4, locality along a clock): helper lemma `grid_nonneg`. -/
theorem grid_nonneg {t : ℝ} (ht : 0 ≤ t) (k j : ℕ) : 0 ≤ grid t k j :=
  le_min (by positivity) ht

/-- **Subgoal** (Itô infrastructure for Prop. 5.4, locality along a clock): helper lemma `grid_succ_le`. -/
theorem grid_succ_le {t : ℝ} (ht : 0 ≤ t) (k j : ℕ) :
    grid t k (j + 1) ≤ grid t k j + t / 2 ^ k := by
  simp only [grid]; push_cast
  rcases le_total ((j : ℝ) * (t / 2 ^ k)) t with h | h
  · rw [min_eq_left h]
    exact (min_le_left _ _).trans (by ring_nf; exact le_rfl)
  · rw [min_eq_right h]
    exact (min_le_right _ _).trans (le_add_of_nonneg_right (by positivity))

/-- **Subgoal** (Itô infrastructure for Prop. 5.4, locality along a clock): **Locality at a fixed time.** -/
theorem ae_eq_zero_of_clock_fixed (x : Rd d) (hT : 0 ≤ T) {H : ℝ → CanonicalWienerSpace d T → Rd d}
    {I : ℝ → CanonicalWienerSpace d T → ℝ} (hI : ∀ t ∈ Icc 0 T, IsL2ItoIntegral x H t (I t))
    {C : ℝ → CanonicalWienerSpace d T → ℝ≥0∞}
    (hCm : ∀ t ∈ Icc 0 T, Measurable[IsItoIntegral.naturalSigma d T t] (C t))
    (hCmono : ∀ ω, Monotone fun t => C t ω)
    (hCl : ∀ ω u, 0 < u → ∀ c', c' < C u ω → ∃ v < u, c' < C v ω) {c : ℝ≥0∞}
    (hH : ∀ u ω, C u ω ≤ c → H u ω = 0) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ∀ᵐ ω ∂CanonicalWienerSpace.P (T := T) x, C t ω ≤ c → I t ω = 0 := by
  have _inst := CanonicalWienerSpace.isProbabilityMeasure_P (T := T) x
  set P := CanonicalWienerSpace.P (T := T) x
  have hI0 := ae_eq_zero_at_zero x hT (hI 0 ⟨le_rfl, hT⟩)
  rcases ht.1.eq_or_lt with h0 | htpos
  · subst h0
    filter_upwards [hI0] with ω hω _ using hω
  have hH' : IsProgressive H := (hI t ht).1
  have hgI : ∀ k j, grid t k j ∈ Icc 0 T := fun k j => ⟨grid_nonneg ht.1 k j, (grid_le k j).trans ht.2⟩
  set A : ℕ → ℕ → Set (CanonicalWienerSpace d T) := fun k j => {ω | C (grid t k j) ω ≤ c}
  have hA : ∀ k j, MeasurableSet[IsItoIntegral.naturalSigma d T (grid t k j)] (A k j) := fun k j =>
    measurableSet_le (hCm _ (hgI k j)) measurable_const
  set Q : ℕ → CanonicalWienerSpace d T → ℝ≥0∞ := fun k ω => ∑ j ∈ Finset.range (2 ^ k),
    (A k j).indicator (fun ω => ∫⁻ u in Ioc (grid t k j) (grid t k (j + 1)), ‖H u ω‖ₑ ^ 2) ω
  -- Step 1
  have hstep1 : ∀ k, ∫⁻ ω, {ω | C t ω ≤ c}.indicator (fun ω => ‖I t ω‖ₑ ^ 2) ω ∂P ≤
      ∫⁻ ω, Q k ω ∂P := by
    intro k
    have hsum := lintegral_sq_sum_indicator_sub x hI (grid_mono ht.1 k) (grid_nonneg ht.1 k 0)
      (hA k) (2 ^ k) (hgI k _).2
    rw [lintegral_finsetSum' _ fun j _ =>
      (aemeasurable_lintegral_Ioc x hH' (grid_nonneg ht.1 k j) _).indicator
        (naturalSigma_le _ _ (hA k j)), ← hsum]
    refine lintegral_mono_ae ?_
    filter_upwards [hI0] with ω hω
    by_cases hct : C t ω ≤ c
    · rw [indicator_of_mem (show ω ∈ {ω | C t ω ≤ c} from hct)]
      have hall : ∀ j, ω ∈ A k j := fun j =>
        (hCmono ω (grid_le k j)).trans hct
      simp only [indicator_of_mem (hall _)]
      rw [Finset.sum_range_sub (fun j => I (grid t k j) ω), grid_last ht.1, grid_zero t ht.1, hω]
      simp
    · rw [indicator_of_notMem (show ω ∉ {ω | C t ω ≤ c} from hct)]; exact zero_le
  -- Step 2
  have hE : ∫⁻ ω, (∫⁻ u in Ioc 0 t, ‖H u ω‖ₑ ^ 2) ∂P < ∞ := (hI t ht).2.2.1
  have hEm : AEMeasurable (fun ω => ∫⁻ u in Ioc 0 t, ‖H u ω‖ₑ ^ 2) P :=
    aemeasurable_lintegral_Ioc x hH' le_rfl t
  have hfin : ∀ᵐ ω ∂P, ∫⁻ u in Ioc 0 t, ‖H u ω‖ₑ ^ 2 < ∞ := ae_lt_top' hEm hE.ne
  have hdisj : ∀ k, (↑(Finset.range (2 ^ k)) : Set ℕ).PairwiseDisjoint
      (fun j => Ioc (grid t k j) (grid t k (j + 1))) := by
    intro k i _ j _ hij
    simp only [Function.onFun]
    rcases lt_or_gt_of_ne hij with h | h
    · exact Set.Ioc_disjoint_Ioc.2 ((min_le_left _ _).trans
        ((grid_mono ht.1 k (Nat.succ_le_of_lt h)).trans (le_max_right _ _)))
    · exact Set.Ioc_disjoint_Ioc.2 ((min_le_right _ _).trans
        ((grid_mono ht.1 k (Nat.succ_le_of_lt h)).trans (le_max_left _ _)))
  have hunion : ∀ k, (⋃ j ∈ Finset.range (2 ^ k), Ioc (grid t k j) (grid t k (j + 1))) ⊆ Ioc 0 t := by
    intro k u hu
    simp only [mem_iUnion] at hu
    obtain ⟨j, -, hu⟩ := hu
    exact ⟨(grid_nonneg ht.1 k j).trans_lt hu.1, hu.2.trans (grid_le k _)⟩
  have hbound : ∀ k ω, Q k ω ≤ ∫⁻ u in Ioc 0 t, ‖H u ω‖ₑ ^ 2 := by
    intro k ω
    calc Q k ω ≤ ∑ j ∈ Finset.range (2 ^ k), ∫⁻ u in Ioc (grid t k j) (grid t k (j + 1)),
          ‖H u ω‖ₑ ^ 2 := Finset.sum_le_sum fun j _ => indicator_le_self _ _ _
      _ = ∫⁻ u in ⋃ j ∈ Finset.range (2 ^ k), Ioc (grid t k j) (grid t k (j + 1)),
          ‖H u ω‖ₑ ^ 2 := (lintegral_biUnion_finset (hdisj k) (fun _ _ => measurableSet_Ioc) _).symm
      _ ≤ _ := lintegral_mono_set (hunion k)
  have hQm : ∀ k, AEMeasurable (Q k) P := fun k =>
    Finset.aemeasurable_fun_sum _ fun j _ =>
      (aemeasurable_lintegral_Ioc x hH' (grid_nonneg ht.1 k j) _).indicator
        (naturalSigma_le _ _ (hA k j))
  have hδ : Tendsto (fun k : ℕ => t / 2 ^ k) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
  have hpt : ∀ᵐ ω ∂P, Tendsto (fun k => Q k ω) atTop (𝓝 0) := by
    filter_upwards [hfin] with ω hω
    set f : ℝ → ℝ≥0∞ := fun u => ‖H u ω‖ₑ ^ 2
    set ν : Measure ℝ := (volume.restrict (Ioc 0 t)).withDensity f
    set W : ℕ → Set ℝ := fun k => Ioi 0 ∩ ({u | c < C u ω} ∩ {u | C (u - t / 2 ^ k) ω ≤ c})
    have hWm : ∀ k, MeasurableSet (W k) := by
      intro k
      refine measurableSet_Ioi.inter (MeasurableSet.inter ?_ ?_)
      · refine Set.OrdConnected.measurableSet ?_
        refine IsUpperSet.ordConnected fun a b hab ha => ?_
        exact ha.trans_le (hCmono ω hab)
      · refine Set.OrdConnected.measurableSet ?_
        refine IsLowerSet.ordConnected fun a b hab ha => ?_
        exact (hCmono ω (by linarith)).trans ha
    have hνW : ∀ S, MeasurableSet S → ν S = ∫⁻ u in Ioc 0 t ∩ S, f u := by
      intro S hS
      rw [withDensity_apply _ hS, Measure.restrict_restrict hS, inter_comm]
    have hQle : ∀ k, Q k ω ≤ ν (W k) := by
      intro k
      rw [hνW _ (hWm k)]
      calc Q k ω ≤ ∑ j ∈ Finset.range (2 ^ k),
            ∫⁻ u in Ioc (grid t k j) (grid t k (j + 1)) ∩ W k, f u := by
            refine Finset.sum_le_sum fun j _ => ?_
            by_cases hj : ω ∈ A k j
            · rw [indicator_of_mem hj]
              apply le_of_eq
              rw [inter_comm, ← Measure.restrict_restrict (hWm k), ← lintegral_indicator (hWm k)]
              refine setLIntegral_congr_fun measurableSet_Ioc fun u hu => ?_
              by_cases huW : u ∈ W k
              · rw [indicator_of_mem huW]
              · rw [indicator_of_notMem huW]
                have hle : C (u - t / 2 ^ k) ω ≤ c := by
                  refine (hCmono ω ?_).trans hj
                  have := grid_succ_le ht.1 k j
                  linarith [hu.2]
                have hCu : C u ω ≤ c := by
                  by_contra hcu
                  exact huW ⟨(grid_nonneg ht.1 k j).trans_lt hu.1, not_le.1 hcu, hle⟩
                simp [hH u ω hCu]
            · rw [indicator_of_notMem hj]; exact zero_le
        _ = ∫⁻ u in (⋃ j ∈ Finset.range (2 ^ k), Ioc (grid t k j) (grid t k (j + 1))) ∩ W k,
              f u := by
            rw [iUnion₂_inter]
            refine (lintegral_biUnion_finset ?_ (fun _ _ => measurableSet_Ioc.inter (hWm k)) _).symm
            exact (hdisj k).mono fun j => inter_subset_left
        _ ≤ _ := lintegral_mono_set (inter_subset_inter_left _ (hunion k))
    have hanti : Antitone W := by
      intro k k' hkk' u hu
      refine ⟨hu.1, hu.2.1, (hCmono ω ?_).trans hu.2.2⟩
      have : t / 2 ^ k' ≤ t / 2 ^ k :=
        div_le_div_of_nonneg_left ht.1 (by positivity) (pow_le_pow_right₀ one_le_two hkk')
      linarith
    have hempty : (⋂ k, W k) = ∅ := by
      ext u
      simp only [mem_iInter, mem_empty_iff_false, iff_false, not_forall]
      by_contra hall
      push Not at hall
      have hcu := (hall 0).2.1
      have hu0 : 0 < u := (hall 0).1
      obtain ⟨v, hvu, hcv⟩ := hCl ω u hu0 c hcu
      obtain ⟨k, hk⟩ := (hδ.eventually (gt_mem_nhds (sub_pos.2 hvu))).exists
      have := (hall k).2.2
      exact absurd ((hcv.trans_le (hCmono ω (by linarith))).trans_le this) (lt_irrefl _)
    have hlim := tendsto_measure_iInter_atTop (μ := ν) (fun k => (hWm k).nullMeasurableSet) hanti
      ⟨0, by
        rw [hνW _ (hWm 0)]
        exact ((lintegral_mono_set inter_subset_left).trans_lt hω).ne⟩
    rw [hempty, measure_empty] at hlim
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun k => zero_le) hQle
  have hlimQ : Tendsto (fun k => ∫⁻ ω, Q k ω ∂P) atTop (𝓝 0) := by
    have := tendsto_lintegral_of_dominated_convergence' (fun ω => ∫⁻ u in Ioc 0 t, ‖H u ω‖ₑ ^ 2)
      hQm (fun k => Eventually.of_forall (hbound k)) hE.ne hpt
    simpa using this
  have hzero : ∫⁻ ω, {ω | C t ω ≤ c}.indicator (fun ω => ‖I t ω‖ₑ ^ 2) ω ∂P = 0 :=
    le_antisymm (ge_of_tendsto' hlimQ hstep1) zero_le
  have hmeas : AEMeasurable (fun ω => {ω | C t ω ≤ c}.indicator (fun ω => ‖I t ω‖ₑ ^ 2) ω) P :=
    ((hI t ht).2.1.aestronglyMeasurable.enorm.pow_const 2).indicator
      (naturalSigma_le _ _ (measurableSet_le (hCm t ht) measurable_const))
  filter_upwards [(lintegral_eq_zero_iff' hmeas).1 hzero] with ω hω hct
  rw [Pi.zero_apply, indicator_of_mem (show ω ∈ {ω | C t ω ≤ c} from hct)] at hω
  simpa using hω

/-- **Subgoal** (Itô infrastructure for Prop. 5.4, locality along a clock): **Locality along an adapted clock.** If `H(u, ω) = 0` whenever `C(u, ω) ≤ c`, then a.s.
`I(t) = 0` for every `t ∈ [0, T]` with `C(t) ≤ c`. -/
theorem ae_forall_eq_zero_of_clock (x : Rd d) (hT : 0 ≤ T)
    {H : ℝ → CanonicalWienerSpace d T → Rd d}
    {I : ℝ → CanonicalWienerSpace d T → ℝ} (hI : ∀ t ∈ Icc 0 T, IsL2ItoIntegral x H t (I t))
    (hIc : ∀ᵐ ω ∂CanonicalWienerSpace.P (T := T) x, ContinuousOn (fun t => I t ω) (Icc 0 T))
    {C : ℝ → CanonicalWienerSpace d T → ℝ≥0∞}
    (hCm : ∀ t ∈ Icc 0 T, Measurable[IsItoIntegral.naturalSigma d T t] (C t))
    (hCmono : ∀ ω, Monotone fun t => C t ω)
    (hCl : ∀ ω u, 0 < u → ∀ c', c' < C u ω → ∃ v < u, c' < C v ω) {c : ℝ≥0∞}
    (hH : ∀ u ω, C u ω ≤ c → H u ω = 0) :
    ∀ᵐ ω ∂CanonicalWienerSpace.P (T := T) x, ∀ t ∈ Icc 0 T, C t ω ≤ c → I t ω = 0 := by
  have hq : ∀ᵐ ω ∂CanonicalWienerSpace.P (T := T) x, ∀ q : ℚ, (q : ℝ) ∈ Icc 0 T →
      C q ω ≤ c → I q ω = 0 := by
    rw [ae_all_iff]; intro q
    by_cases hqT : (q : ℝ) ∈ Icc 0 T
    · filter_upwards [ae_eq_zero_of_clock_fixed x hT hI hCm hCmono hCl hH hqT] with ω h _ using h
    · exact Eventually.of_forall fun ω h => absurd h hqT
  filter_upwards [hq, hIc, ae_eq_zero_at_zero x hT (hI 0 ⟨le_rfl, hT⟩)] with ω hq hc h0 t ht hct
  rcases ht.1.eq_or_lt with h | htpos
  · subst h; exact h0
  have hex : ∀ n : ℕ, ∃ q : ℚ, max 0 (t - 1 / (n + 1)) < q ∧ (q : ℝ) < t := fun n =>
    exists_rat_btwn (max_lt htpos (by
      have : (0 : ℝ) < 1 / (n + 1) := by positivity
      linarith))
  choose q hq1 hq2 using hex
  have hqt : Tendsto (fun n => (q n : ℝ)) atTop (𝓝 t) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le (g := fun n : ℕ => t - 1 / ((n : ℝ) + 1))
      (h := fun _ => t) ?_ tendsto_const_nhds (fun n => ((le_max_right _ _).trans (hq1 n).le))
      (fun n => (hq2 n).le)
    have := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    simpa using tendsto_const_nhds.sub this
  have hqI : ∀ n, (q n : ℝ) ∈ Icc 0 T := fun n =>
    ⟨(le_max_left _ _).trans (hq1 n).le, (hq2 n).le.trans ht.2⟩
  have hlim : Tendsto (fun n => I (q n) ω) atTop (𝓝 (I t ω)) :=
    (hc t ht).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hqt, Eventually.of_forall hqI⟩)
  have hz : ∀ n, I (q n) ω = 0 := fun n =>
    hq (q n) (hqI n) ((hCmono ω (hq2 n).le).trans hct)
  simp only [hz] at hlim
  exact tendsto_nhds_unique hlim tendsto_const_nhds

end itoLocality

end WeakPathwiseIto
