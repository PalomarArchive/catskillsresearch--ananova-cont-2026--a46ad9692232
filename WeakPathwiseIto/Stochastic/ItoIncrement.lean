/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache-2.0 license as described in file LICENSE.
-/
module

public import Mathlib
public import WeakPathwiseIto.Main.ItoL2Theory

/-! # Increments of the `L²` Itô integral (infrastructure for Proposition 5.4)

For the `L²` Itô integral `I` of a progressive integrand `H` (`IsL2ItoIntegral`):

* `isL2ItoIntegral_afterIntegrand`: for `A ∈ 𝓕_a`, `1_A (I(b) - I(a))` is the `L²` integral at time `b`
  of `1_{u > a} 1_A H(u)`;
* `lintegral_indicator_sub_sq`: the conditional isometry `E[1_A (I(b) - I(a))²] = E[1_A ∫_a^b |H|²]`;
* `integral_mul_sub_eq_zero`: increments are orthogonal to `L²` variables measurable at the left
  endpoint;
* `lintegral_sq_sum_indicator_sub`: for `A_j ∈ 𝓕_{r_j}`,
  `E (∑_j 1_{A_j} (I(r_{j+1}) - I(r_j)))² = ∑_j E[1_{A_j} ∫_{r_j}^{r_{j+1}} |H|²]`.

These are the discrete stopping arguments used for the general local Itô integral
(`Stochastic/GeneralLocalIto.lean`). -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Set ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace

namespace WeakPathwiseIto

namespace itoIncrement

open itoL2

variable {d : ℕ} {T : ℝ}

open scoped Classical in
/-- The integrand `1_{u > a} 1_A(ω) H(u, ω)`. -/
def afterIntegrand (H : ℝ → CanonicalWienerSpace d T → Rd d) (a : ℝ)
    (A : Set (CanonicalWienerSpace d T)) (u : ℝ) (ω : CanonicalWienerSpace d T) : Rd d :=
  if a < u ∧ ω ∈ A then H u ω else 0

/-- **Subgoal** (Itô infrastructure for Prop. 5.4, increments of the L² Itô integral): helper lemma `afterIntegrand_enorm_le`. -/
theorem afterIntegrand_enorm_le (H : ℝ → CanonicalWienerSpace d T → Rd d) (a : ℝ)
    (A : Set (CanonicalWienerSpace d T)) (u : ℝ) (ω : CanonicalWienerSpace d T) :
    ‖afterIntegrand H a A u ω‖ₑ ≤ ‖H u ω‖ₑ := by
  unfold afterIntegrand; split_ifs <;> simp

/-- **Subgoal** (Itô infrastructure for Prop. 5.4, increments of the L² Itô integral): helper lemma `afterIntegrand_sub`. -/
theorem afterIntegrand_sub (H H' : ℝ → CanonicalWienerSpace d T → Rd d) (a : ℝ)
    (A : Set (CanonicalWienerSpace d T)) (u : ℝ) (ω : CanonicalWienerSpace d T) :
    afterIntegrand H a A u ω - afterIntegrand H' a A u ω =
      afterIntegrand (fun u ω => H u ω - H' u ω) a A u ω := by
  unfold afterIntegrand; split_ifs <;> simp

/-- **Subgoal** (Itô infrastructure for Prop. 5.4, increments of the L² Itô integral): helper lemma `isProgressive_afterIntegrand`. -/
theorem isProgressive_afterIntegrand {H : ℝ → CanonicalWienerSpace d T → Rd d}
    (hH : IsProgressive H) {a : ℝ} {A : Set (CanonicalWienerSpace d T)}
    (hA : MeasurableSet[IsItoIntegral.naturalSigma d T a] A) :
    IsProgressive (afterIntegrand H a A) := by
  classical
  intro r hr
  by_cases hra : r ≤ a
  · have : (fun p : Icc (0 : ℝ) r × CanonicalWienerSpace d T => afterIntegrand H a A p.1 p.2) =
        fun _ => 0 := by
      funext p
      simp only [afterIntegrand]
      rw [ite_eq_right_iff.2]
      intro h
      exact absurd (h.1.trans_le p.1.2.2) (not_lt.2 hra)
    rw [this]; exact measurable_const
  · push Not at hra
    have hA' : MeasurableSet[IsItoIntegral.naturalSigma d T r] A := naturalSigma_mono hra.le _ hA
    refine Measurable.ite ?_ (hH r hr) measurable_const
    have h1 : MeasurableSet[MeasurableSpace.prod inferInstance (IsItoIntegral.naturalSigma d T r)]
        {p : Icc (0 : ℝ) r × CanonicalWienerSpace d T | a < (p.1 : ℝ)} :=
      measurableSet_lt (@measurable_const _ _ _ (MeasurableSpace.prod inferInstance
        (IsItoIntegral.naturalSigma d T r)) _)
        (measurable_subtype_coe.comp (@measurable_fst _ _ inferInstance
          (IsItoIntegral.naturalSigma d T r)))
    have h2 : MeasurableSet[MeasurableSpace.prod inferInstance (IsItoIntegral.naturalSigma d T r)]
        (Prod.snd ⁻¹' A : Set (Icc (0 : ℝ) r × CanonicalWienerSpace d T)) := measurable_snd hA'
    exact @MeasurableSet.inter _ (MeasurableSpace.prod inferInstance
      (IsItoIntegral.naturalSigma d T r)) _ _ h1 h2

/-- **Subgoal** (Itô infrastructure for Prop. 5.4, increments of the L² Itô integral): `v(max y' a) - v(max y a) = (v y' - v y) - (v(min y' a) - v(min y a))`. -/
theorem max_sub_max_eq {E : Type*} [AddCommGroup E] (v : ℝ → E) (y y' a : ℝ) :
    v (max y' a) - v (max y a) = (v y' - v y) - (v (min y' a) - v (min y a)) := by
  rcases le_total y a with h | h <;> rcases le_total y' a with h' | h' <;>
    simp only [max_eq_left, max_eq_right, min_eq_left, min_eq_right, h, h'] <;> abel

/-- The grid `0, max(s_0, a), …, max(s_k, a)`. -/
def afterGrid {k : ℕ} (s : Fin (k + 1) → ℝ) (a : ℝ) : Fin (k + 1 + 1) → ℝ :=
  Fin.cons 0 (fun j => max (s j) a)

/-- The coefficients `0, 1_A ξ_0, …, 1_A ξ_{k-1}`. -/
def afterCoeff {k : ℕ} (ξ : Fin k → CanonicalWienerSpace d T → Rd d)
    (A : Set (CanonicalWienerSpace d T)) : Fin (k + 1) → CanonicalWienerSpace d T → Rd d :=
  Fin.cons 0 (fun j => A.indicator (ξ j))

/-- **Subgoal** (Itô infrastructure for Prop. 5.4, increments of the L² Itô integral): helper lemma `afterGrid_castSucc_succ`. -/
theorem afterGrid_castSucc_succ {k : ℕ} (s : Fin (k + 1) → ℝ) (a : ℝ) (j : Fin k) :
    afterGrid s a j.succ.castSucc = max (s j.castSucc) a := by
  rw [← Fin.succ_castSucc]; simp [afterGrid]

/-- **Subgoal** (Itô infrastructure for Prop. 5.4, increments of the L² Itô integral): helper lemma `afterGrid_succ_succ`. -/
theorem afterGrid_succ_succ {k : ℕ} (s : Fin (k + 1) → ℝ) (a : ℝ) (j : Fin k) :
    afterGrid s a j.succ.succ = max (s j.succ) a := by
  simp [afterGrid]

/-- **Subgoal** (Itô infrastructure for Prop. 5.4, increments of the L² Itô integral): helper lemma `monotone_afterGrid`. -/
theorem monotone_afterGrid {k : ℕ} {s : Fin (k + 1) → ℝ} (hs : Monotone s) {a : ℝ}
    (ha : 0 ≤ a) : Monotone (afterGrid s a) := by
  rw [Fin.monotone_iff_le_succ]
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [afterGrid, ha]
  · rw [← Fin.succ_castSucc]
    simp only [afterGrid, Fin.cons_succ]
    exact max_le_max (hs (Fin.castSucc_le_succ j)) le_rfl

/-- **Subgoal** (Itô infrastructure for Prop. 5.4, increments of the L² Itô integral): helper lemma `elementaryValue_after`. -/
theorem elementaryValue_after {k : ℕ} (s : Fin (k + 1) → ℝ) (a : ℝ)
    (ξ : Fin k → CanonicalWienerSpace d T → Rd d) (A : Set (CanonicalWienerSpace d T))
    (u : ℝ) (ω : CanonicalWienerSpace d T) :
    IsItoIntegral.elementaryValue (afterGrid s a) (afterCoeff ξ A) u ω =
      afterIntegrand (IsItoIntegral.elementaryValue s ξ) a A u ω := by
  classical
  unfold IsItoIntegral.elementaryValue afterIntegrand
  rw [Fin.sum_univ_succ]
  have h0 : ∀ S : Set ℝ, S.indicator (fun _ => (afterCoeff ξ A 0 ω)) u = 0 := fun S => by
    simp [afterCoeff]
  rw [h0, zero_add]
  simp only [afterCoeff, Fin.cons_succ]
  split_ifs with hc
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [afterGrid_castSucc_succ, afterGrid_succ_succ, indicator_of_mem hc.2]
    have : u ∈ Ioc (max (s j.castSucc) a) (max (s j.succ) a) ↔ u ∈ Ioc (s j.castSucc) (s j.succ) := by
      simp only [mem_Ioc, max_lt_iff, le_max_iff]
      constructor
      · rintro ⟨⟨h1, -⟩, h2 | h2⟩
        · exact ⟨h1, h2⟩
        · exact absurd hc.1 (not_lt.2 h2)
      · rintro ⟨h1, h2⟩; exact ⟨⟨h1, hc.1⟩, Or.inl h2⟩
    by_cases hm : u ∈ Ioc (s j.castSucc) (s j.succ)
    · rw [indicator_of_mem hm, indicator_of_mem (this.2 hm)]
    · rw [indicator_of_notMem hm, indicator_of_notMem (fun h => hm (this.1 h))]
  · refine Finset.sum_eq_zero fun j _ => ?_
    rw [afterGrid_castSucc_succ, afterGrid_succ_succ]
    by_cases hω : ω ∈ A
    · have hu : ¬ a < u := fun h => hc ⟨h, hω⟩
      exact indicator_of_notMem (fun h : u ∈ Ioc _ _ =>
        hu ((le_max_right _ _).trans_lt h.1)) _
    · simp [indicator_of_notMem hω]

/-- **Subgoal** (Itô infrastructure for Prop. 5.4, increments of the L² Itô integral): helper lemma `elementaryIntegral_after`. -/
theorem elementaryIntegral_after {k : ℕ} (s : Fin (k + 1) → ℝ) (a : ℝ)
    (ξ : Fin k → CanonicalWienerSpace d T → Rd d) (A : Set (CanonicalWienerSpace d T))
    (ω : CanonicalWienerSpace d T) :
    IsItoIntegral.elementaryIntegral (afterGrid s a) (afterCoeff ξ A) ω =
      A.indicator (IsItoIntegral.elementaryIntegral s ξ -
        IsItoIntegral.elementaryIntegral (fun j => min (s j) a) ξ) ω := by
  classical
  unfold IsItoIntegral.elementaryIntegral
  rw [Fin.sum_univ_succ]
  simp only [afterCoeff, Fin.cons_zero, Pi.zero_apply, inner_zero_left, zero_add, Fin.cons_succ]
  by_cases hω : ω ∈ A
  · rw [indicator_of_mem hω]
    simp only [Pi.sub_apply, ← Finset.sum_sub_distrib, ← inner_sub_right]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [afterGrid_castSucc_succ, afterGrid_succ_succ, indicator_of_mem hω,
      max_sub_max_eq (CanonicalWienerSpace.path ω)]
  · rw [indicator_of_notMem hω]
    simp [indicator_of_notMem hω]


/-- **Subgoal** (Itô infrastructure for Prop. 5.4, increments of the L² Itô integral): The truncated elementary integrals `∫ (H_n 1_{u ≤ a}) dB` of an approximating sequence for `I(b)`
converge in `L²` to `I(a)`. -/
theorem tendsto_truncated (x : Rd d) {H : ℝ → CanonicalWienerSpace d T → Rd d} {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T) {Ia Ib : CanonicalWienerSpace d T → ℝ}
    (hIa : IsL2ItoIntegral x H a Ia) (hIb : IsL2ItoIntegral x H b Ib) {k : ℕ → ℕ}
    {s : ∀ n, Fin (k n + 1) → ℝ} {ξ : ∀ n, Fin (k n) → CanonicalWienerSpace d T → Rd d}
    (hs : ∀ n, Monotone (s n) ∧ s n 0 = 0 ∧ s n (Fin.last (k n)) = b)
    (hξ : ∀ n j, Measurable[IsItoIntegral.naturalSigma d T (s n j.castSucc)] (ξ n j))
    (hξ2 : ∀ n j, MemLp (ξ n j) 2 (CanonicalWienerSpace.P (T := T) x))
    (hL : Tendsto (fun n => eLpNorm (IsItoIntegral.elementaryIntegral (s n) (ξ n) - Ib) 2
        (CanonicalWienerSpace.P (T := T) x)) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (IsItoIntegral.elementaryIntegral (fun j => min (s n j) a) (ξ n)
        - Ia) 2 (CanonicalWienerSpace.P (T := T) x)) atTop (𝓝 0) := by
  have _inst := CanonicalWienerSpace.isProbabilityMeasure_P (T := T) x
  have hX : ∀ n, MemLp (IsItoIntegral.elementaryIntegral (s n) (ξ n)) 2
      (CanonicalWienerSpace.P (T := T) x) := fun n =>
    memLp_elementaryIntegral x (hs n).1 (hs n).2.1 (by rw [(hs n).2.2]; exact hb) (hξ n)
      (hξ2 n)
  have hc := tendsto_eLpNorm_condExp (naturalSigma_le (d := d) (T := T) a) hX hIb.2.1 hL
  have hce := condExp_isL2ItoIntegral x ha hab hb hIb hIa
  refine hc.congr fun n => eLpNorm_congr_ae (EventuallyEq.sub ?_ hce)
  exact condExp_elementaryIntegral x (hs n).1 (hs n).2.1 (by rw [(hs n).2.2]; exact hb)
    (hξ n) (hξ2 n) ha (hab.trans hb)

/-- **Subgoal** (Itô infrastructure for Prop. 5.4, increments of the L² Itô integral): For `A ∈ 𝓕_a`, `1_A (I(b) - I(a))` is the `L²` Itô integral at time `b` of `1_{u > a} 1_A H(u)`. -/
theorem isL2ItoIntegral_afterIntegrand (x : Rd d) {H : ℝ → CanonicalWienerSpace d T → Rd d}
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T) {A : Set (CanonicalWienerSpace d T)}
    (hA : MeasurableSet[IsItoIntegral.naturalSigma d T a] A)
    {Ia Ib : CanonicalWienerSpace d T → ℝ} (hIa : IsL2ItoIntegral x H a Ia)
    (hIb : IsL2ItoIntegral x H b Ib) :
    IsL2ItoIntegral x (afterIntegrand H a A) b (A.indicator (Ib - Ia)) := by
  have _inst := CanonicalWienerSpace.isProbabilityMeasure_P (T := T) x
  have hAm : MeasurableSet A := naturalSigma_le a _ hA
  have hLa := fun k s ξ hs hξ hξ2 hL => tendsto_truncated (k := k) (s := s) (ξ := ξ) x ha hab hb
    hIa hIb hs hξ hξ2 hL
  obtain ⟨hH, hIb2, hfin, k, s, ξ, hs, hξ, hξ2, hE, hL⟩ := hIb
  have hLa' := hLa k s ξ hs hξ hξ2 hL
  refine ⟨isProgressive_afterIntegrand hH hA, (hIb2.sub hIa.2.1).indicator hAm.nullMeasurableSet, ?_,
    fun n => k n + 1, fun n => afterGrid (s n) a, fun n => afterCoeff (ξ n) A, ?_, ?_, ?_, ?_, ?_⟩
  · refine lt_of_le_of_lt (lintegral_mono fun ω => lintegral_mono fun u => ?_) hfin
    gcongr
    exact afterIntegrand_enorm_le H a A u ω
  · intro n
    refine ⟨monotone_afterGrid (hs n).1 ha, by simp [afterGrid], ?_⟩
    rw [show (Fin.last (k n + 1)) = (Fin.last (k n)).succ from rfl]
    simp [afterGrid, (hs n).2.2, hab]
  · intro n j
    refine Fin.cases ?_ (fun i => ?_) j
    · simp only [afterCoeff, Fin.cons_zero]; exact measurable_const
    · refine (show Measurable[IsItoIntegral.naturalSigma d T (max (s n i.castSucc) a)]
        (A.indicator (ξ n i)) from ?_)
      exact ((hξ n i).mono (naturalSigma_mono (le_max_left _ _)) le_rfl).indicator
        (naturalSigma_mono (le_max_right _ _) _ hA)
  · intro n j
    refine Fin.cases ?_ (fun i => ?_) j
    · simp only [afterCoeff, Fin.cons_zero]; exact MemLp.zero
    · simp only [afterCoeff, Fin.cons_succ]; exact (hξ2 n i).indicator hAm.nullMeasurableSet
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hE (fun n => zero_le)
      fun n => lintegral_mono fun ω => lintegral_mono fun u => ?_
    rw [elementaryValue_after, afterIntegrand_sub]
    gcongr
    exact afterIntegrand_enorm_le _ a A u ω
  · have hle : ∀ n, eLpNorm (IsItoIntegral.elementaryIntegral (afterGrid (s n) a)
        (afterCoeff (ξ n) A) - A.indicator (Ib - Ia)) 2 (CanonicalWienerSpace.P (T := T) x) ≤
        eLpNorm (IsItoIntegral.elementaryIntegral (s n) (ξ n) - Ib) 2
          (CanonicalWienerSpace.P (T := T) x) +
        eLpNorm (IsItoIntegral.elementaryIntegral (fun j => min (s n j) a) (ξ n) - Ia) 2
          (CanonicalWienerSpace.P (T := T) x) := by
      intro n
      have heq : IsItoIntegral.elementaryIntegral (afterGrid (s n) a) (afterCoeff (ξ n) A) -
          A.indicator (Ib - Ia) = A.indicator
            ((IsItoIntegral.elementaryIntegral (s n) (ξ n) - Ib) -
              (IsItoIntegral.elementaryIntegral (fun j => min (s n j) a) (ξ n) - Ia)) := by
        funext ω
        rw [Pi.sub_apply, elementaryIntegral_after]
        by_cases hω : ω ∈ A
        · simp only [indicator_of_mem hω, Pi.sub_apply]; ring
        · simp [indicator_of_notMem hω]
      rw [heq]
      refine (eLpNorm_indicator_le _ hAm.nullMeasurableSet).trans (eLpNorm_sub_le one_le_two)
    have hsum := hL.add hLa'
    rw [add_zero] at hsum
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
      (fun n => zero_le) hle

/-- **Subgoal** (Itô infrastructure for Prop. 5.4, increments of the L² Itô integral): **Conditional isometry**: for `A ∈ 𝓕_a`, `E[1_A (I(b) - I(a))²] = E[1_A ∫_a^b |H|²]`. -/
theorem lintegral_indicator_sub_sq (x : Rd d) {H : ℝ → CanonicalWienerSpace d T → Rd d}
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T) {A : Set (CanonicalWienerSpace d T)}
    (hA : MeasurableSet[IsItoIntegral.naturalSigma d T a] A)
    {Ia Ib : CanonicalWienerSpace d T → ℝ} (hIa : IsL2ItoIntegral x H a Ia)
    (hIb : IsL2ItoIntegral x H b Ib) :
    ∫⁻ ω, A.indicator (fun ω => ‖Ib ω - Ia ω‖ₑ ^ 2) ω ∂CanonicalWienerSpace.P (T := T) x =
      ∫⁻ ω, A.indicator (fun ω => ∫⁻ u in Ioc a b, ‖H u ω‖ₑ ^ 2) ω
        ∂CanonicalWienerSpace.P (T := T) x := by
  classical
  have h := lintegral_sq_isL2ItoIntegral x ⟨ha.trans hab, hb⟩
    (isL2ItoIntegral_afterIntegrand x ha hab hb hA hIa hIb)
  convert h using 1
  · refine lintegral_congr fun ω => ?_
    by_cases hω : ω ∈ A <;> simp [indicator_of_mem, indicator_of_notMem, hω]
  · refine lintegral_congr fun ω => ?_
    by_cases hω : ω ∈ A
    · rw [indicator_of_mem hω]
      have : ∀ u, ‖afterIntegrand H a A u ω‖ₑ ^ 2 = (Ioi a).indicator (fun u => ‖H u ω‖ₑ ^ 2) u := by
        intro u
        by_cases hu : a < u
        · simp [afterIntegrand, hu, hω]
        · simp [afterIntegrand, hu]
      simp_rw [this]
      rw [lintegral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
        inter_comm, Ioc_inter_Ioi, max_eq_right ha]
    · rw [indicator_of_notMem hω]
      simp [afterIntegrand, hω]

/-- **Subgoal** (Itô infrastructure for Prop. 5.4, increments of the L² Itô integral): `I(0) = 0` almost surely. -/
theorem ae_eq_zero_at_zero (x : Rd d) {H : ℝ → CanonicalWienerSpace d T → Rd d} (hT : 0 ≤ T)
    {I : CanonicalWienerSpace d T → ℝ} (hI : IsL2ItoIntegral x H 0 I) :
    I =ᵐ[CanonicalWienerSpace.P (T := T) x] 0 := by
  have h := lintegral_sq_isL2ItoIntegral x ⟨le_rfl, hT⟩ hI
  simp only [Ioc_self, Measure.restrict_empty, lintegral_zero_measure, lintegral_zero] at h
  have hm : AEMeasurable (fun ω => ‖I ω‖ₑ ^ 2) (CanonicalWienerSpace.P (T := T) x) :=
    hI.2.1.aestronglyMeasurable.enorm.pow_const 2
  filter_upwards [(lintegral_eq_zero_iff' hm).1 h] with ω hω
  simpa using hω

/-- **Subgoal** (Itô infrastructure for Prop. 5.4, increments of the L² Itô integral): Increments are orthogonal to `L²` variables that are (a.e.) `𝓕_a`-measurable. -/
theorem integral_mul_sub_eq_zero (x : Rd d) {H : ℝ → CanonicalWienerSpace d T → Rd d}
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T)
    {Ia Ib : CanonicalWienerSpace d T → ℝ} (hIa : IsL2ItoIntegral x H a Ia)
    (hIb : IsL2ItoIntegral x H b Ib) {Z : CanonicalWienerSpace d T → ℝ}
    (hZ : MemLp Z 2 (CanonicalWienerSpace.P (T := T) x))
    (hZm : AEStronglyMeasurable[IsItoIntegral.naturalSigma d T a] Z
      (CanonicalWienerSpace.P (T := T) x)) :
    ∫ ω, Z ω * (Ib ω - Ia ω) ∂CanonicalWienerSpace.P (T := T) x = 0 := by
  have _inst := CanonicalWienerSpace.isProbabilityMeasure_P (T := T) x
  set P := CanonicalWienerSpace.P (T := T) x
  have hm := naturalSigma_le (d := d) (T := T) a
  have hZb : Integrable (Z * Ib) P := hZ.integrable_mul hIb.2.1
  have hZa : Integrable (Z * Ia) P := hZ.integrable_mul hIa.2.1
  have hce := condExp_isL2ItoIntegral x ha hab hb hIb hIa
  have h1 : ∫ ω, (Z * Ib) ω ∂P = ∫ ω, (Z * Ia) ω ∂P := by
    rw [← integral_condExp hm]
    refine integral_congr_ae ?_
    filter_upwards [condExp_mul_of_aestronglyMeasurable_left hZm hZb (hIb.2.1.integrable one_le_two),
      hce] with ω h1 h2
    rw [h1, Pi.mul_apply, Pi.mul_apply, h2]
  have : ∫ ω, Z ω * (Ib ω - Ia ω) ∂P = ∫ ω, (Z * Ib) ω ∂P - ∫ ω, (Z * Ia) ω ∂P := by
    rw [← integral_sub hZb hZa]
    exact integral_congr_ae (Eventually.of_forall fun ω => by simp [mul_sub])
  rw [this, h1, sub_self]

/-- **Subgoal** (Itô infrastructure for Prop. 5.4, increments of the L² Itô integral): `∫⁻ |f|² = ofReal ∫ f²` for `f ∈ L²`. -/
theorem lintegral_enorm_sq_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f : Ω → ℝ}
    (hf : MemLp f 2 μ) : ∫⁻ ω, ‖f ω‖ₑ ^ 2 ∂μ = ENNReal.ofReal (∫ ω, f ω ^ 2 ∂μ) := by
  rw [ofReal_integral_eq_lintegral_ofReal hf.integrable_sq
    (Eventually.of_forall fun ω => sq_nonneg _)]
  refine lintegral_congr fun ω => ?_
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), Real.norm_eq_abs, sq_abs]

/-- **Subgoal** (Itô infrastructure for Prop. 5.4, increments of the L² Itô integral): Pythagoras in `L²` (in `∫⁻` form). -/
theorem lintegral_sq_add_of_orth {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f g : Ω → ℝ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) (h : ∫ ω, f ω * g ω ∂μ = 0) :
    ∫⁻ ω, ‖f ω + g ω‖ₑ ^ 2 ∂μ = ∫⁻ ω, ‖f ω‖ₑ ^ 2 ∂μ + ∫⁻ ω, ‖g ω‖ₑ ^ 2 ∂μ := by
  have hfg : MemLp (fun ω => f ω + g ω) 2 μ := hf.add hg
  rw [lintegral_enorm_sq_eq hfg, lintegral_enorm_sq_eq hf, lintegral_enorm_sq_eq hg,
    ← ENNReal.ofReal_add (integral_nonneg fun _ => sq_nonneg _)
      (integral_nonneg fun _ => sq_nonneg _)]
  congr 1
  have hfg' : Integrable (fun ω => f ω * g ω) μ := hf.integrable_mul hg
  have e : (fun ω => (f ω + g ω) ^ 2) = fun ω => (f ω ^ 2 + g ω ^ 2) + 2 * (f ω * g ω) := by
    funext ω; ring
  rw [e, integral_add (f := fun ω => f ω ^ 2 + g ω ^ 2) (g := fun ω => 2 * (f ω * g ω))
    (hf.integrable_sq.add hg.integrable_sq) (hfg'.const_mul 2),
    integral_add (f := fun ω => f ω ^ 2) (g := fun ω => g ω ^ 2) hf.integrable_sq hg.integrable_sq,
    integral_const_mul, h]
  ring

/-- **Subgoal** (Itô infrastructure for Prop. 5.4, increments of the L² Itô integral): An `L²` Itô integral at time `t` has an `𝓕_u`-strongly measurable version for `u ≥ t`. -/
theorem exists_stronglyMeasurable_version (x : Rd d) {H : ℝ → CanonicalWienerSpace d T → Rd d}
    {t u : ℝ} (ht : t ∈ Icc 0 T) (htu : t ≤ u) {I : CanonicalWienerSpace d T → ℝ}
    (hI : IsL2ItoIntegral x H t I) :
    ∃ g : CanonicalWienerSpace d T → ℝ, StronglyMeasurable[IsItoIntegral.naturalSigma d T u] g ∧
      I =ᵐ[CanonicalWienerSpace.P (T := T) x] g :=
  ⟨_, stronglyMeasurable_condExp.mono (naturalSigma_mono htu),
    (condExp_self_isL2ItoIntegral x ht hI).symm⟩

/-- **Subgoal** (Itô infrastructure for Prop. 5.4, increments of the L² Itô integral): **Discrete stopped sums**: for a grid `0 ≤ r_0 ≤ r_1 ≤ ⋯ ≤ r_N ≤ T` and `A_j ∈ 𝓕_{r_j}`,
`E (∑_{j<N} 1_{A_j} (I(r_{j+1}) - I(r_j)))² = ∑_{j<N} E[1_{A_j} ∫_{r_j}^{r_{j+1}} |H|²]`. -/
theorem lintegral_sq_sum_indicator_sub (x : Rd d) {H : ℝ → CanonicalWienerSpace d T → Rd d}
    {I : ℝ → CanonicalWienerSpace d T → ℝ} (hI : ∀ t ∈ Icc 0 T, IsL2ItoIntegral x H t (I t))
    {r : ℕ → ℝ} (hr : Monotone r) (hr0 : 0 ≤ r 0) {A : ℕ → Set (CanonicalWienerSpace d T)}
    (hA : ∀ j, MeasurableSet[IsItoIntegral.naturalSigma d T (r j)] (A j)) :
    ∀ N : ℕ, r N ≤ T →
    ∫⁻ ω, ‖∑ j ∈ Finset.range N, (A j).indicator (fun ω => I (r (j + 1)) ω - I (r j) ω) ω‖ₑ ^ 2
        ∂CanonicalWienerSpace.P (T := T) x =
      ∑ j ∈ Finset.range N, ∫⁻ ω, (A j).indicator
        (fun ω => ∫⁻ u in Ioc (r j) (r (j + 1)), ‖H u ω‖ₑ ^ 2) ω
        ∂CanonicalWienerSpace.P (T := T) x := by
  have _inst := CanonicalWienerSpace.isProbabilityMeasure_P (T := T) x
  set P := CanonicalWienerSpace.P (T := T) x
  have hrI : ∀ j, r j ≤ T → r j ∈ Icc 0 T := fun j hj => ⟨hr0.trans (hr (Nat.zero_le j)), hj⟩
  have hAm : ∀ j, MeasurableSet (A j) := fun j => naturalSigma_le _ _ (hA j)
  -- each summand
  set X : ℕ → CanonicalWienerSpace d T → ℝ :=
    fun j ω => (A j).indicator (fun ω => I (r (j + 1)) ω - I (r j) ω) ω with hX
  have hXmem : ∀ j, r (j + 1) ≤ T → MemLp (X j) 2 P := fun j hj =>
    (((hI _ (hrI _ hj)).2.1.sub (hI _ (hrI _ ((hr (Nat.le_succ j)).trans hj))).2.1)).indicator
      (hAm j).nullMeasurableSet
  intro N
  induction N with
  | zero => intro _; simp
  | succ N ih =>
    intro hN
    have hN' : r N ≤ T := (hr (Nat.le_succ N)).trans hN
    have hS : MemLp (fun ω => ∑ j ∈ Finset.range N, X j ω) 2 P := by
      refine memLp_finsetSum _ fun j hj => ?_
      exact hXmem j ((hr (Nat.succ_le_of_lt (Finset.mem_range.1 hj))).trans hN')
    simp only [Finset.sum_range_succ]
    -- strongly measurable versions
    have hmin : ∀ j, min (r j) (r N) ∈ Icc 0 T := fun j =>
      ⟨le_min (hr0.trans (hr (Nat.zero_le j))) (hr0.trans (hr (Nat.zero_le N))),
        (min_le_right _ _).trans hN'⟩
    choose g hg hge using fun j : ℕ =>
      exists_stronglyMeasurable_version x (u := r N) (hmin j) (min_le_right _ _) (hI _ (hmin j))
    have hZm : AEStronglyMeasurable[IsItoIntegral.naturalSigma d T (r N)]
        ((A N).indicator fun ω => ∑ j ∈ Finset.range N, X j ω) P := by
      refine ⟨(A N).indicator fun ω => ∑ j ∈ Finset.range N,
        (A j).indicator (fun ω => g (j + 1) ω - g j ω) ω, ?_, ?_⟩
      · refine StronglyMeasurable.indicator ?_ (hA N)
        refine Finset.stronglyMeasurable_fun_sum _ fun j hj => ?_
        have hjN : j < N := Finset.mem_range.1 hj
        exact ((hg (j + 1)).sub (hg j)).indicator (naturalSigma_mono (hr hjN.le) _ (hA j))
      · have hall : ∀ᵐ ω ∂P, ∀ j, I (min (r j) (r N)) ω = g j ω := ae_all_iff.2 hge
        filter_upwards [hall] with ω hω
        by_cases hωN : ω ∈ A N
        · simp only [indicator_of_mem hωN]
          refine Finset.sum_congr rfl fun j hj => ?_
          have hjN : j < N := Finset.mem_range.1 hj
          have h1 := hω (j + 1)
          have h0 := hω j
          rw [min_eq_left (hr (Nat.succ_le_of_lt hjN)), Nat.succ_eq_add_one] at h1
          rw [min_eq_left (hr hjN.le)] at h0
          by_cases hj' : ω ∈ A j
          · simp only [hX, indicator_of_mem hj', h1, h0]
          · simp only [hX, indicator_of_notMem hj']
        · simp [indicator_of_notMem hωN]
    have horth : ∫ ω, (∑ j ∈ Finset.range N, X j ω) * X N ω ∂P = 0 := by
      have := integral_mul_sub_eq_zero x (hr0.trans (hr (Nat.zero_le N))) (hr (Nat.le_succ N)) hN
        (hI _ (hrI N hN')) (hI _ (hrI _ hN)) (hS.indicator (hAm N).nullMeasurableSet) hZm
      refine (integral_congr_ae (Eventually.of_forall fun ω => ?_)).trans this
      by_cases hωN : ω ∈ A N <;> simp [hX, indicator_of_mem, indicator_of_notMem, hωN]
    rw [lintegral_sq_add_of_orth hS (hXmem N hN) horth, ih hN']
    congr 1
    rw [← lintegral_indicator_sub_sq x (hr0.trans (hr (Nat.zero_le N))) (hr (Nat.le_succ N)) hN
      (hA N) (hI _ (hrI N hN')) (hI _ (hrI _ hN))]
    refine lintegral_congr fun ω => ?_
    by_cases hωN : ω ∈ A N <;> simp [hX, indicator_of_mem, indicator_of_notMem, hωN]

end itoIncrement

end WeakPathwiseIto
