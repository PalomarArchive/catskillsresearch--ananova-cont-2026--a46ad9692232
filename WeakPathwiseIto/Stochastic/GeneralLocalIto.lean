/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache-2.0 license as described in file LICENSE.
-/
module

public import Mathlib
public import WeakPathwiseIto.Stochastic.IsGeneralLocalItoIntegral
public import WeakPathwiseIto.Stochastic.ItoLocality

/-! # The general local Itô integral (Proposition 5.4)

Proposition 5.4 of arXiv:2608.07365v3 drops the assumption `F ∈ W^{1,2}_loc` of v2, so `∇F(B)` need
not be square integrable up to the exit times of balls and the exit-time local integral
`IsLocalItoIntegral` does not apply. This file builds the standard local Itô integral of a
progressive `θ` with `∫_0^T |θ|² < ∞` a.s., localized at `σ_n = inf{t : ∫_0^t |θ|² > n}`
(`IsGeneralLocalItoIntegral`), reusing the `L²` theory of `Main/ItoL2Theory.lean`:

* the energy `A(u) = ∫_0^u |θ|²` is an adapted, nondecreasing, left-continuous clock, and
  `u ≤ σ_n ↔ A(u) ≤ n` (`le_localizingTime_iff`);
* existence (`exists_isGeneralLocalItoIntegral`): the stopped `L²` integrals are consistent by
  locality along the clock (`itoLocality.ae_forall_eq_zero_of_clock`) and glue;
* uniqueness up to indistinguishability (`ae_eq_of_isGeneralLocalItoIntegral`);
* an `L²` integral with continuous paths is the general local integral
  (`isGeneralLocalItoIntegral_of_isL2`). -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Set ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace

namespace WeakPathwiseIto

namespace generalLocalIto

open itoL2 itoIncrement itoLocality

variable {d : ℕ} {T : ℝ}

/-- **Subgoal** (Prop. 5.4 general local Itô integral): helper lemma `energy_of_nonpos`. -/
theorem energy_of_nonpos (θ : ℝ → CanonicalWienerSpace d T → Rd d) {u : ℝ} (hu : u ≤ 0)
    (ω : CanonicalWienerSpace d T) : energy θ u ω = 0 := by
  simp [energy, Ioc_eq_empty (not_lt.2 hu)]

/-- **Subgoal** (Prop. 5.4 general local Itô integral): helper lemma `energy_mono`. -/
theorem energy_mono (θ : ℝ → CanonicalWienerSpace d T → Rd d) (ω : CanonicalWienerSpace d T) :
    Monotone fun u => energy θ u ω := fun _ _ h =>
  lintegral_mono_set (Ioc_subset_Ioc_right h)

/-- The cumulative integral `∫_0^u g(s, ω) ds` of a nonnegative process. -/
def cumul (g : ℝ → CanonicalWienerSpace d T → ℝ≥0∞) (u : ℝ) (ω : CanonicalWienerSpace d T) : ℝ≥0∞ :=
  ∫⁻ s in Ioc 0 u, g s ω

/-- **Subgoal** (Prop. 5.4 general local Itô integral): helper lemma `energy_eq_cumul`. -/
theorem energy_eq_cumul (θ : ℝ → CanonicalWienerSpace d T → Rd d) :
    energy θ = cumul (fun s ω => ‖θ s ω‖ₑ ^ 2) := rfl

/-- **Subgoal** (Prop. 5.4 general local Itô integral): helper lemma `cumul_mono`. -/
theorem cumul_mono (g : ℝ → CanonicalWienerSpace d T → ℝ≥0∞) (ω : CanonicalWienerSpace d T) :
    Monotone fun u => cumul g u ω := fun _ _ h =>
  lintegral_mono_set (Ioc_subset_Ioc_right h)

/-- **Subgoal** (Prop. 5.4 general local Itô integral): Cumulative integrals are left-continuous. -/
theorem cumul_left (g : ℝ → CanonicalWienerSpace d T → ℝ≥0∞) (ω : CanonicalWienerSpace d T)
    (u : ℝ) (hu : 0 < u) (c : ℝ≥0∞) (hc : c < cumul g u ω) : ∃ v < u, c < cumul g v ω := by
  set f : ℝ → ℝ≥0∞ := fun s => g s ω
  set ν : Measure ℝ := volume.withDensity f
  have hν : ∀ v, cumul g v ω = ν (Ioc 0 v) := fun v => by
    rw [withDensity_apply _ measurableSet_Ioc]; rfl
  set v : ℕ → ℝ := fun n => u - u / ((n : ℝ) + 2)
  have hvu : ∀ n, v n < u := fun n => by
    have : 0 < u / ((n : ℝ) + 2) := by positivity
    simp only [v]; linarith
  have hmono : Monotone fun n => Ioc (0 : ℝ) (v n) := by
    intro n m hnm
    refine Ioc_subset_Ioc_right ?_
    simp only [v]
    have : u / ((m : ℝ) + 2) ≤ u / ((n : ℝ) + 2) :=
      div_le_div_of_nonneg_left hu.le (by positivity) (by exact_mod_cast (by omega : n + 2 ≤ m + 2))
    linarith
  have hU : (⋃ n, Ioc (0 : ℝ) (v n)) = Ioo 0 u := by
    ext s
    simp only [mem_iUnion, mem_Ioc, mem_Ioo]
    constructor
    · rintro ⟨n, h0, h1⟩; exact ⟨h0, h1.trans_lt (hvu n)⟩
    · rintro ⟨h0, h1⟩
      obtain ⟨n, hn⟩ := exists_nat_gt (u / (u - s))
      refine ⟨n, h0, ?_⟩
      have hus : 0 < u - s := sub_pos.2 h1
      have h2 : u / ((n : ℝ) + 2) < u - s := by
        rw [div_lt_iff₀ (by positivity)]
        rw [div_lt_iff₀ hus] at hn
        nlinarith
      simp only [v]; linarith
  have hlim := tendsto_measure_iUnion_atTop (μ := ν) hmono
  rw [hU] at hlim
  have hIoo : ν (Ioo 0 u) = cumul g u ω := by
    rw [hν]
    exact measure_congr ((withDensity_absolutelyContinuous volume f).ae_eq (Ioo_ae_eq_Ioc (μ := volume)))
  rw [hIoo] at hlim
  obtain ⟨n, hn⟩ := (hlim.eventually (lt_mem_nhds hc)).exists
  exact ⟨v n, hvu n, by rw [hν]; exact hn⟩

/-- **Subgoal** (Prop. 5.4 general local Itô integral): The energy is left-continuous. -/
theorem energy_left (θ : ℝ → CanonicalWienerSpace d T → Rd d) (ω : CanonicalWienerSpace d T)
    (u : ℝ) (hu : 0 < u) (c : ℝ≥0∞) (hc : c < energy θ u ω) : ∃ v < u, c < energy θ v ω :=
  cumul_left (fun s ω => ‖θ s ω‖ₑ ^ 2) ω u hu c hc

/-- Progressive measurability of a nonnegative process. -/
def IsProgressiveENN (g : ℝ → CanonicalWienerSpace d T → ℝ≥0∞) : Prop :=
  ∀ r : ℝ, 0 ≤ r →
    Measurable[MeasurableSpace.prod (inferInstance : MeasurableSpace (Icc (0 : ℝ) r))
      (IsItoIntegral.naturalSigma d T r)] (fun p : Icc (0 : ℝ) r × CanonicalWienerSpace d T =>
        g p.1 p.2)

/-- **Subgoal** (Prop. 5.4 general local Itô integral): helper lemma `isProgressiveENN_enorm_sq`. -/
theorem isProgressiveENN_enorm_sq {θ : ℝ → CanonicalWienerSpace d T → Rd d} (hθ : IsProgressive θ) :
    IsProgressiveENN (fun s ω => ‖θ s ω‖ₑ ^ 2) := fun r hr =>
  let _ : MeasurableSpace (CanonicalWienerSpace d T) := IsItoIntegral.naturalSigma d T r
  (hθ r hr).enorm.pow_const 2

/-- **Subgoal** (Prop. 5.4 general local Itô integral): Cumulative integrals are jointly measurable on `[0, r] × Ω` for `𝓑([0, r]) ⊗ 𝓕_r`. -/
theorem measurable_cumul_prod {g : ℝ → CanonicalWienerSpace d T → ℝ≥0∞} (hg : IsProgressiveENN g)
    {r : ℝ} (hr : 0 ≤ r) :
    Measurable[MeasurableSpace.prod inferInstance (IsItoIntegral.naturalSigma d T r)]
      (fun p : Icc (0 : ℝ) r × CanonicalWienerSpace d T => cumul g p.1 p.2) := by
  classical
  let _ : MeasurableSpace (CanonicalWienerSpace d T) := IsItoIntegral.naturalSigma d T r
  have hθr : Measurable fun p : Icc (0 : ℝ) r × CanonicalWienerSpace d T => g p.1 p.2 := hg r hr
  have hproj : Measurable fun q : ℝ × CanonicalWienerSpace d T => (projIcc 0 r hr q.1, q.2) :=
    (continuous_projIcc.measurable.comp measurable_fst).prodMk measurable_snd
  have hθ' : Measurable fun q : ℝ × CanonicalWienerSpace d T => g (projIcc 0 r hr q.1) q.2 :=
    hθr.comp hproj
  set f : ℝ × (Icc (0 : ℝ) r × CanonicalWienerSpace d T) → ℝ≥0∞ :=
    fun q => if q.1 ≤ (q.2.1 : ℝ) then g (projIcc 0 r hr q.1) q.2.2 else 0
  have hf : Measurable f := by
    refine Measurable.ite ?_ ?_ measurable_const
    · exact measurableSet_le measurable_fst (measurable_subtype_coe.comp (measurable_fst.comp measurable_snd))
    · exact hθ'.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
  have hl := hf.lintegral_prod_left' (μ := volume.restrict (Ioc (0 : ℝ) r))
  have heq : (fun y => ∫⁻ x in Ioc (0 : ℝ) r, f (x, y)) = fun p : Icc (0 : ℝ) r ×
      CanonicalWienerSpace d T => cumul g p.1 p.2 := by
    funext p
    simp only [f, cumul]
    have : ∀ s, (if s ≤ (p.1 : ℝ) then g (projIcc 0 r hr s) p.2 else 0) =
        (Iic (p.1 : ℝ)).indicator (fun s => g (projIcc 0 r hr s) p.2) s := by
      intro s; by_cases hs : s ≤ (p.1 : ℝ) <;> simp [hs]
    simp_rw [this]
    rw [lintegral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic,
      show Iic (p.1 : ℝ) ∩ Ioc 0 r = Ioc (0 : ℝ) (p.1 : ℝ) by
        ext s; simp only [mem_inter_iff, mem_Iic, mem_Ioc]
        constructor
        · rintro ⟨h1, h2, -⟩; exact ⟨h2, h1⟩
        · rintro ⟨h2, h1⟩; exact ⟨h1, h2, h1.trans p.1.2.2⟩]
    refine setLIntegral_congr_fun measurableSet_Ioc fun s hs => ?_
    have : (projIcc 0 r hr s : ℝ) = s := by
      rw [coe_projIcc, min_eq_right (hs.2.trans p.1.2.2), max_eq_right hs.1.le]
    have hs' : projIcc 0 r hr s = ⟨s, hs.1.le, hs.2.trans p.1.2.2⟩ := Subtype.ext this
    rw [hs']
  rw [← heq]; exact hl

/-- **Subgoal** (Prop. 5.4 general local Itô integral): helper lemma `measurable_energy_prod`. -/
theorem measurable_energy_prod {θ : ℝ → CanonicalWienerSpace d T → Rd d} (hθ : IsProgressive θ)
    {r : ℝ} (hr : 0 ≤ r) :
    Measurable[MeasurableSpace.prod inferInstance (IsItoIntegral.naturalSigma d T r)]
      (fun p : Icc (0 : ℝ) r × CanonicalWienerSpace d T => energy θ p.1 p.2) :=
  measurable_cumul_prod (isProgressiveENN_enorm_sq hθ) hr

/-- **Subgoal** (Prop. 5.4 general local Itô integral): The energy at time `t` is `𝓕_t`-measurable. -/
theorem measurable_energy {θ : ℝ → CanonicalWienerSpace d T → Rd d} (hθ : IsProgressive θ)
    {t : ℝ} (ht : 0 ≤ t) : Measurable[IsItoIntegral.naturalSigma d T t] (energy θ t) := by
  let _ : MeasurableSpace (CanonicalWienerSpace d T) := IsItoIntegral.naturalSigma d T t
  have h := measurable_energy_prod hθ ht
  have hm : Measurable fun ω : CanonicalWienerSpace d T =>
      ((⟨t, ht, le_rfl⟩ : Icc (0 : ℝ) t), ω) := measurable_const.prodMk measurable_id
  exact h.comp hm

/-- **Subgoal** (Prop. 5.4 general local Itô integral): `u ≤ σ_n ↔ ∫_0^u |θ|² ≤ n`. -/
theorem le_localizingTime_iff (θ : ℝ → CanonicalWienerSpace d T → Rd d) (n : ℕ) (u : ℝ)
    (ω : CanonicalWienerSpace d T) :
    ENNReal.ofReal u ≤ localizingTime θ n ω ↔ energy θ u ω ≤ n := by
  constructor
  · intro h
    by_contra hlt
    push Not at hlt
    have hu : 0 < u := by
      by_contra hu; push Not at hu
      rw [energy_of_nonpos θ hu] at hlt; exact absurd hlt (not_lt.2 zero_le)
    obtain ⟨v, hvu, hv⟩ := energy_left θ ω u hu _ hlt
    have hv0 : 0 < v := by
      by_contra hv0; push Not at hv0
      rw [energy_of_nonpos θ hv0] at hv; exact absurd hv (not_lt.2 zero_le)
    have h1 : localizingTime θ n ω ≤ ((v.toNNReal : ℝ≥0) : ℝ≥0∞) :=
      iInf₂_le (v.toNNReal) (by rwa [Real.coe_toNNReal _ hv0.le])
    have h2 := h.trans h1
    rw [ENNReal.coe_nnreal_eq, Real.coe_toNNReal _ hv0.le,
      ENNReal.ofReal_le_ofReal_iff hv0.le] at h2
    linarith
  · intro h
    refine le_iInf₂ fun t ht => ?_
    have : u ≤ t := by
      by_contra hut; push Not at hut
      exact absurd (((energy_mono θ ω hut.le).trans h).trans_lt ht) (lt_irrefl _)
    rw [ENNReal.coe_nnreal_eq]; exact ENNReal.ofReal_le_ofReal this

/-- **Subgoal** (Prop. 5.4 general local Itô integral): helper lemma `localizedIntegrand_eq`. -/
theorem localizedIntegrand_eq (θ : ℝ → CanonicalWienerSpace d T → Rd d) (n : ℕ) (u : ℝ)
    (ω : CanonicalWienerSpace d T) :
    localizedIntegrand θ n u ω = if energy θ u ω ≤ n then θ u ω else 0 := by
  simp only [localizedIntegrand, le_localizingTime_iff]

open scoped Classical in
/-- Cutting an integrand along a clock: `θ(u) 1_{C(u) ≤ c}`. -/
def clockCut (θ : ℝ → CanonicalWienerSpace d T → Rd d) (C : ℝ → CanonicalWienerSpace d T → ℝ≥0∞)
    (c : ℝ≥0∞) (u : ℝ) (ω : CanonicalWienerSpace d T) : Rd d :=
  if C u ω ≤ c then θ u ω else 0

/-- **Subgoal** (Prop. 5.4 general local Itô integral): helper lemma `isProgressive_clockCut`. -/
theorem isProgressive_clockCut {θ : ℝ → CanonicalWienerSpace d T → Rd d} (hθ : IsProgressive θ)
    {C : ℝ → CanonicalWienerSpace d T → ℝ≥0∞}
    (hC : ∀ r, 0 ≤ r → Measurable[MeasurableSpace.prod inferInstance (IsItoIntegral.naturalSigma d T r)]
      (fun p : Icc (0 : ℝ) r × CanonicalWienerSpace d T => C p.1 p.2)) (c : ℝ≥0∞) :
    IsProgressive (clockCut θ C c) := by
  classical
  intro r hr
  exact Measurable.ite (measurableSet_le (hC r hr) measurable_const) (hθ r hr) measurable_const

/-- **Subgoal** (Prop. 5.4 general local Itô integral): helper lemma `localizedIntegrand_eq_clockCut`. -/
theorem localizedIntegrand_eq_clockCut (θ : ℝ → CanonicalWienerSpace d T → Rd d) (n : ℕ) :
    localizedIntegrand θ n = clockCut θ (energy θ) n := by
  funext u ω; rw [localizedIntegrand_eq]; rfl

/-- **Subgoal** (Prop. 5.4 general local Itô integral): helper lemma `isProgressive_localizedIntegrand`. -/
theorem isProgressive_localizedIntegrand {θ : ℝ → CanonicalWienerSpace d T → Rd d}
    (hθ : IsProgressive θ) (n : ℕ) : IsProgressive (localizedIntegrand θ n) := by
  rw [localizedIntegrand_eq_clockCut]
  exact isProgressive_clockCut hθ (fun r hr => measurable_energy_prod hθ hr) _

/-- **Subgoal** (Prop. 5.4 general local Itô integral): A deterministic cut lemma: if `C` is nondecreasing and left-continuous and `∫_0^u f ≤ C(u)`,
then `∫_0^T 1_{C(u) ≤ c} f(u) du ≤ c`. -/
theorem lintegral_cut_le {C : ℝ → ℝ≥0∞} (hCmono : Monotone C)
    (hCl : ∀ u, 0 < u → ∀ c', c' < C u → ∃ v < u, c' < C v) {f : ℝ → ℝ≥0∞}
    (hf : ∀ u, ∫⁻ s in Ioc 0 u, f s ≤ C u) (c : ℝ≥0∞) :
    ∫⁻ s in Ioc 0 T, {u | C u ≤ c}.indicator f s ≤ c := by
  set S := {u | u ∈ Ioc 0 T ∧ C u ≤ c}
  rcases S.eq_empty_or_nonempty with hS | hS
  · refine le_of_eq_of_le (b := 0) ?_ zero_le
    rw [setLIntegral_congr_fun measurableSet_Ioc (g := fun _ => 0) (fun u hu => by
      have : u ∉ S := by rw [hS]; exact notMem_empty u
      exact indicator_of_notMem (fun h => this ⟨hu, h⟩) _)]
    simp
  · have hbdd : BddAbove S := ⟨T, fun u hu => hu.1.2⟩
    set l := sSup S
    have hl0 : 0 < l := by
      obtain ⟨u, hu⟩ := hS
      exact hu.1.1.trans_le (le_csSup hbdd hu)
    have hCl' : C l ≤ c := by
      by_contra h; push Not at h
      obtain ⟨v, hvl, hv⟩ := hCl l hl0 c h
      obtain ⟨s, hs, hvs⟩ := exists_lt_of_lt_csSup hS hvl
      exact absurd (hv.trans_le (hCmono hvs.le)) (not_lt.2 hs.2)
    calc ∫⁻ s in Ioc 0 T, {u | C u ≤ c}.indicator f s
        ≤ ∫⁻ s in Ioc 0 T, (Ioc 0 l).indicator f s := by
          refine setLIntegral_mono' measurableSet_Ioc fun u hu => ?_
          by_cases h : C u ≤ c
          · rw [indicator_of_mem (show u ∈ {u | C u ≤ c} from h),
              indicator_of_mem (show u ∈ Ioc 0 l from ⟨hu.1, le_csSup hbdd ⟨hu, h⟩⟩)]
          · rw [indicator_of_notMem (show u ∉ {u | C u ≤ c} from h)]; exact zero_le
      _ ≤ ∫⁻ s, (Ioc 0 l).indicator f s := setLIntegral_le_lintegral _ _
      _ = ∫⁻ s in Ioc 0 l, f s := lintegral_indicator measurableSet_Ioc _
      _ ≤ C l := hf l
      _ ≤ c := hCl'

/-- **Subgoal** (Prop. 5.4 general local Itô integral): `∫_0^T |θ 1_{u ≤ σ_n}|² ≤ n`. -/
theorem energy_localizedIntegrand_le (θ : ℝ → CanonicalWienerSpace d T → Rd d) (n : ℕ)
    (ω : CanonicalWienerSpace d T) : energy (localizedIntegrand θ n) T ω ≤ n := by
  have := lintegral_cut_le (T := T) (energy_mono θ ω) (energy_left θ ω) (f := fun s => ‖θ s ω‖ₑ ^ 2)
    (fun u => le_rfl) n
  refine le_of_eq_of_le ?_ this
  refine lintegral_congr fun s => ?_
  rw [localizedIntegrand_eq]
  by_cases h : energy θ s ω ≤ n
  · simp [h]
  · simp [h]

/-- An adapted clock: jointly measurable on \`[0, r] × Ω\` for \`𝓑([0, r]) ⊗ 𝓕_r\`, nondecreasing and
left-continuous in time. -/
structure IsClock (C : ℝ → CanonicalWienerSpace d T → ℝ≥0∞) : Prop where
  meas : IsProgressiveENN C
  mono : ∀ ω, Monotone fun u => C u ω
  left : ∀ ω u, 0 < u → ∀ c, c < C u ω → ∃ v < u, c < C v ω

/-- **Subgoal** (Prop. 5.4 general local Itô integral): helper lemma `isClock_cumul`. -/
theorem isClock_cumul {g : ℝ → CanonicalWienerSpace d T → ℝ≥0∞} (hg : IsProgressiveENN g) :
    IsClock (cumul g) :=
  ⟨fun _ hr => measurable_cumul_prod hg hr, cumul_mono g, cumul_left g⟩

/-- **Subgoal** (Prop. 5.4 general local Itô integral): helper lemma `isClock_energy`. -/
theorem isClock_energy {θ : ℝ → CanonicalWienerSpace d T → Rd d} (hθ : IsProgressive θ) :
    IsClock (energy θ) :=
  isClock_cumul (isProgressiveENN_enorm_sq hθ)

/-- **Subgoal** (Prop. 5.4 general local Itô integral): helper lemma `measurable_apply`. -/
theorem IsClock.measurable_apply {C : ℝ → CanonicalWienerSpace d T → ℝ≥0∞} (hC : IsClock C)
    {t : ℝ} (ht : 0 ≤ t) : Measurable[IsItoIntegral.naturalSigma d T t] (C t) := by
  let _ : MeasurableSpace (CanonicalWienerSpace d T) := IsItoIntegral.naturalSigma d T t
  have h := hC.meas t ht
  have hm : Measurable fun ω : CanonicalWienerSpace d T =>
      ((⟨t, ht, le_rfl⟩ : Icc (0 : ℝ) t), ω) := measurable_const.prodMk measurable_id
  exact h.comp hm

/-- **Subgoal** (Prop. 5.4 general local Itô integral): Locality along a clock (\`itoLocality.ae_forall_eq_zero_of_clock\`). -/
theorem IsClock.ae_forall_eq_zero (x : Rd d) (hT : 0 ≤ T) {C : ℝ → CanonicalWienerSpace d T → ℝ≥0∞}
    (hC : IsClock C) {H : ℝ → CanonicalWienerSpace d T → Rd d}
    {I : ℝ → CanonicalWienerSpace d T → ℝ} (hI : ∀ t ∈ Icc 0 T, IsL2ItoIntegral x H t (I t))
    (hIc : ∀ᵐ ω ∂CanonicalWienerSpace.P (T := T) x, ContinuousOn (fun t => I t ω) (Icc 0 T))
    {c : ℝ≥0∞} (hH : ∀ u ω, C u ω ≤ c → H u ω = 0) :
    ∀ᵐ ω ∂CanonicalWienerSpace.P (T := T) x, ∀ t ∈ Icc 0 T, C t ω ≤ c → I t ω = 0 :=
  ae_forall_eq_zero_of_clock x hT hI hIc (fun _ ht => hC.measurable_apply ht.1) hC.mono hC.left hH

/-- **Subgoal** (Prop. 5.4 general local Itô integral): The energy of a clock cut: if \`∫_0^u |θ|² ≤ C(u)\`, then \`∫_0^T |θ 1_{C ≤ c}|² ≤ c\`. -/
theorem energy_clockCut_le {θ : ℝ → CanonicalWienerSpace d T → Rd d}
    {C : ℝ → CanonicalWienerSpace d T → ℝ≥0∞} (hC : IsClock C)
    (hCθ : ∀ u ω, energy θ u ω ≤ C u ω) (c : ℝ≥0∞) (ω : CanonicalWienerSpace d T) :
    energy (clockCut θ C c) T ω ≤ c := by
  classical
  have := lintegral_cut_le (T := T) (hC.mono ω) (hC.left ω) (f := fun s => ‖θ s ω‖ₑ ^ 2)
    (fun u => hCθ u ω) c
  refine le_of_eq_of_le ?_ this
  refine lintegral_congr fun s => ?_
  by_cases h : C s ω ≤ c
  · simp [clockCut, h]
  · simp [clockCut, h]

/-- **Subgoal** (Prop. 5.4 general local Itô integral): helper lemma `lintegral_energy_clockCut_lt_top`. -/
theorem lintegral_energy_clockCut_lt_top (x : Rd d) {θ : ℝ → CanonicalWienerSpace d T → Rd d}
    {C : ℝ → CanonicalWienerSpace d T → ℝ≥0∞} (hC : IsClock C)
    (hCθ : ∀ u ω, energy θ u ω ≤ C u ω) {c : ℝ≥0∞} (hc : c ≠ ⊤) :
    ∫⁻ ω, energy (clockCut θ C c) T ω ∂CanonicalWienerSpace.P (T := T) x < ∞ := by
  have _inst := CanonicalWienerSpace.isProbabilityMeasure_P (T := T) x
  refine lt_of_le_of_lt (lintegral_mono fun ω => energy_clockCut_le hC hCθ c ω) ?_
  simpa using hc.lt_top

/-- **Subgoal** (Prop. 5.4 general local Itô integral): The general local integral agrees, up to the time the clock \`C ≥ ∫_0^· |θ|²\` passes \`c\`, with the
\`L²\` integral of the clock cut \`θ 1_{C ≤ c}\`. -/
theorem ae_eq_of_clock (x : Rd d) (hT : 0 ≤ T) {θ : ℝ → CanonicalWienerSpace d T → Rd d}
    {J : ℝ → CanonicalWienerSpace d T → ℝ} (hJ : IsGeneralLocalItoIntegral x θ J)
    {C : ℝ → CanonicalWienerSpace d T → ℝ≥0∞} (hC : IsClock C)
    (hCθ : ∀ u ω, energy θ u ω ≤ C u ω) {c : ℝ≥0∞} (hc : c ≠ ⊤)
    {I : ℝ → CanonicalWienerSpace d T → ℝ}
    (hI : ∀ t ∈ Icc 0 T, IsL2ItoIntegral x (clockCut θ C c) t (I t))
    (hIc : ∀ᵐ ω ∂CanonicalWienerSpace.P (T := T) x, ContinuousOn (fun t => I t ω) (Icc 0 T)) :
    ∀ᵐ ω ∂CanonicalWienerSpace.P (T := T) x, ∀ t ∈ Icc 0 T, C t ω ≤ c → J t ω = I t ω := by
  classical
  obtain ⟨-, -, Jn, hJn, hJnc, -, hJJ⟩ := hJ
  obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt hc
  have hloc := hC.ae_forall_eq_zero x hT (I := fun t => Jn n t - I t)
    (fun t ht => isL2ItoIntegral_sub x (hJn n t ht) (hI t ht))
    (by filter_upwards [hJnc n, hIc] with ω h1 h2 using h1.sub h2) (c := c) (by
      intro u ω hu
      rw [localizedIntegrand_eq, ite_eq_left ((hCθ u ω).trans (hu.trans hn.le))]
      simp [clockCut, hu])
  filter_upwards [hloc, hJJ n] with ω h1 h2 t ht hct
  rw [h2 t ht ((le_localizingTime_iff θ n t ω).2 ((hCθ t ω).trans (hct.trans hn.le)))]
  exact sub_eq_zero.1 (h1 t ht hct)

/-- **Subgoal** (Prop. 5.4 general local Itô integral): helper lemma `lintegral_energy_localizedIntegrand_lt_top`. -/
theorem lintegral_energy_localizedIntegrand_lt_top (x : Rd d)
    (θ : ℝ → CanonicalWienerSpace d T → Rd d) (n : ℕ) :
    ∫⁻ ω, (∫⁻ u in Ioc 0 T, ‖localizedIntegrand θ n u ω‖ₑ ^ 2)
      ∂CanonicalWienerSpace.P (T := T) x < ∞ := by
  have _inst := CanonicalWienerSpace.isProbabilityMeasure_P (T := T) x
  refine lt_of_le_of_lt (lintegral_mono fun ω => energy_localizedIntegrand_le θ n ω) ?_
  simp

/-- **Subgoal** (Prop. 5.4 general local Itô integral): **Existence** of the general local Itô integral. -/
theorem exists_isGeneralLocalItoIntegral (x : Rd d) (hT : 0 ≤ T)
    {θ : ℝ → CanonicalWienerSpace d T → Rd d} (hθ : IsProgressive θ)
    (hfin : ∀ᵐ ω ∂CanonicalWienerSpace.P (T := T) x, energy θ T ω < ∞) :
    ∃ J : ℝ → CanonicalWienerSpace d T → ℝ, IsGeneralLocalItoIntegral x θ J := by
  classical
  choose Jn hJn hJnc using fun n : ℕ => exists_continuous_isL2ItoIntegral x
    (isProgressive_localizedIntegrand hθ n) (lintegral_energy_localizedIntegrand_lt_top x θ n)
  have hcons : ∀ n m : ℕ, ∀ᵐ ω ∂CanonicalWienerSpace.P (T := T) x, n ≤ m →
      ∀ t ∈ Icc 0 T, energy θ t ω ≤ n → Jn n t ω = Jn m t ω := by
    intro n m
    by_cases hnm : n ≤ m
    · have hloc := (isClock_energy hθ).ae_forall_eq_zero x hT (I := fun t => Jn m t - Jn n t)
        (fun t ht => isL2ItoIntegral_sub x (hJn m t ht) (hJn n t ht))
        (by filter_upwards [hJnc m, hJnc n] with ω h1 h2 using h1.sub h2) (c := n) (by
          intro u ω hu
          rw [localizedIntegrand_eq, localizedIntegrand_eq, ite_eq_left hu,
            ite_eq_left (hu.trans (by exact_mod_cast hnm)), sub_self])
      filter_upwards [hloc] with ω h _ t ht hct
      exact (sub_eq_zero.1 (h t ht hct)).symm
    · exact Eventually.of_forall fun ω h => absurd h hnm
  have hcons' : ∀ᵐ ω ∂CanonicalWienerSpace.P (T := T) x, ∀ n m : ℕ, n ≤ m →
      ∀ t ∈ Icc 0 T, energy θ t ω ≤ n → Jn n t ω = Jn m t ω :=
    ae_all_iff.2 fun n => ae_all_iff.2 fun m => hcons n m
  set J : ℝ → CanonicalWienerSpace d T → ℝ := fun t ω =>
    if h : ∃ n : ℕ, energy θ T ω ≤ n then Jn (Nat.find h) t ω else 0
  have hex : ∀ ω, energy θ T ω < ∞ → ∃ n : ℕ, energy θ T ω ≤ n := fun ω hω =>
    (ENNReal.exists_nat_gt hω.ne).imp fun _ hn => hn.le
  refine ⟨J, hθ, hfin, Jn, hJn, hJnc, ?_, fun n => ?_⟩
  · filter_upwards [hfin, ae_all_iff.2 hJnc] with ω hω hc
    have h := hex ω hω
    have : (fun t => J t ω) = fun t => Jn (Nat.find h) t ω := by
      funext t; simp only [J, dite_eq_left h]
    rw [this]; exact hc _
  · filter_upwards [hfin, hcons'] with ω hω hc t ht hσ
    rw [le_localizingTime_iff] at hσ
    have h := hex ω hω
    have hN := Nat.find_spec h
    simp only [J, dite_eq_left h]
    rcases le_total (Nat.find h) n with hle | hle
    · exact hc _ _ hle t ht ((energy_mono θ ω ht.2).trans hN)
    · exact (hc _ _ hle t ht hσ).symm

/-- **Subgoal** (Prop. 5.4 general local Itô integral): **Uniqueness** of the general local Itô integral up to indistinguishability. -/
theorem ae_eq_of_isGeneralLocalItoIntegral (x : Rd d) (hT : 0 ≤ T)
    {θ : ℝ → CanonicalWienerSpace d T → Rd d} {J J' : ℝ → CanonicalWienerSpace d T → ℝ}
    (hJ : IsGeneralLocalItoIntegral x θ J) (hJ' : IsGeneralLocalItoIntegral x θ J') :
    ∀ᵐ ω ∂CanonicalWienerSpace.P (T := T) x, ∀ t ∈ Icc 0 T, J t ω = J' t ω := by
  have hθ := hJ.1
  choose In hIn hInc using fun n : ℕ => exists_continuous_isL2ItoIntegral x
    (isProgressive_localizedIntegrand hθ n) (lintegral_energy_localizedIntegrand_lt_top x θ n)
  have hIn' : ∀ (n : ℕ), ∀ t ∈ Icc 0 T, IsL2ItoIntegral x (clockCut θ (energy θ) n) t (In n t) := by
    intro n t ht; rw [← localizedIntegrand_eq_clockCut]; exact hIn n t ht
  have h1 := fun n : ℕ => ae_eq_of_clock x hT hJ (isClock_energy hθ) (fun _ _ => le_rfl)
    (ENNReal.natCast_ne_top n) (hIn' n) (hInc n)
  have h2 := fun n : ℕ => ae_eq_of_clock x hT hJ' (isClock_energy hθ) (fun _ _ => le_rfl)
    (ENNReal.natCast_ne_top n) (hIn' n) (hInc n)
  filter_upwards [hJ.2.1, ae_all_iff.2 h1, ae_all_iff.2 h2] with ω hω h1 h2 t ht
  obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt hω.ne
  have hle : energy θ t ω ≤ n := (energy_mono θ ω ht.2).trans hn.le
  rw [h1 n t ht hle, h2 n t ht hle]

/-- **Subgoal** (Prop. 5.4 general local Itô integral): An \`L²\` Itô integral with continuous paths is the general local Itô integral. -/
theorem isGeneralLocalItoIntegral_of_isL2 (x : Rd d) (hT : 0 ≤ T)
    {θ : ℝ → CanonicalWienerSpace d T → Rd d} {I : ℝ → CanonicalWienerSpace d T → ℝ}
    (hI : ∀ t ∈ Icc 0 T, IsL2ItoIntegral x θ t (I t))
    (hIc : ∀ᵐ ω ∂CanonicalWienerSpace.P (T := T) x, ContinuousOn (fun t => I t ω) (Icc 0 T)) :
    IsGeneralLocalItoIntegral x θ I := by
  have hθ : IsProgressive θ := (hI 0 ⟨le_rfl, hT⟩).1
  have hE := (hI T ⟨hT, le_rfl⟩).2.2.1
  have hfin : ∀ᵐ ω ∂CanonicalWienerSpace.P (T := T) x, energy θ T ω < ∞ :=
    ae_lt_top' (aemeasurable_lintegral_Ioc x hθ le_rfl T) hE.ne
  choose Jn hJn hJnc using fun n : ℕ => exists_continuous_isL2ItoIntegral x
    (isProgressive_localizedIntegrand hθ n) (lintegral_energy_localizedIntegrand_lt_top x θ n)
  refine ⟨hθ, hfin, Jn, hJn, hJnc, hIc, fun n => ?_⟩
  have hloc := (isClock_energy hθ).ae_forall_eq_zero x hT (I := fun t => I t - Jn n t)
    (fun t ht => isL2ItoIntegral_sub x (hI t ht) (hJn n t ht))
    (by filter_upwards [hIc, hJnc n] with ω h1 h2 using h1.sub h2) (c := n) (by
      intro u ω hu
      rw [localizedIntegrand_eq, ite_eq_left hu, sub_self])
  filter_upwards [hloc] with ω h t ht hσ
  exact sub_eq_zero.1 (h t ht ((le_localizingTime_iff θ n t ω).1 hσ))

end generalLocalIto

end WeakPathwiseIto
