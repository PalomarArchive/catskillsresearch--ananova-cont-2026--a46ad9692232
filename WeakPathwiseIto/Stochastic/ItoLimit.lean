/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache-2.0 license as described in file LICENSE.
-/
module

public import Mathlib
public import WeakPathwiseIto.Stochastic.ItoMaximal

/-! # Limits of `L²` Itô integrals

Let `J_m = ∫ θ_m dB` be continuous `L²` Itô integrals whose terminal values are Cauchy in
`L¹(P)`, and suppose `θ_m → θ` for `ds ⊗ dP`-a.e. `(s, ω)`. Then
`∫_0^T |θ_m - θ_k|² → 0` in probability (`energy_cauchy_in_prob`: Doob's weak `L¹` inequality and the
discrete-stopping energy bound), hence by Fatou `∫_0^T |θ - θ_m|² → 0` in probability and
`∫_0^T |θ|² < ∞` a.s. (`energy_sub_tendsto_in_prob`, `ae_energy_lt_top`). No martingale
representation theorem is used. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Set ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace

namespace WeakPathwiseIto

namespace itoLimit

open itoL2 itoIncrement itoMaximal generalLocalIto

variable {d : ℕ} {T : ℝ}

/-- **Subgoal** (Itô infrastructure for Prop. 5.4, limits of L² Itô integrals): Time sections of a progressive process are a.e. measurable on `(0, T]`. -/
theorem aemeasurable_section {θ : ℝ → CanonicalWienerSpace d T → Rd d} (hθ : IsProgressive θ)
    (hT : 0 ≤ T) (ω : CanonicalWienerSpace d T) :
    AEMeasurable (fun u => θ u ω) (volume.restrict (Ioc 0 T)) := by
  let _ : MeasurableSpace (CanonicalWienerSpace d T) := IsItoIntegral.naturalSigma d T T
  have h1 : Measurable fun u : ℝ => ((projIcc 0 T hT u : Icc (0 : ℝ) T), ω) :=
    continuous_projIcc.measurable.prodMk measurable_const
  have h2 : Measurable fun u : ℝ => θ (projIcc 0 T hT u : ℝ) ω := (hθ T hT).comp h1
  refine h2.aemeasurable.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
  rw [projIcc_of_mem hT ⟨hu.1.le, hu.2⟩]

/-- **Subgoal** (Itô infrastructure for Prop. 5.4, limits of L² Itô integrals): `sup_{t ≤ T} |X(t)|` is a.e. measurable for a.e. continuous `X`. -/
theorem aemeasurable_iSup_Icc_enorm {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : ℝ → Ω → ℝ} (hX : ∀ t ∈ Icc 0 T, AEMeasurable (X t) μ)
    (hc : ∀ᵐ ω ∂μ, ContinuousOn (fun t => X t ω) (Icc 0 T)) :
    AEMeasurable (fun ω => ⨆ t ∈ Icc 0 T, ‖X t ω‖ₑ) μ := by
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense (Icc (0 : ℝ) T)
  have hm : AEMeasurable (fun ω => ⨆ t ∈ D, ‖X t ω‖ₑ) μ :=
    AEMeasurable.biSup D hDc fun t _ => (hX t t.2).enorm
  refine hm.congr ?_
  filter_upwards [hc] with ω hω
  have hcont : Continuous fun t : Icc (0 : ℝ) T => ‖X t ω‖ₑ :=
    (continuousOn_iff_continuous_domRestrict.1 hω).enorm
  apply le_antisymm
  · exact iSup₂_le fun t _ => le_iSup₂ (f := fun t (_ : t ∈ Icc (0:ℝ) T) => ‖X t ω‖ₑ) t t.2
  · refine iSup₂_le fun t ht => ?_
    set c := ⨆ t ∈ D, ‖X t ω‖ₑ
    have hclosed : IsClosed {s : Icc (0 : ℝ) T | ‖X s ω‖ₑ ≤ c} :=
      isClosed_le hcont continuous_const
    have hsub : D ⊆ {s : Icc (0 : ℝ) T | ‖X s ω‖ₑ ≤ c} := fun s hs =>
      le_iSup₂ (f := fun s (_ : s ∈ D) => ‖X s ω‖ₑ) s hs
    exact hclosed.closure_subset_iff.2 hsub
      (hDd.closure_eq.symm ▸ mem_univ (⟨t, ht⟩ : Icc (0:ℝ) T))

/-- **Subgoal** (Itô infrastructure for Prop. 5.4, limits of L² Itô integrals): If `P(s_k) ≤ δ` for all `k ≥ M`, then `P(eventually s_k) ≤ δ`. -/
theorem measure_eventually_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {s : ℕ → Set Ω} {M : ℕ} {δ : ℝ≥0∞} (h : ∀ k ≥ M, μ (s k) ≤ δ) :
    μ {ω | ∀ᶠ k in atTop, ω ∈ s k} ≤ δ := by
  have he : {ω | ∀ᶠ k in atTop, ω ∈ s k} = ⋃ n, ⋂ k ≥ n, s k := by
    ext ω; simp [eventually_atTop]
  have hmono : Monotone fun n => ⋂ k ≥ n, s k := fun a b hab ω hω =>
    mem_iInter₂.2 fun k hk => mem_iInter₂.1 hω k (hab.trans hk)
  rw [he, hmono.measure_iUnion]
  exact iSup_le fun n => (measure_mono (iInter₂_subset (max n M) (le_max_left _ _))).trans
    (h _ (le_max_right _ _))

/-- **Subgoal** (Itô infrastructure for Prop. 5.4, limits of L² Itô integrals): **Energy of differences is Cauchy in probability** when the terminal values are Cauchy in
`L¹`. -/
theorem energy_cauchy_in_prob (x : Rd d) {θs : ℕ → ℝ → CanonicalWienerSpace d T → Rd d}
    {Js : ℕ → ℝ → CanonicalWienerSpace d T → ℝ}
    (hJ : ∀ m, ∀ t ∈ Icc 0 T, IsL2ItoIntegral x (θs m) t (Js m t))
    (hJc : ∀ m, ∀ᵐ ω ∂CanonicalWienerSpace.P (T := T) x,
      ContinuousOn (fun t => Js m t ω) (Icc 0 T))
    (hcau : ∀ δ : ℝ≥0∞, 0 < δ → ∃ M, ∀ m ≥ M, ∀ k ≥ M,
      ∫⁻ ω, ‖Js m T ω - Js k T ω‖ₑ ∂CanonicalWienerSpace.P (T := T) x ≤ δ)
    {η : ℝ≥0∞} (hη : 0 < η) {δ : ℝ≥0∞} (hδ : 0 < δ) :
    ∃ M, ∀ m ≥ M, ∀ k ≥ M, CanonicalWienerSpace.P (T := T) x
      {ω | η < energy (fun u ω => θs m u ω - θs k u ω) T ω} ≤ δ := by
  have _inst := CanonicalWienerSpace.isProbabilityMeasure_P (T := T) x
  set P := CanonicalWienerSpace.P (T := T) x
  rcases lt_or_ge T 0 with hT | hT
  · refine ⟨0, fun m _ k _ => ?_⟩
    have : {ω | η < energy (fun u ω => θs m u ω - θs k u ω) T ω} = ∅ := by
      ext ω; simp [energy, Ioc_eq_empty (not_lt.2 hT.le)]
    rw [this, measure_empty]; exact bot_le
  rcases eq_top_or_lt_top η with rfl | hηt
  · refine ⟨0, fun m _ k _ => ?_⟩
    have : {ω | (⊤ : ℝ≥0∞) < energy (fun u ω => θs m u ω - θs k u ω) T ω} = ∅ := by
      ext ω; simp
    rw [this, measure_empty]; exact bot_le
  set δ' := min δ 1 with hδ'
  have hδ'0 : 0 < δ' := lt_min hδ one_pos
  have hδ't : δ' ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)
  have hpos : 0 < η * (δ' / 2) := ENNReal.mul_pos hη.ne' (ENNReal.div_pos hδ'0.ne' ENNReal.ofNat_ne_top).ne'
  obtain ⟨r, hr0, hr⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hpos
  set ε : ℝ≥0 := min r 1 with hεdef
  have hε0 : (0 : ℝ≥0∞) < ε := by
    simp only [hεdef, ENNReal.coe_min, ENNReal.coe_one]; exact lt_min hr0 one_pos
  have hεle : (ε : ℝ≥0∞) ^ 2 ≤ η * (δ' / 2) := by
    have h1 : (ε : ℝ≥0∞) ≤ 1 := by simp [hεdef]
    have h2 : (ε : ℝ≥0∞) ≤ r := by simp [hεdef]
    calc (ε : ℝ≥0∞) ^ 2 = ε * ε := sq _
      _ ≤ r * 1 := mul_le_mul' h2 h1
      _ ≤ η * (δ' / 2) := by rw [mul_one]; exact hr.le
  obtain ⟨M, hM⟩ := hcau (ε * (δ' / 2))
    (ENNReal.mul_pos hε0.ne' (ENNReal.div_pos hδ'0.ne' ENNReal.ofNat_ne_top).ne')
  refine ⟨M, fun m hm k hk => ?_⟩
  set I : ℝ → CanonicalWienerSpace d T → ℝ := fun t => Js m t - Js k t with hIdef
  have hI : ∀ t ∈ Icc 0 T, IsL2ItoIntegral x (fun u ω => θs m u ω - θs k u ω) t (I t) :=
    fun t ht => isL2ItoIntegral_sub x (hJ m t ht) (hJ k t ht)
  have hIc : ∀ᵐ ω ∂P, ContinuousOn (fun t => I t ω) (Icc 0 T) := by
    filter_upwards [hJc m, hJc k] with ω h1 h2
    exact h1.sub h2
  have hprog : IsProgressive (fun u ω => θs m u ω - θs k u ω) := (hI T ⟨hT, le_rfl⟩).1
  set E := {ω | ∀ t ∈ Icc 0 T, ‖I t ω‖ₑ ≤ ε} with hEdef
  have hEeq : E = {ω | (⨆ t ∈ Icc 0 T, ‖I t ω‖ₑ) ≤ ε} := by
    ext ω; simp only [hEdef, mem_ofPred_eq, iSup₂_le_iff]
  have hS : AEMeasurable (fun ω => ⨆ t ∈ Icc 0 T, ‖I t ω‖ₑ) P :=
    aemeasurable_iSup_Icc_enorm (fun t ht => (hI t ht).2.1.aestronglyMeasurable.aemeasurable) hIc
  have hEm : NullMeasurableSet E P := by
    rw [hEeq]; exact nullMeasurableSet_le hS aemeasurable_const
  have hDm : Measurable (energy (fun u ω => θs m u ω - θs k u ω) T) :=
    (measurable_energy hprog hT).mono (naturalSigma_le _) le_rfl
  -- the complement of `E`
  have hEc : P Eᶜ ≤ δ' / 2 := by
    have hsub : Eᶜ ⊆ {ω | (ε : ℝ≥0∞) ^ 2 < ⨆ t ∈ Icc 0 T, ‖I t ω‖ₑ ^ 2} := by
      intro ω hω
      simp only [hEdef, mem_compl_iff, mem_ofPred_eq, not_forall, not_le] at hω
      obtain ⟨t, ht, hlt⟩ := hω
      exact lt_of_lt_of_le (WithTop.pow_lt_pow_left hlt two_ne_zero)
        (le_iSup₂ (f := fun t (_ : t ∈ Icc 0 T) => ‖I t ω‖ₑ ^ 2) t ht)
    have hw := meas_sup_gt_le x hI hIc ε
    have hw' : (ε : ℝ≥0∞) * P Eᶜ ≤ ε * (δ' / 2) :=
      (mul_le_mul_of_nonneg_left (measure_mono hsub) bot_le).trans (hw.trans (hM m hm k hk))
    exact (ENNReal.mul_le_mul_iff_right hε0.ne' ENNReal.coe_ne_top).1 hw'
  -- Markov on `E`
  have hEi : P {ω | η ≤ E.indicator (energy (fun u ω => θs m u ω - θs k u ω) T) ω} ≤ δ' / 2 := by
    refine (meas_ge_le_lintegral_div (hDm.aemeasurable.indicator₀ hEm) hη.ne' hηt.ne).trans ?_
    refine ENNReal.div_le_of_le_mul ?_
    refine (lintegral_indicator_energy_le x hprog hI hIc ε).trans ?_
    rw [mul_comm]; exact hεle
  calc P {ω | η < energy (fun u ω => θs m u ω - θs k u ω) T ω}
      ≤ P (Eᶜ ∪ {ω | η ≤ E.indicator (energy (fun u ω => θs m u ω - θs k u ω) T) ω}) := by
        refine measure_mono fun ω hω => ?_
        by_cases hωE : ω ∈ E
        · exact Or.inr (by simp only [mem_ofPred_eq, Set.indicator_of_mem hωE]; exact hω.le)
        · exact Or.inl hωE
    _ ≤ P Eᶜ + P {ω | η ≤ E.indicator (energy (fun u ω => θs m u ω - θs k u ω) T) ω} :=
        measure_union_le _ _
    _ ≤ δ' / 2 + δ' / 2 := add_le_add hEc hEi
    _ = δ' := ENNReal.add_halves _
    _ ≤ δ := min_le_left _ _


/-- **Subgoal** (Itô infrastructure for Prop. 5.4, limits of L² Itô integrals): **Fatou in probability**: if moreover `θ_m → θ` for `ds ⊗ dP`-a.e. `(s, ω)`, then
`∫_0^T |θ - θ_m|² → 0` in probability. -/
theorem energy_sub_tendsto_in_prob (x : Rd d) (hT : 0 ≤ T)
    {θs : ℕ → ℝ → CanonicalWienerSpace d T → Rd d}
    {Js : ℕ → ℝ → CanonicalWienerSpace d T → ℝ} {θ : ℝ → CanonicalWienerSpace d T → Rd d}
    (hJ : ∀ m, ∀ t ∈ Icc 0 T, IsL2ItoIntegral x (θs m) t (Js m t))
    (hJc : ∀ m, ∀ᵐ ω ∂CanonicalWienerSpace.P (T := T) x,
      ContinuousOn (fun t => Js m t ω) (Icc 0 T))
    (hcau : ∀ δ : ℝ≥0∞, 0 < δ → ∃ M, ∀ m ≥ M, ∀ k ≥ M,
      ∫⁻ ω, ‖Js m T ω - Js k T ω‖ₑ ∂CanonicalWienerSpace.P (T := T) x ≤ δ)
    (hconv : ∀ᵐ ω ∂CanonicalWienerSpace.P (T := T) x, ∀ᵐ u ∂(volume.restrict (Ioc 0 T)),
      Tendsto (fun m => θs m u ω) atTop (𝓝 (θ u ω)))
    {η : ℝ≥0∞} (hη : 0 < η) {δ : ℝ≥0∞} (hδ : 0 < δ) :
    ∃ M, ∀ m ≥ M, CanonicalWienerSpace.P (T := T) x
      {ω | η < energy (fun u ω => θ u ω - θs m u ω) T ω} ≤ δ := by
  obtain ⟨M, hM⟩ := energy_cauchy_in_prob x hJ hJc hcau hη hδ
  have hprog : ∀ k, IsProgressive (θs k) := fun k => (hJ k T ⟨hT, le_rfl⟩).1
  refine ⟨M, fun m hm => ?_⟩
  refine (measure_mono_ae ?_).trans (measure_eventually_le
    (s := fun k => {ω | η < energy (fun u ω => θs k u ω - θs m u ω) T ω})
    (fun k hk => hM k hk m hm))
  filter_upwards [hconv] with ω hω hlt
  have hlim : ∀ᵐ u ∂(volume.restrict (Ioc 0 T)), Tendsto
      (fun k => ‖θs k u ω - θs m u ω‖ₑ ^ 2) atTop (𝓝 (‖θ u ω - θs m u ω‖ₑ ^ 2)) :=
    hω.mono fun u hu => ((ENNReal.continuous_pow 2).tendsto _).comp
      ((continuous_enorm.tendsto _).comp (hu.sub_const _))
  have hfat : energy (fun u ω => θ u ω - θs m u ω) T ω ≤
      liminf (fun k => energy (fun u ω => θs k u ω - θs m u ω) T ω) atTop := by
    calc energy (fun u ω => θ u ω - θs m u ω) T ω
        = ∫⁻ u in Ioc 0 T, ‖θ u ω - θs m u ω‖ₑ ^ 2 := rfl
      _ = ∫⁻ u in Ioc 0 T, liminf (fun k => ‖θs k u ω - θs m u ω‖ₑ ^ 2) atTop :=
          lintegral_congr_ae (hlim.mono fun u hu => hu.liminf_eq.symm)
      _ ≤ liminf (fun k => ∫⁻ u in Ioc 0 T, ‖θs k u ω - θs m u ω‖ₑ ^ 2) atTop :=
          lintegral_liminf_le' fun k => (((aemeasurable_section (hprog k) hT ω).sub
            (aemeasurable_section (hprog m) hT ω)).enorm).pow_const 2
      _ = liminf (fun k => energy (fun u ω => θs k u ω - θs m u ω) T ω) atTop := rfl
  exact eventually_lt_of_lt_liminf (lt_of_lt_of_le hlt hfat)

/-- **Subgoal** (Itô infrastructure for Prop. 5.4, limits of L² Itô integrals): Under the same hypotheses, `∫_0^T |θ|² < ∞` almost surely. -/
theorem ae_energy_lt_top (x : Rd d) (hT : 0 ≤ T)
    {θs : ℕ → ℝ → CanonicalWienerSpace d T → Rd d}
    {Js : ℕ → ℝ → CanonicalWienerSpace d T → ℝ} {θ : ℝ → CanonicalWienerSpace d T → Rd d}
    (hθ : IsProgressive θ)
    (hJ : ∀ m, ∀ t ∈ Icc 0 T, IsL2ItoIntegral x (θs m) t (Js m t))
    (hJc : ∀ m, ∀ᵐ ω ∂CanonicalWienerSpace.P (T := T) x,
      ContinuousOn (fun t => Js m t ω) (Icc 0 T))
    (hcau : ∀ δ : ℝ≥0∞, 0 < δ → ∃ M, ∀ m ≥ M, ∀ k ≥ M,
      ∫⁻ ω, ‖Js m T ω - Js k T ω‖ₑ ∂CanonicalWienerSpace.P (T := T) x ≤ δ)
    (hconv : ∀ᵐ ω ∂CanonicalWienerSpace.P (T := T) x, ∀ᵐ u ∂(volume.restrict (Ioc 0 T)),
      Tendsto (fun m => θs m u ω) atTop (𝓝 (θ u ω))) :
    ∀ᵐ ω ∂CanonicalWienerSpace.P (T := T) x, energy θ T ω < ⊤ := by
  set P := CanonicalWienerSpace.P (T := T) x
  have hprog : ∀ k, IsProgressive (θs k) := fun k => (hJ k T ⟨hT, le_rfl⟩).1
  rw [ae_iff]
  refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun δ hδ _ => ?_) bot_le
  rw [zero_add]
  obtain ⟨M, hM⟩ := energy_sub_tendsto_in_prob x hT hJ hJc hcau hconv one_pos
    (ENNReal.coe_pos.2 hδ)
  have hfinM : ∀ᵐ ω ∂P, energy (θs M) T ω < ⊤ :=
    ae_lt_top' ((measurable_energy (hprog M) hT).mono (naturalSigma_le _) le_rfl).aemeasurable
      (hJ M T ⟨hT, le_rfl⟩).2.2.1.ne
  refine (measure_mono_ae ?_).trans (hM M le_rfl)
  filter_upwards [hfinM] with ω hω hinf
  by_contra hle
  push Not at hle
  apply hinf
  have hpt : ∀ u, ‖θ u ω‖ₑ ^ 2 ≤ 4 * (‖θ u ω - θs M u ω‖ₑ ^ 2 + ‖θs M u ω‖ₑ ^ 2) := by
    intro u
    calc ‖θ u ω‖ₑ ^ 2 = ‖(θ u ω - θs M u ω) + θs M u ω‖ₑ ^ 2 := by rw [sub_add_cancel]
      _ ≤ (‖θ u ω - θs M u ω‖ₑ + ‖θs M u ω‖ₑ) ^ 2 := ENNReal.pow_le_pow_left (enorm_add_le _ _)
      _ ≤ _ := add_sq_le_four _ _
  calc energy θ T ω = ∫⁻ u in Ioc 0 T, ‖θ u ω‖ₑ ^ 2 := rfl
    _ ≤ ∫⁻ u in Ioc 0 T, 4 * (‖θ u ω - θs M u ω‖ₑ ^ 2 + ‖θs M u ω‖ₑ ^ 2) := lintegral_mono hpt
    _ = 4 * (energy (fun u ω => θ u ω - θs M u ω) T ω + energy (θs M) T ω) := by
        have hfm : AEMeasurable (fun u => ‖θ u ω - θs M u ω‖ₑ ^ 2)
            (volume.restrict (Ioc 0 T)) := (((aemeasurable_section hθ hT ω).sub
              (aemeasurable_section (hprog M) hT ω)).enorm).pow_const 2
        rw [lintegral_const_mul' _ _ (by norm_num), lintegral_add_left' hfm]
        rfl
    _ < ⊤ := ENNReal.mul_lt_top (by norm_num)
        (ENNReal.add_lt_top.2 ⟨hle.trans_lt ENNReal.one_lt_top, hω⟩)


/-- **Subgoal** (Itô infrastructure for Prop. 5.4, limits of L² Itô integrals): helper lemma `energy_sub_comm`. -/
theorem energy_sub_comm (a b : ℝ → CanonicalWienerSpace d T → Rd d) :
    energy (fun u ω => a u ω - b u ω) = energy (fun u ω => b u ω - a u ω) := by
  funext t ω
  exact lintegral_congr fun u => by rw [enorm_sub_rev]

/-- **Subgoal** (Itô infrastructure for Prop. 5.4, limits of L² Itô integrals): Convergence in probability of nonnegative variables gives `E min(X_m, K) → 0`. -/
theorem tendsto_lintegral_min {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ≥0∞} (hX : ∀ m, Measurable (X m))
    (h : ∀ η : ℝ≥0∞, 0 < η → Tendsto (fun m => μ {ω | η < X m ω}) atTop (𝓝 0))
    {K : ℝ≥0∞} (hK : K ≠ ⊤) :
    Tendsto (fun m => ∫⁻ ω, min (X m ω) K ∂μ) atTop (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro δ hδ
  rcases eq_top_or_lt_top δ with rfl | hδt
  · exact Eventually.of_forall fun _ => le_top
  have hδ2 : 0 < δ / 2 := ENNReal.div_pos hδ.ne' ENNReal.ofNat_ne_top
  have hKP : Tendsto (fun m => K * μ {ω | δ / 2 < X m ω}) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul (h _ hδ2) (Or.inr hK)
  filter_upwards [(ENNReal.tendsto_nhds_zero.1 hKP) _ hδ2] with m hm
  calc ∫⁻ ω, min (X m ω) K ∂μ
      ≤ ∫⁻ ω, (δ / 2 + {ω | δ / 2 < X m ω}.indicator (fun _ => K) ω) ∂μ := by
        refine lintegral_mono fun ω => ?_
        by_cases hω : δ / 2 < X m ω
        · rw [Set.indicator_of_mem (show ω ∈ {ω | δ / 2 < X m ω} from hω)]
          exact (min_le_right _ _).trans le_add_self
        · rw [Set.indicator_of_notMem (show ω ∉ {ω | δ / 2 < X m ω} from hω), add_zero]
          exact (min_le_left _ _).trans (not_lt.1 hω)
    _ = δ / 2 + K * μ {ω | δ / 2 < X m ω} := by
        rw [lintegral_add_left measurable_const, lintegral_const,
          lintegral_indicator_const (measurableSet_lt measurable_const (hX m)), measure_univ,
          mul_one]
    _ ≤ δ / 2 + δ / 2 := add_le_add le_rfl hm
    _ = δ := ENNReal.add_halves δ

/-- **Subgoal** (Itô infrastructure for Prop. 5.4, limits of L² Itô integrals): **Limits of `L²` Itô integrals.** If `J_m = ∫ θ_m dB` are continuous `L²` Itô integrals with
`J_m(T)` Cauchy in `L¹(P)` and `θ_m → θ` for `ds ⊗ dP`-a.e. `(s, ω)`, with `θ` progressive,
then `θ` has a general local Itô integral `J` and `J_m → J` uniformly on `[0, T]` in
probability. -/
theorem exists_isGeneralLocalItoIntegral_limit (x : Rd d) (hT : 0 ≤ T)
    {θs : ℕ → ℝ → CanonicalWienerSpace d T → Rd d}
    {Js : ℕ → ℝ → CanonicalWienerSpace d T → ℝ} {θ : ℝ → CanonicalWienerSpace d T → Rd d}
    (hθ : IsProgressive θ)
    (hJ : ∀ m, ∀ t ∈ Icc 0 T, IsL2ItoIntegral x (θs m) t (Js m t))
    (hJc : ∀ m, ∀ᵐ ω ∂CanonicalWienerSpace.P (T := T) x,
      ContinuousOn (fun t => Js m t ω) (Icc 0 T))
    (hcau : ∀ δ : ℝ≥0∞, 0 < δ → ∃ M, ∀ m ≥ M, ∀ k ≥ M,
      ∫⁻ ω, ‖Js m T ω - Js k T ω‖ₑ ∂CanonicalWienerSpace.P (T := T) x ≤ δ)
    (hconv : ∀ᵐ ω ∂CanonicalWienerSpace.P (T := T) x, ∀ᵐ u ∂(volume.restrict (Ioc 0 T)),
      Tendsto (fun m => θs m u ω) atTop (𝓝 (θ u ω))) :
    ∃ J : ℝ → CanonicalWienerSpace d T → ℝ, IsGeneralLocalItoIntegral x θ J ∧
      ∀ ε : ℝ≥0∞, 0 < ε → Tendsto (fun m => CanonicalWienerSpace.P (T := T) x
        {ω | ε ^ 2 < ⨆ t ∈ Icc 0 T, ‖Js m t ω - J t ω‖ₑ ^ 2}) atTop (𝓝 0) := by
  have _inst := CanonicalWienerSpace.isProbabilityMeasure_P (T := T) x
  set P := CanonicalWienerSpace.P (T := T) x
  have hprog : ∀ k, IsProgressive (θs k) := fun k => (hJ k T ⟨hT, le_rfl⟩).1
  have hfin := ae_energy_lt_top x hT hθ hJ hJc hcau hconv
  obtain ⟨J, hJgen⟩ := exists_isGeneralLocalItoIntegral x hT hθ hfin
  refine ⟨J, hJgen, fun ε hε => ?_⟩
  rcases eq_top_or_lt_top ε with rfl | hεt
  · have : ∀ m, {ω | (⊤ : ℝ≥0∞) ^ 2 < ⨆ t ∈ Icc 0 T, ‖Js m t ω - J t ω‖ₑ ^ 2} = ∅ :=
      fun m => by ext ω; simp
    simp only [this, measure_empty]; exact tendsto_const_nhds
  set X : ℕ → CanonicalWienerSpace d T → ℝ≥0∞ :=
    fun m => energy (fun u ω => θs m u ω - θ u ω) T with hXdef
  have hXm : ∀ m, Measurable (X m) := fun m =>
    (measurable_energy (fun r hr => (hprog m r hr).sub (hθ r hr)) hT).mono
      (naturalSigma_le _) le_rfl
  have hXp : ∀ η : ℝ≥0∞, 0 < η → Tendsto (fun m => P {ω | η < X m ω}) atTop (𝓝 0) := by
    intro η hη
    rw [ENNReal.tendsto_nhds_zero]
    intro δ hδ
    obtain ⟨M, hM⟩ := energy_sub_tendsto_in_prob x hT hJ hJc hcau hconv hη hδ
    refine eventually_atTop.2 ⟨M, fun m hm => ?_⟩
    simp only [hXdef]; rw [energy_sub_comm]; exact hM m hm
  rw [ENNReal.tendsto_nhds_zero]
  intro δ hδ
  rcases eq_top_or_lt_top δ with rfl | hδt
  · exact Eventually.of_forall fun _ => le_top
  have hδ2 : 0 < δ / 2 := ENNReal.div_pos hδ.ne' ENNReal.ofNat_ne_top
  -- a level `c` with `P(c < 10 ∫_0^T |θ|²) ≤ δ / 2`
  set E : CanonicalWienerSpace d T → ℝ≥0∞ := energy θ T with hEdef
  have hEm : Measurable E := (measurable_energy hθ hT).mono (naturalSigma_le _) le_rfl
  obtain ⟨c, hcP⟩ : ∃ c : ℕ, P {ω | (c : ℝ≥0∞) < 10 * E ω} ≤ δ / 2 := by
    have hanti : Antitone fun n : ℕ => {ω | (n : ℝ≥0∞) < 10 * E ω} := fun a b hab ω hω =>
      show (a : ℝ≥0∞) < 10 * E ω from lt_of_le_of_lt (Nat.cast_le.2 hab) hω
    have hinter : P (⋂ n : ℕ, {ω | (n : ℝ≥0∞) < 10 * E ω}) = 0 := by
      refine measure_mono_null (fun ω hω => ?_) (ae_iff.1 hfin)
      simp only [mem_iInter, mem_ofPred_eq] at hω ⊢
      intro hlt
      obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt (ENNReal.mul_ne_top (ENNReal.ofNat_ne_top (n := 10)) hlt.ne)
      exact lt_asymm hn (hω n)
    have ht := tendsto_measure_iInter_atTop (μ := P) (fun n =>
      (measurableSet_lt measurable_const (hEm.const_mul 10)).nullMeasurableSet) hanti
      ⟨0, measure_ne_top _ _⟩
    rw [hinter] at ht
    exact ((ENNReal.tendsto_nhds_zero.1 ht) _ hδ2).exists
  set κ : ℝ≥0 := (c : ℝ≥0) + 1 with hκdef
  have hcκ : (c : ℝ≥0∞) ≤ κ := by rw [hκdef]; push_cast; exact le_self_add
  have hκ0 : (κ : ℝ≥0∞) ≠ 0 := by
    rw [hκdef]; push_cast; exact ne_of_gt (lt_of_lt_of_le one_pos le_add_self)
  have hκ8 : 0 < (κ : ℝ≥0∞) / 8 := ENNReal.div_pos hκ0 ENNReal.ofNat_ne_top
  have hb : Tendsto (fun m => 4 * (∫⁻ ω, min (X m ω) (4 * κ) ∂P) / ε ^ 2) atTop (𝓝 0) := by
    have h1 := tendsto_lintegral_min hXm hXp (K := 4 * (κ : ℝ≥0∞))
      (ENNReal.mul_ne_top ENNReal.ofNat_ne_top ENNReal.coe_ne_top)
    have h2 := ENNReal.Tendsto.const_mul h1 (Or.inr (by norm_num : (4 : ℝ≥0∞) ≠ ⊤))
    have h3 := ENNReal.Tendsto.div_const h2 (Or.inr (pow_ne_zero 2 hε.ne'))
    simpa using h3
  have hsum : Tendsto (fun m => P {ω | (κ : ℝ≥0∞) / 8 < X m ω} +
      4 * (∫⁻ ω, min (X m ω) (4 * κ) ∂P) / ε ^ 2) atTop (𝓝 0) := by
    simpa using (hXp _ hκ8).add hb
  -- the clock is controlled by `5 ∫|θ|² + 4 ∫|θ_m - θ|²`
  have hclock : ∀ m ω, cumul (fun s ω => ‖θ s ω‖ₑ ^ 2 + ‖θs m s ω‖ₑ ^ 2) T ω ≤
      5 * E ω + 4 * X m ω := by
    intro m ω
    have hpt : ∀ u, ‖θ u ω‖ₑ ^ 2 + ‖θs m u ω‖ₑ ^ 2 ≤
        5 * ‖θ u ω‖ₑ ^ 2 + 4 * ‖θs m u ω - θ u ω‖ₑ ^ 2 := by
      intro u
      have h1 : ‖θs m u ω‖ₑ ^ 2 ≤ 4 * (‖θs m u ω - θ u ω‖ₑ ^ 2 + ‖θ u ω‖ₑ ^ 2) := by
        calc ‖θs m u ω‖ₑ ^ 2 = ‖(θs m u ω - θ u ω) + θ u ω‖ₑ ^ 2 := by rw [sub_add_cancel]
          _ ≤ (‖θs m u ω - θ u ω‖ₑ + ‖θ u ω‖ₑ) ^ 2 :=
              ENNReal.pow_le_pow_left (enorm_add_le _ _)
          _ ≤ _ := add_sq_le_four _ _
      calc ‖θ u ω‖ₑ ^ 2 + ‖θs m u ω‖ₑ ^ 2
          ≤ ‖θ u ω‖ₑ ^ 2 + 4 * (‖θs m u ω - θ u ω‖ₑ ^ 2 + ‖θ u ω‖ₑ ^ 2) := add_le_add le_rfl h1
        _ = 5 * ‖θ u ω‖ₑ ^ 2 + 4 * ‖θs m u ω - θ u ω‖ₑ ^ 2 := by ring
    have hfm : AEMeasurable (fun u => 5 * ‖θ u ω‖ₑ ^ 2) (volume.restrict (Ioc 0 T)) :=
      ((aemeasurable_section hθ hT ω).enorm.pow_const 2).const_mul 5
    calc cumul (fun s ω => ‖θ s ω‖ₑ ^ 2 + ‖θs m s ω‖ₑ ^ 2) T ω
        = ∫⁻ u in Ioc 0 T, (‖θ u ω‖ₑ ^ 2 + ‖θs m u ω‖ₑ ^ 2) := rfl
      _ ≤ ∫⁻ u in Ioc 0 T, (5 * ‖θ u ω‖ₑ ^ 2 + 4 * ‖θs m u ω - θ u ω‖ₑ ^ 2) := lintegral_mono hpt
      _ = 5 * E ω + 4 * X m ω := by
          rw [lintegral_add_left' hfm, lintegral_const_mul' _ _ (by norm_num),
            lintegral_const_mul' _ _ (by norm_num)]
          rfl
  have hsplit : ∀ m, P {ω | (κ : ℝ≥0∞) < cumul (fun s ω => ‖θ s ω‖ₑ ^ 2 + ‖θs m s ω‖ₑ ^ 2) T ω}
      ≤ P {ω | (c : ℝ≥0∞) < 10 * E ω} + P {ω | (κ : ℝ≥0∞) / 8 < X m ω} := by
    intro m
    refine (measure_mono fun ω hω => ?_).trans (measure_union_le _ _)
    by_contra hno
    simp only [mem_union, mem_ofPred_eq, not_or, not_lt] at hno hω
    obtain ⟨h1, h2⟩ := hno
    have h2' : 8 * X m ω ≤ κ := by
      have := (ENNReal.le_div_iff_mul_le (Or.inl (by norm_num)) (Or.inl (by norm_num))).1 h2
      rwa [mul_comm] at this
    have h3 : 2 * cumul (fun s ω => ‖θ s ω‖ₑ ^ 2 + ‖θs m s ω‖ₑ ^ 2) T ω ≤ 2 * κ := by
      calc 2 * cumul (fun s ω => ‖θ s ω‖ₑ ^ 2 + ‖θs m s ω‖ₑ ^ 2) T ω
          ≤ 2 * (5 * E ω + 4 * X m ω) := mul_le_mul_of_nonneg_left (hclock m ω) bot_le
        _ = 10 * E ω + 8 * X m ω := by ring
        _ ≤ κ + κ := add_le_add (h1.trans hcκ) h2'
        _ = 2 * κ := (two_mul _).symm
    exact absurd ((ENNReal.mul_le_mul_iff_right two_ne_zero ENNReal.ofNat_ne_top).1 h3)
      (not_le.2 hω)
  filter_upwards [(ENNReal.tendsto_nhds_zero.1 hsum) _ hδ2] with m hm
  have hmain := meas_sup_sub_gt_le x hT hJgen
    (isGeneralLocalItoIntegral_of_isL2 x hT (hJ m) (hJc m)) κ hε.ne' hεt.ne
  calc P {ω | ε ^ 2 < ⨆ t ∈ Icc 0 T, ‖Js m t ω - J t ω‖ₑ ^ 2}
      ≤ P {ω | (κ : ℝ≥0∞) < cumul (fun s ω => ‖θ s ω‖ₑ ^ 2 + ‖θs m s ω‖ₑ ^ 2) T ω} +
        4 * (∫⁻ ω, min (X m ω) (4 * κ) ∂P) / ε ^ 2 := hmain
    _ ≤ (P {ω | (c : ℝ≥0∞) < 10 * E ω} + P {ω | (κ : ℝ≥0∞) / 8 < X m ω}) +
        4 * (∫⁻ ω, min (X m ω) (4 * κ) ∂P) / ε ^ 2 := add_le_add (hsplit m) le_rfl
    _ ≤ δ / 2 + δ / 2 := by rw [add_assoc]; exact add_le_add hcP hm
    _ = δ := ENNReal.add_halves δ

end itoLimit

end WeakPathwiseIto
