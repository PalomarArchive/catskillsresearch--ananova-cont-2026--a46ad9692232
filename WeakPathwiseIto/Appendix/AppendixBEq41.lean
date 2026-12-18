/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache-2.0 license as described in file LICENSE.
-/
module

public import Mathlib
public import WeakPathwiseIto.Appendix.AppendixBTimeFluct
public import WeakPathwiseIto.Appendix.SemigroupMaximal

/-!
# Theorem 5.2 (v3), Appendix B, eq. (41) (alternative proof)

`limsup_n ∑_i Y_i(h) ≤ C ∫_0^T Mh(B(s)) ds` almost surely, for each interval reward `Y_i` of
eq. (36) whose one-step mean obeys eq. (37) with `a = 1`. The fluctuation step is the truncation
argument of `AppendixBFluctuation` (in place of eqs. (39)–(40)); the conditional means are bounded by
eq. (37) (`a = 1`), the substitution `s = 16u` and eq. (35), and then compared with the occupation
integral of `Mh` by `ae_limsup_sum_heatMean_le` (in place of the paper's martingale step for
`V_i(h)`).
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Set ProbabilityTheory
open scoped ENNReal NNReal

namespace WeakPathwiseIto

namespace appendix_B

variable {d : ℕ} {T : ℝ}

/-- **Subgoal** (Theorem 5.2, Appendix B: the substitution `s = cu`):
`∫_0^{cτ} f(s) ds = c ∫_0^τ f(cu) du` for `c > 0`. -/
theorem setLIntegral_Ioc_mul {c : ℝ} (hc : 0 < c) (τ : ℝ) (f : ℝ → ℝ≥0∞) :
    ∫⁻ s in Ioc 0 (c * τ), f s = ENNReal.ofReal c * ∫⁻ u in Ioc 0 τ, f (c * u) := by
  have hemb : MeasurableEmbedding (fun x : ℝ => c * x) :=
    (Homeomorph.mulLeft₀ c hc.ne').measurableEmbedding
  have hmp : MeasurePreserving (fun x : ℝ => c * x) (ENNReal.ofReal c • volume) volume := by
    refine ⟨hemb.measurable, ?_⟩
    rw [Measure.map_smul, Real.map_volume_mul_left hc.ne', smul_smul, abs_of_pos (inv_pos.2 hc),
      ← ENNReal.ofReal_mul hc.le, mul_inv_cancel₀ hc.ne', ENNReal.ofReal_one, one_smul]
    exact hemb.measurable.aemeasurable
  have hpre : (fun x : ℝ => c * x) ⁻¹' Ioc 0 (c * τ) = Ioc 0 τ := by
    ext u
    simp only [mem_preimage, mem_Ioc]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨by nlinarith, by nlinarith⟩
    · rintro ⟨h1, h2⟩
      exact ⟨by positivity, by nlinarith⟩
  rw [← hmp.setLIntegral_comp_preimage_emb hemb, hpre, Measure.restrict_smul,
    lintegral_smul_measure]
  rfl

/-- **Subgoal** (Theorem 5.2, Appendix B: conditional means, before eq. (41)): if the one-step
mean of `Φ` obeys eq. (37) with `a = 1` and `g = |h|`, then
`m_i ≤ 16 C C' k_i(Mh)`, with `C'` the constant of eq. (35) for `c = 16`. -/
theorem ofReal_truncMean_le (hd : 0 < d) :
    ∃ C' : ℝ≥0∞, C' ≠ ⊤ ∧ ∀ {Φ : ℝ → Rd d × Rd d → ℝ≥0∞}, (∀ τ, Measurable (Φ τ)) →
      ∀ {C : ℝ} {h : Rd d → ℝ}, Measurable h →
      (∀ τ : ℝ, 0 < τ → ∀ y : Rd d, ∫⁻ u, ENNReal.ofReal (heatKernel d τ u) * Φ τ (y, u) ≤
        ENNReal.ofReal C * ∫⁻ s in Ioc 0 (16 * τ),
          brownianHitting.heatSemigroup d s (fun z => ‖h z‖ₑ) y) →
      ∀ (π : Partition T) (i : Fin π.m) (ω : CanonicalWienerSpace d T),
        ENNReal.ofReal (truncMean Φ π i ω) ≤
          ENNReal.ofReal C * C' * heatMean (localMaximalFunction.full h) π i ω := by
  obtain ⟨C₀, hC₀, hM⟩ := semigroup_maximal (d := d) hd (c := 16) (by norm_num)
  refine ⟨16 * C₀, ENNReal.mul_ne_top (by simp) hC₀.ne, ?_⟩
  intro Φ hΦ C h hh hb π i ω
  set τ := π.right i - π.left i
  have hτ : 0 < τ := sub_pos.2 (π.left_lt_right i)
  set y := CanonicalWienerSpace.B (π.left i) ω
  have hhm : Measurable fun z => ‖h z‖ₑ := hh.enorm
  have hPm := measurable_heatSemigroup_uncurry (d := d) hhm
  calc ENNReal.ofReal (truncMean Φ π i ω)
      = ∫⁻ u, ENNReal.ofReal (truncReward Φ τ (y, u)) ∂incLaw d τ := by
        have := isProbabilityMeasure_incLaw (d := d) hτ
        refine ofReal_integral_eq_lintegral_ofReal ?_
          (Eventually.of_forall fun _ => truncReward_nonneg _ _)
        exact Integrable.of_bound ((measurable_truncReward hΦ τ).comp
          measurable_prodMk_left).aestronglyMeasurable 1 (Eventually.of_forall fun u => by
            rw [Real.norm_eq_abs, abs_of_nonneg (truncReward_nonneg _ _)]
            exact truncReward_le_one _ _)
    _ = ∫⁻ u, ENNReal.ofReal (heatKernel d τ u) * ENNReal.ofReal (truncReward Φ τ (y, u)) :=
        lintegral_withDensity_eq_lintegral_mul _ (measurable_heatKernel τ)
          ((measurable_truncReward hΦ τ).comp measurable_prodMk_left).ennreal_ofReal
    _ ≤ ∫⁻ u, ENNReal.ofReal (heatKernel d τ u) * Φ τ (y, u) := by
        refine lintegral_mono fun u => mul_le_mul' le_rfl ?_
        unfold truncReward
        rw [ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _))]
        exact min_le_left _ _
    _ ≤ ENNReal.ofReal C * ∫⁻ s in Ioc 0 (16 * τ),
          brownianHitting.heatSemigroup d s (fun z => ‖h z‖ₑ) y := hb τ hτ y
    _ = ENNReal.ofReal C * (ENNReal.ofReal 16 * ∫⁻ u in Ioc 0 τ,
          brownianHitting.heatSemigroup d (16 * u) (fun z => ‖h z‖ₑ) y) := by
        rw [setLIntegral_Ioc_mul (by norm_num : (0 : ℝ) < 16) τ]
    _ ≤ ENNReal.ofReal C * (ENNReal.ofReal 16 * ∫⁻ u in Ioc 0 τ,
          C₀ * brownianHitting.heatSemigroup d u (localMaximalFunction.full h) y) := by
        refine mul_le_mul' le_rfl (mul_le_mul' le_rfl (setLIntegral_mono' measurableSet_Ioc
          fun u hu => hM u hu.1 h hh.aestronglyMeasurable y))
    _ = ENNReal.ofReal C * (16 * C₀) * heatMean (localMaximalFunction.full h) π i ω := by
        rw [lintegral_const_mul' _ _ hC₀.ne, ENNReal.ofReal_ofNat]
        unfold heatMean
        ring

/-- **Eq. (41)** (Theorem 5.2, Appendix B, alternative proof). Let `d ≥ 1`, `1 ≤ r ≤ 2`, `h` measurable
and let `Y_i = Φ_{Δt_i}(b_i, Δ_i B)` be an interval reward whose one-step mean obeys eq. (37) with
`a = 1`, `g = |h|` and constant `C`, and whose `r`-th moments are summable,
`∑_n ∑_i E_x Y_i^r < ∞` (eq. (38) with eq. (16)). Let `K_n ∈ (0, ∞)` with `∑_n K_n^{1-r} < ∞` and
`∑_n |π_n| K_n^{2-r} < ∞` (e.g. `K_n = |π_n|^{-1}`), and suppose
`∫_0^T P_s((Mh)^r)(x) ds < ∞`. Then `P_x`-a.s.
`limsup_n ∑_i Y_i ≤ C C' ∫_0^T Mh(B(s)) ds`, where `M = M_∞` and `C'` depends only on `d`. -/
theorem eq_41 (hd : 0 < d) :
    ∃ C' : ℝ≥0∞, C' ≠ ⊤ ∧ ∀ (x : Rd d), 0 ≤ T → ∀ (π : ℕ → Partition T) {r : ℝ}, 1 ≤ r → r ≤ 2 →
      ∀ {Φ : ℝ → Rd d × Rd d → ℝ≥0∞}, (∀ τ, Measurable (Φ τ)) →
      ∀ {C : ℝ} {h : Rd d → ℝ}, Measurable h →
      (∀ τ : ℝ, 0 < τ → ∀ y : Rd d, ∫⁻ u, ENNReal.ofReal (heatKernel d τ u) * Φ τ (y, u) ≤
        ENNReal.ofReal C * ∫⁻ s in Ioc 0 (16 * τ),
          brownianHitting.heatSemigroup d s (fun z => ‖h z‖ₑ) y) →
      (∑' n, ∑ i, ∫⁻ ω, reward Φ (π n) i ω ^ r ∂CanonicalWienerSpace.P (T := T) x ≠ ∞) →
      ∀ {K : ℕ → ℝ≥0∞}, (∀ n, K n ≠ 0) → (∀ n, K n ≠ ⊤) → (∑' n, K n ^ (1 - r) ≠ ∞) →
      (∑' n, ENNReal.ofReal (π n).mesh * K n ^ (2 - r) ≠ ∞) →
      (∫⁻ s in Ioc 0 T, brownianHitting.heatSemigroup d s
        (fun z => localMaximalFunction.full h z ^ r) x ≠ ∞) →
      ∀ᵐ ω ∂CanonicalWienerSpace.P (T := T) x,
        limsup (fun n => ∑ i, reward Φ (π n) i ω) atTop ≤
          ENNReal.ofReal C * C' *
            ∫⁻ s in Ioc 0 T, localMaximalFunction.full h (CanonicalWienerSpace.B s ω) := by
  obtain ⟨C', hC', hm⟩ := ofReal_truncMean_le (T := T) hd
  refine ⟨C', hC', ?_⟩
  intro x hT π r hr1 hr2 Φ hΦ C h hh hb hsum K hK0 hKt hK1 hK2 hU
  set P := CanonicalWienerSpace.P (T := T) x
  have hfin : ∀ᵐ ω ∂P, ∀ n, ∀ i, reward Φ (π n) i ω < ∞ := by
    rw [ae_all_iff]
    intro n
    rw [ae_all_iff]
    intro i
    have hne : ∫⁻ ω, reward Φ (π n) i ω ^ r ∂P ≠ ∞ := by
      refine ne_top_of_le_ne_top hsum ?_
      calc ∫⁻ ω, reward Φ (π n) i ω ^ r ∂P ≤ ∑ i, ∫⁻ ω, reward Φ (π n) i ω ^ r ∂P :=
            Finset.single_le_sum (f := fun i => ∫⁻ ω, reward Φ (π n) i ω ^ r ∂P)
              (fun _ _ => zero_le) (Finset.mem_univ i)
        _ ≤ _ := ENNReal.le_tsum (f := fun n => ∑ i, ∫⁻ ω, reward Φ (π n) i ω ^ r ∂P) n
    filter_upwards [ae_lt_top' ((measurable_reward hΦ (π n) i).pow_const r).aemeasurable hne]
      with ω hω
    exact (ENNReal.rpow_lt_top_iff_of_pos (by linarith)).1 hω
  filter_upwards [ae_tendsto_sum_reward_sub_truncMean hΦ x π hr1 hr2 hsum (fun _ => Finset.univ),
    ae_limsup_sum_heatMean_le x hT π hr1 hr2 hK0 hKt hK1 hK2
      (localMaximalFunction.measurable_full h) hU, hfin] with ω hF hL hf
  set c := ENNReal.ofReal C * C'
  set F : ℕ → ℝ≥0∞ := fun n => ENNReal.ofReal (∑ i, (reward Φ (π n) i ω).toReal -
    ∑ i, truncMean Φ (π n) i ω)
  set S : ℕ → ℝ≥0∞ := fun n => ∑ i, heatMean (localMaximalFunction.full h) (π n) i ω
  have hbound : ∀ n, ∑ i, reward Φ (π n) i ω ≤ F n + c * S n := by
    intro n
    have e1 : ∑ i, reward Φ (π n) i ω = ENNReal.ofReal (∑ i, (reward Φ (π n) i ω).toReal) := by
      rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => ENNReal.toReal_nonneg]
      exact Finset.sum_congr rfl fun i _ => (ENNReal.ofReal_toReal (hf n i).ne).symm
    have e2 : ∑ i, (reward Φ (π n) i ω).toReal = (∑ i, (reward Φ (π n) i ω).toReal -
        ∑ i, truncMean Φ (π n) i ω) + ∑ i, truncMean Φ (π n) i ω := by ring
    rw [e1, e2]
    refine ENNReal.ofReal_add_le.trans (add_le_add le_rfl ?_)
    rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => truncMean_nonneg _ _ _, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => hm hΦ hh hb (π n) i ω
  have hF0 : Tendsto F atTop (𝓝 0) := by
    have := ENNReal.tendsto_ofReal hF
    rwa [ENNReal.ofReal_zero] at this
  have hc : c ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hC'
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  have hev : ∀ᶠ n in atTop, ∑ i, reward Φ (π n) i ω ≤ (fun y => y + (ε : ℝ≥0∞)) (c * S n) := by
    filter_upwards [hF0.eventually (eventually_lt_nhds (ENNReal.coe_pos.2 hε))] with n hn
    exact (hbound n).trans (by rw [add_comm]; exact add_le_add le_rfl hn.le)
  have hmono : Monotone fun y : ℝ≥0∞ => y + (ε : ℝ≥0∞) := fun _ _ h => add_le_add h le_rfl
  calc limsup (fun n => ∑ i, reward Φ (π n) i ω) atTop
      ≤ limsup ((fun y => y + (ε : ℝ≥0∞)) ∘ fun n => c * S n) atTop := limsup_le_limsup hev
    _ = limsup (fun n => c * S n) atTop + ε :=
        (hmono.map_limsup_of_continuousAt _ (continuous_id.add continuous_const).continuousAt).symm
    _ = c * limsup S atTop + ε := by rw [ENNReal.limsup_const_mul_of_ne_top hc]
    _ ≤ _ := add_le_add (mul_le_mul' le_rfl hL) le_rfl

end appendix_B

end WeakPathwiseIto
