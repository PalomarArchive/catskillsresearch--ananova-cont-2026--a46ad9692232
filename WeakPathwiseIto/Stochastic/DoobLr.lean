/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache-2.0 license as described in file LICENSE.
-/
module

public import Mathlib
public import BrownianMotion.Auxiliary.Martingale

/-! # Doob's `L^r` maximal inequality (discrete time, `r > 1`)

Infrastructure for the **original authors' proof** of Theorem 5.2 (arXiv:2608.07365v3, Appendix B,
eq. (martingale-moments)): Mathlib has Doob's weak-type maximal inequality
(`MeasureTheory.maximal_ineq`) but no strong-type `L^r` version. Derived by the layer-cake formula
and Hölder's inequality:

* `doobLr.lintegral_rpow_le_of_weak_type`: if `t μ(Y ≥ t) ≤ ∫_{Y ≥ t} X` for all `t > 0` and
  `E Y^r < ∞`, then `E Y^r ≤ (r/(r-1))^r E X^r`;
* `doobLr.lintegral_sup_rpow_le`: for a real martingale with `M_k ∈ L^r`,
  `E (max_{k ≤ n} |M_k|)^r ≤ (r/(r-1))^r E |M_n|^r`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set Finset
open scoped ENNReal NNReal

namespace WeakPathwiseIto

namespace doobLr

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

/-- **Subgoal** (original authors' proof of Theorem 5.2, Doob `L^r`): `∫_{(0, y]} t^{r-2} dt =
y^{r-1}/(r-1)` for `r > 1`, `y ≥ 0`. -/
theorem lintegral_rpow_Ioc {r : ℝ} (hr : 1 < r) {y : ℝ} (hy : 0 ≤ y) :
    ∫⁻ t in Ioc 0 y, ENNReal.ofReal (t ^ (r - 2)) = ENNReal.ofReal (y ^ (r - 1) / (r - 1)) := by
  have hint : IntegrableOn (fun t : ℝ => t ^ (r - 2)) (Ioc 0 y) :=
    (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := y) (by linarith)).1
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    ((ae_restrict_mem measurableSet_Ioc).mono fun t ht => Real.rpow_nonneg ht.1.le _),
    ← intervalIntegral.integral_of_le hy, integral_rpow (Or.inl (by linarith))]
  congr 1
  rw [show r - 2 + 1 = r - 1 by ring, Real.zero_rpow (by linarith), sub_zero]

/-- **Subgoal** (original authors' proof of Theorem 5.2, Doob `L^r`, weak type ⇒ strong type):
if `0 ≤ Y`, `X` measurable, `E Y^r < ∞` and `t μ(Y ≥ t) ≤ ∫_{Y ≥ t} X` for all `t > 0`, then
`E Y^r ≤ (r/(r-1))^r E X^r` (layer cake: `E Y^r = r ∫_0^∞ t^{r-1} μ(Y ≥ t) dt
≤ r/(r-1) E[X Y^{r-1}] ≤ r/(r-1) ‖X‖_r ‖Y‖_r^{r-1}`). -/
theorem lintegral_rpow_le_of_weak_type [SFinite μ] {X Y : Ω → ℝ} {r : ℝ} (hr : 1 < r)
    (hY0 : 0 ≤ Y) (hXm : Measurable X) (hYm : Measurable Y)
    (hYr : ∫⁻ ω, ENNReal.ofReal (Y ω) ^ r ∂μ < ∞)
    (h : ∀ t : ℝ, 0 < t →
      ENNReal.ofReal t * μ {ω | t ≤ Y ω} ≤ ∫⁻ ω in {ω | t ≤ Y ω}, ENNReal.ofReal (X ω) ∂μ) :
    ∫⁻ ω, ENNReal.ofReal (Y ω) ^ r ∂μ ≤
      ENNReal.ofReal (r / (r - 1)) ^ r * ∫⁻ ω, ENNReal.ofReal (X ω) ^ r ∂μ := by
  have hr0 : 0 < r := by linarith
  have hr1 : 0 < r - 1 := by linarith
  set a := ∫⁻ ω, ENNReal.ofReal (X ω) ^ r ∂μ with ha
  set b := ∫⁻ ω, ENNReal.ofReal (Y ω) ^ r ∂μ with hb
  -- layer cake
  have hlc : b = ENNReal.ofReal r *
      ∫⁻ t in Ioi 0, μ {ω | t ≤ Y ω} * ENNReal.ofReal (t ^ (r - 1)) := by
    rw [← lintegral_rpow_eq_lintegral_meas_le_mul μ (Eventually.of_forall hY0)
      hYm.aemeasurable hr0]
    refine lintegral_congr fun ω => ?_
    rw [ENNReal.ofReal_rpow_of_nonneg (hY0 ω) hr0.le]
  have hstep : ∫⁻ t in Ioi 0, μ {ω | t ≤ Y ω} * ENNReal.ofReal (t ^ (r - 1)) ≤
      ∫⁻ t in Ioi 0, ∫⁻ ω, {ω | t ≤ Y ω}.indicator
        (fun ω => ENNReal.ofReal (X ω) * ENNReal.ofReal (t ^ (r - 2))) ω ∂μ := by
    refine setLIntegral_mono' measurableSet_Ioi fun t ht => ?_
    have ht : 0 < t := ht
    rw [lintegral_indicator (measurableSet_le measurable_const hYm),
      lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
    have he : ENNReal.ofReal (t ^ (r - 1)) = ENNReal.ofReal t * ENNReal.ofReal (t ^ (r - 2)) := by
      rw [← ENNReal.ofReal_mul ht.le, ← Real.rpow_one_add' ht.le (by linarith)]
      congr 2; ring
    rw [he]
    calc μ {ω | t ≤ Y ω} * (ENNReal.ofReal t * ENNReal.ofReal (t ^ (r - 2)))
        = (ENNReal.ofReal t * μ {ω | t ≤ Y ω}) * ENNReal.ofReal (t ^ (r - 2)) := by ring
      _ ≤ _ := by gcongr; exact h t ht
  have hswap : ∫⁻ t in Ioi 0, ∫⁻ ω, {ω | t ≤ Y ω}.indicator
        (fun ω => ENNReal.ofReal (X ω) * ENNReal.ofReal (t ^ (r - 2))) ω ∂μ
      = ∫⁻ ω, ENNReal.ofReal (X ω) * ENNReal.ofReal (Y ω ^ (r - 1) / (r - 1)) ∂μ := by
    rw [lintegral_lintegral_swap]
    · refine lintegral_congr fun ω => ?_
      have : ∀ t, {ω | t ≤ Y ω}.indicator
          (fun ω => ENNReal.ofReal (X ω) * ENNReal.ofReal (t ^ (r - 2))) ω =
          (Iic (Y ω)).indicator (fun t => ENNReal.ofReal (X ω) * ENNReal.ofReal (t ^ (r - 2))) t := by
        intro t; by_cases ht : t ≤ Y ω <;> simp [ht, Set.indicator]
      simp_rw [this]
      rw [lintegral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic,
        Iic_inter_Ioi, lintegral_const_mul (ENNReal.ofReal (X ω)) (f := fun a : ℝ => ENNReal.ofReal (a ^ (r - 2)))
          (measurable_id.pow_const (r - 2)).ennreal_ofReal,
        lintegral_rpow_Ioc hr (hY0 ω)]
    · have hu : (Function.uncurry fun t ω => {ω | t ≤ Y ω}.indicator
          (fun ω => ENNReal.ofReal (X ω) * ENNReal.ofReal (t ^ (r - 2))) ω) =
          {p : ℝ × Ω | p.1 ≤ Y p.2}.indicator
            (fun p => ENNReal.ofReal (X p.2) * ENNReal.ofReal (p.1 ^ (r - 2))) := by
        ext p; simp [Set.indicator, Function.uncurry]
      rw [hu]
      exact (((hXm.comp measurable_snd).ennreal_ofReal.mul
        (measurable_fst.pow_const _).ennreal_ofReal).indicator
        (measurableSet_le measurable_fst (hYm.comp measurable_snd))).aemeasurable
  -- Hölder with exponents r and q = r/(r-1)
  have hq : r.HolderConjugate (r / (r - 1)) := (Real.holderConjugate_iff_eq_conjExponent hr).2 rfl
  have hY' : ∀ ω, ENNReal.ofReal (Y ω ^ (r - 1) / (r - 1)) =
      ENNReal.ofReal (1 / (r - 1)) * ENNReal.ofReal (Y ω) ^ (r - 1) := fun ω => by
    rw [ENNReal.ofReal_rpow_of_nonneg (hY0 ω) hr1.le, ← ENNReal.ofReal_mul (by positivity)]
    congr 1; ring
  have hhold : ∫⁻ ω, ENNReal.ofReal (X ω) * ENNReal.ofReal (Y ω ^ (r - 1) / (r - 1)) ∂μ ≤
      ENNReal.ofReal (1 / (r - 1)) * (a ^ (1 / r) * b ^ (1 / (r / (r - 1)))) := by
    simp_rw [hY', mul_left_comm (ENNReal.ofReal (X _))]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    gcongr
    have := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hq hXm.ennreal_ofReal.aemeasurable
      (hYm.ennreal_ofReal.pow_const (r - 1)).aemeasurable
    refine this.trans_eq ?_
    congr 2
    refine lintegral_congr fun ω => ?_
    rw [← ENNReal.rpow_mul]
    congr 1
    field_simp
  set K : ℝ≥0∞ := ENNReal.ofReal (r / (r - 1)) with hK
  have key : b ≤ K * (a ^ (1 / r) * b ^ (1 / (r / (r - 1)))) := by
    have hKe : K = ENNReal.ofReal r * ENNReal.ofReal (1 / (r - 1)) := by
      rw [hK, ← ENNReal.ofReal_mul hr0.le]; congr 1; ring
    calc b ≤ ENNReal.ofReal r * ∫⁻ t in Ioi 0, ∫⁻ ω, {ω | t ≤ Y ω}.indicator
          (fun ω => ENNReal.ofReal (X ω) * ENNReal.ofReal (t ^ (r - 2))) ω ∂μ := by
          rw [hlc]; gcongr
      _ ≤ ENNReal.ofReal r * (ENNReal.ofReal (1 / (r - 1)) *
            (a ^ (1 / r) * b ^ (1 / (r / (r - 1))))) := by
          rw [hswap]; gcongr
      _ = _ := by rw [hKe, mul_assoc]
  -- algebra: b = β^r, b^{1/q} = β^{r-1}
  set β := b ^ (1 / r) with hβ
  have hbβ : b = β ^ r := by
    rw [hβ, ← ENNReal.rpow_mul, one_div_mul_cancel hr0.ne', ENNReal.rpow_one]
  have hbq : b ^ (1 / (r / (r - 1))) = β ^ (r - 1) := by
    rw [hbβ, ← ENNReal.rpow_mul]; congr 1; field_simp
  rcases eq_or_ne β 0 with h0 | h0
  · rw [hbβ, h0, ENNReal.zero_rpow_of_pos hr0]; exact zero_le
  have htop : β ≠ ⊤ := by
    rw [hβ]; exact ENNReal.rpow_ne_top_of_nonneg (by positivity) hYr.ne
  have hβr : β ^ r = β * β ^ (r - 1) := by
    conv_lhs => rw [show r = 1 + (r - 1) by ring]
    rw [ENNReal.rpow_add _ _ h0 htop, ENNReal.rpow_one]
  have hc0 : β ^ (r - 1) ≠ 0 := (ENNReal.rpow_pos (pos_iff_ne_zero.2 h0) htop).ne'
  have hct : β ^ (r - 1) ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hr1.le htop
  have hle : β ≤ K * a ^ (1 / r) := by
    have : β * β ^ (r - 1) ≤ (K * a ^ (1 / r)) * β ^ (r - 1) := by
      rw [← hβr, ← hbβ, mul_assoc, ← hbq]; exact key
    exact (ENNReal.mul_le_mul_iff_left hc0 hct).1 this
  calc b = β ^ r := hbβ
    _ ≤ (K * a ^ (1 / r)) ^ r := ENNReal.rpow_le_rpow hle hr0.le
    _ = K ^ r * a := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hr0.le, ← ENNReal.rpow_mul, one_div_mul_cancel hr0.ne',
          ENNReal.rpow_one]

/-- **Subgoal** (Theorem 5.2 original authors' proof, Doob L^r maximal inequality): **Doob's `L^r` maximal inequality** (discrete time, `r > 1`; original authors' proof of
Theorem 5.2): for a real martingale `M` with `M_k ∈ L^r`,
`E (max_{k ≤ n} |M_k|)^r ≤ (r/(r-1))^r E |M_n|^r`. -/
theorem lintegral_sup_rpow_le [IsFiniteMeasure μ] {𝓕 : Filtration ℕ mΩ} {M : ℕ → Ω → ℝ}
    (hM : Martingale M 𝓕 μ) {r : ℝ} (hr : 1 < r)
    (hMr : ∀ n, MemLp (M n) (ENNReal.ofReal r) μ) (n : ℕ) :
    ∫⁻ ω, (⨆ k ∈ range (n + 1), ‖M k ω‖ₑ) ^ r ∂μ ≤
      ENNReal.ofReal (r / (r - 1)) ^ r * ∫⁻ ω, ‖M n ω‖ₑ ^ r ∂μ := by
  have hr0 : 0 < r := by linarith
  set f : ℕ → Ω → ℝ := fun k ω => ‖M k ω‖ with hf
  set Y : Ω → ℝ := fun ω => (range (n + 1)).sup' nonempty_range_add_one fun k => f k ω
    with hYdef
  have hfm : ∀ k, Measurable (f k) := fun k =>
    ((hM.stronglyMeasurable k).mono (𝓕.le k)).measurable.norm
  have hY0 : 0 ≤ Y := fun ω => le_sup'_of_le _ (mem_range.2 (Nat.succ_pos n)) (norm_nonneg _)
  have hsup : ∀ ω, (⨆ k ∈ range (n + 1), ‖M k ω‖ₑ) = ENNReal.ofReal (Y ω) := by
    intro ω
    refine le_antisymm (iSup₂_le fun k hk => ?_) ?_
    · rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (le_sup' (fun k => f k ω) hk)
    · obtain ⟨k, hk, hk'⟩ := exists_mem_eq_sup' nonempty_range_add_one fun k => f k ω
      rw [hYdef]; simp only; rw [hk', hf]; simp only
      rw [ofReal_norm]
      exact le_iSup₂ (f := fun k _ => ‖M k ω‖ₑ) k hk
  have hpow : ∀ k ω, ‖M k ω‖ₑ ^ r = ENNReal.ofReal (f k ω) ^ r := fun k ω => by
    rw [ofReal_norm]
  have hfin : ∀ k, ∫⁻ ω, ENNReal.ofReal (f k ω) ^ r ∂μ < ∞ := by
    intro k
    have := lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top (p := ENNReal.ofReal r)
      (by simp [hr0]) ENNReal.ofReal_ne_top (hMr k).eLpNorm_lt_top
    rw [ENNReal.toReal_ofReal hr0.le] at this
    refine lt_of_le_of_lt (le_of_eq (lintegral_congr fun ω => ?_)) this
    rw [hpow]
  simp_rw [hsup, hpow]
  refine lintegral_rpow_le_of_weak_type hr hY0 (hfm n)
    (Finset.measurable_range_sup'' fun k _ => hfm k) ?_ ?_
  · have hle : ∀ ω, ENNReal.ofReal (Y ω) ^ r ≤
        ∑ k ∈ range (n + 1), ENNReal.ofReal (f k ω) ^ r := by
      intro ω
      obtain ⟨k, hk, hk'⟩ := exists_mem_eq_sup' nonempty_range_add_one fun k => f k ω
      rw [hYdef]; simp only; rw [hk']
      exact single_le_sum (f := fun k => ENNReal.ofReal (f k ω) ^ r)
        (fun _ _ => zero_le) hk
    calc ∫⁻ ω, ENNReal.ofReal (Y ω) ^ r ∂μ
        ≤ ∫⁻ ω, ∑ k ∈ range (n + 1), ENNReal.ofReal (f k ω) ^ r ∂μ := lintegral_mono hle
      _ = ∑ k ∈ range (n + 1), ∫⁻ ω, ENNReal.ofReal (f k ω) ^ r ∂μ :=
          lintegral_finsetSum _ fun k _ => (hfm k).ennreal_ofReal.pow_const r
      _ < ∞ := ENNReal.sum_lt_top.2 fun k _ => hfin k
  · intro t ht
    have hmax := maximal_ineq (𝒢 := 𝓕) (μ := μ) hM.submartingale_norm
      (fun k ω => norm_nonneg (M k ω)) (ε := t.toNNReal) n
    have hcoe : ((t.toNNReal : ℝ)) = t := Real.coe_toNNReal t ht.le
    rw [hcoe] at hmax
    refine le_trans (le_of_eq rfl) (hmax.trans (le_of_eq ?_))
    rw [ofReal_integral_eq_lintegral_ofReal ((hM.integrable n).norm.integrableOn)
      (Eventually.of_forall fun ω => norm_nonneg _)]

end doobLr

end WeakPathwiseIto
