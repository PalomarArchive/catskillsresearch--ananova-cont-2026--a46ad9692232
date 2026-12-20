/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache-2.0 license as described in file LICENSE.
-/
module

public import Mathlib
public import WeakPathwiseIto.Appendix.HeatKernel
public import WeakPathwiseIto.Occupation.OccupationConstant
public import WeakPathwiseIto.Occupation.DiscreteOccupationDensity

/-!
# Lemma A.2 (v3): Gaussian majorant, eq. (34)

For `R_τ ~ N(0, τ I_d)` and `1 ≤ a ≤ 2` there is `C = C(a, d)` with
`E[|R_τ|^{2(a-1)} L_{0,R_τ}(z)] ≤ C τ^{a-1} ∫_0^{cτ} p_s(z) ds` for `c ≥ 16` and a.e. `z`.

The proof follows the paper's estimates without first scaling to `τ = 1`: on the support of
`L_{0,u}(z)` one has `|z| ≤ |u|` and `|z - u| ≤ |u|`; the polynomial weight is absorbed into the
Gaussian, `|u|^{2β} p_τ(u) ≤ 32 τ^β (2πτ)^{-d/2} e^{-|z|²/(8τ)} e^{-|u|²/(8τ)}`; the resulting
integrals are bounded by `C τ^{1-d/2} e^{-|z|²/(8τ)}` (plus `|z|^{2-d} e^{-|z|²/(8τ)}` when
`d ≥ 2`), and `∫_0^{16τ} p_s(z) ds` is bounded below on `[8τ, 16τ]` and, near the origin, on
`[|z|², 2|z|²]`. Monotonicity in `c` gives `c ≥ 16`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Set ProbabilityTheory
open scoped ENNReal

namespace WeakPathwiseIto

namespace lemma_A_2

open discreteOccupationDensity

variable {d : ℕ}

/-- **Subgoal** (Lemma A.2 proof, `c_d ≥ 0`). -/
theorem occupationConstant_nonneg (d : ℕ) : 0 ≤ occupationConstant d := by
  unfold occupationConstant; positivity

/-- **Subgoal** (Lemma A.2 proof, the support ball of the increment density lies inside the closed
ball of radius `|u|` about the origin): on `Q(0,u)`, `|z| ≤ |u|` and `|z - u| ≤ |u|`. -/
theorem norm_le_of_mem {u z : Rd d} (hz : z ∈ incrementBall 0 u) : ‖z‖ ≤ ‖u‖ ∧ ‖z - u‖ ≤ ‖u‖ := by
  have hm : midpoint ℝ (0 : Rd d) u = (2 : ℝ)⁻¹ • u := by
    rw [midpoint_eq_smul_add, zero_add, invOf_eq_inv]
  rw [incrementBall, Metric.mem_closedBall, hm, dist_zero_left, dist_eq_norm] at hz
  have h2 : ‖(2 : ℝ)⁻¹ • u‖ = ‖u‖ / 2 := by
    rw [norm_smul]; norm_num; ring
  constructor
  · calc ‖z‖ = ‖(z - (2 : ℝ)⁻¹ • u) + (2 : ℝ)⁻¹ • u‖ := by rw [sub_add_cancel]
      _ ≤ ‖z - (2 : ℝ)⁻¹ • u‖ + ‖(2 : ℝ)⁻¹ • u‖ := norm_add_le _ _
      _ ≤ ‖u‖ := by linarith
  · calc ‖z - u‖ = ‖(z - (2 : ℝ)⁻¹ • u) - (2 : ℝ)⁻¹ • u‖ := by congr 1; module
      _ ≤ ‖z - (2 : ℝ)⁻¹ • u‖ + ‖(2 : ℝ)⁻¹ • u‖ := norm_sub_le _ _
      _ ≤ ‖u‖ := by linarith

/-- **Subgoal** (Lemma A.2 proof, from the explicit formula for `L_{0,u}`): `L_{0,u}(z)` vanishes
unless `|z| ≤ |u|` and `|z - u| ≤ |u|`, where it is `c_d (|z|^{2-d} + |z - u|^{2-d})`. -/
theorem piece_zero_le (u z : Rd d) :
    piece 0 u z ≤ if ‖z‖ ≤ ‖u‖ ∧ ‖z - u‖ ≤ ‖u‖ then
      occupationConstant d * (‖z‖ ^ (2 - (d : ℝ)) + ‖z - u‖ ^ (2 - (d : ℝ))) else 0 := by
  have hnn : 0 ≤ occupationConstant d * (‖z‖ ^ (2 - (d : ℝ)) + ‖z - u‖ ^ (2 - (d : ℝ))) :=
    mul_nonneg (occupationConstant_nonneg d)
      (add_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg (norm_nonneg _) _))
  have hrhs : 0 ≤ (if ‖z‖ ≤ ‖u‖ ∧ ‖z - u‖ ≤ ‖u‖ then
      occupationConstant d * (‖z‖ ^ (2 - (d : ℝ)) + ‖z - u‖ ^ (2 - (d : ℝ))) else 0) := by
    split_ifs
    · exact hnn
    · exact le_refl (0 : ℝ)
  unfold piece
  by_cases h0 : (0 : Rd d) = u
  · rw [ite_eq_left h0]; exact hrhs
  · rw [ite_eq_right h0]
    by_cases hz : z ∈ incrementBall 0 u
    · rw [indicator_of_mem hz, sub_zero, ite_eq_left (norm_le_of_mem hz)]
    · rw [indicator_of_notMem hz]; exact hrhs

/-- **Subgoal** (Lemma A.2 proof, a polynomial factor is dominated by a Gaussian): for `x ≥ 0` and
`0 ≤ β ≤ 2`, `x^β e^{-x/4} ≤ 32`. -/
theorem rpow_mul_exp_le {x β : ℝ} (hx : 0 ≤ x) (hβ0 : 0 ≤ β) (hβ2 : β ≤ 2) :
    x ^ β * Real.exp (-x / 4) ≤ 32 := by
  have h1 : x ^ β ≤ 1 + x ^ 2 := by
    rcases le_total x 1 with h | h
    · have := Real.rpow_le_one hx h hβ0
      nlinarith [sq_nonneg x]
    · have := Real.rpow_le_rpow_of_exponent_le h hβ2
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at this
      linarith
  have h2 : 1 + x ^ 2 ≤ 32 * Real.exp (x / 4) := by
    have := Real.quadratic_le_exp_of_nonneg (show 0 ≤ x / 4 by positivity)
    have e : (x / 4) ^ 2 / 2 = x ^ 2 / 32 := by ring
    nlinarith
  calc x ^ β * Real.exp (-x / 4) ≤ (1 + x ^ 2) * Real.exp (-x / 4) :=
        mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    _ ≤ 32 * Real.exp (x / 4) * Real.exp (-x / 4) :=
        mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
    _ = 32 := by rw [mul_assoc, ← Real.exp_add]; ring_nf; simp

/-- **Subgoal** (Lemma A.2 proof, Gaussian absorption with the cut-off `|u| ≥ |z|`): for
`0 ≤ β ≤ 2` and `|u| ≥ r ≥ 0`,
`|u|^{2β} p_τ(u) ≤ 32 τ^β (2πτ)^{-d/2} e^{-r²/(8τ)} e^{-|u|²/(8τ)}`. -/
theorem rpow_mul_heatKernel_le {τ β r : ℝ} (hτ : 0 < τ) (hβ0 : 0 ≤ β) (hβ2 : β ≤ 2) {u : Rd d}
    (hr : 0 ≤ r) (hru : r ≤ ‖u‖) :
    ‖u‖ ^ (2 * β) * heatKernel d τ u ≤ 32 * τ ^ β * (2 * Real.pi * τ) ^ (-(d : ℝ) / 2) *
      Real.exp (-r ^ 2 / (8 * τ)) * Real.exp (-‖u‖ ^ 2 / (8 * τ)) := by
  set x := ‖u‖ ^ 2 / τ with hxdef
  have hx : 0 ≤ x := by positivity
  have hu2 : ‖u‖ ^ (2 * β) = τ ^ β * x ^ β := by
    rw [Real.rpow_mul (norm_nonneg u), show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
      ← Real.mul_rpow hτ.le hx, hxdef, mul_div_cancel₀ _ hτ.ne']
  have hexp : Real.exp (-‖u‖ ^ 2 / (2 * τ)) =
      Real.exp (-x / 4) * Real.exp (-‖u‖ ^ 2 / (8 * τ)) * Real.exp (-‖u‖ ^ 2 / (8 * τ)) := by
    rw [← Real.exp_add, ← Real.exp_add, hxdef]
    congr 1
    field_simp
    ring
  have hmono : Real.exp (-‖u‖ ^ 2 / (8 * τ)) ≤ Real.exp (-r ^ 2 / (8 * τ)) := by
    apply Real.exp_le_exp.2
    rw [neg_div, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ hr hru 2) (by positivity)
  have hw : 0 ≤ (2 * Real.pi * τ) ^ (-(d : ℝ) / 2) := Real.rpow_nonneg (by positivity) _
  unfold heatKernel
  calc ‖u‖ ^ (2 * β) * ((2 * Real.pi * τ) ^ (-(d : ℝ) / 2) * Real.exp (-‖u‖ ^ 2 / (2 * τ))) =
      (2 * Real.pi * τ) ^ (-(d : ℝ) / 2) * τ ^ β * (x ^ β * Real.exp (-x / 4)) *
        Real.exp (-‖u‖ ^ 2 / (8 * τ)) * Real.exp (-‖u‖ ^ 2 / (8 * τ)) := by
        rw [hu2, hexp]; ring
    _ ≤ (2 * Real.pi * τ) ^ (-(d : ℝ) / 2) * τ ^ β * 32 * Real.exp (-r ^ 2 / (8 * τ)) *
        Real.exp (-‖u‖ ^ 2 / (8 * τ)) := by
        have h32 := rpow_mul_exp_le hx hβ0 hβ2
        have hτβ : 0 ≤ τ ^ β := Real.rpow_nonneg hτ.le _
        gcongr
    _ = _ := by ring

/-- **Subgoal** (Lemma A.2 proof, Gaussian integral): `∫ e^{-|u|²/(8τ)} du = (8πτ)^{d/2}`. -/
theorem lintegral_exp_neg {τ : ℝ} (hτ : 0 < τ) :
    ∫⁻ u : Rd d, ENNReal.ofReal (Real.exp (-‖u‖ ^ 2 / (8 * τ))) =
      ENNReal.ofReal ((8 * Real.pi * τ) ^ ((d : ℝ) / 2)) := by
  have hb : 0 < 1 / (8 * τ) := by positivity
  have h := GaussianFourier.integral_rexp_neg_mul_sq_norm (V := Rd d) hb
  rw [finrank_euclideanSpace, Fintype.card_fin] at h
  have heq : ∀ u : Rd d, Real.exp (-‖u‖ ^ 2 / (8 * τ)) =
      Real.exp (-(1 / (8 * τ)) * ‖u‖ ^ 2) := fun u => by congr 1; ring
  have hint : Integrable (fun u : Rd d => Real.exp (-(1 / (8 * τ)) * ‖u‖ ^ 2)) :=
    Integrable.of_integral_ne_zero (by rw [h]; positivity)
  simp_rw [heq]
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ => (Real.exp_pos _).le), h]
  congr 2
  field_simp

/-- **Subgoal** (Lemma A.2 proof, scaling of `∫_{B(0,ρ)} |v|^{2-d} dv = ρ² ∫_{B(0,1)} |v|^{2-d} dv`). -/
theorem integral_ball_rpow {ρ : ℝ} (hρ : 0 < ρ) :
    ∫ v in Metric.ball (0 : Rd d) ρ, ‖v‖ ^ (2 - (d : ℝ)) =
      ρ ^ 2 * ∫ v in Metric.ball (0 : Rd d) 1, ‖v‖ ^ (2 - (d : ℝ)) := by
  have key := Measure.integral_comp_smul_of_nonneg (μ := (volume : Measure (Rd d)))
    ((Metric.ball (0 : Rd d) ρ).indicator fun v => ‖v‖ ^ (2 - (d : ℝ))) ρ (hR := hρ.le)
  rw [finrank_euclideanSpace_fin] at key
  have hpt : ∀ w : Rd d, (Metric.ball (0 : Rd d) ρ).indicator (fun v => ‖v‖ ^ (2 - (d : ℝ))) (ρ • w) =
      ρ ^ (2 - (d : ℝ)) * (Metric.ball (0 : Rd d) 1).indicator (fun v => ‖v‖ ^ (2 - (d : ℝ))) w := by
    intro w
    by_cases hw : w ∈ Metric.ball (0 : Rd d) 1
    · have hm : ρ • w ∈ Metric.ball (0 : Rd d) ρ := by
        rw [mem_ball_zero_iff] at hw ⊢
        rw [norm_smul, Real.norm_of_nonneg hρ.le]
        nlinarith
      rw [indicator_of_mem hm, indicator_of_mem hw, norm_smul, Real.norm_of_nonneg hρ.le,
        Real.mul_rpow hρ.le (norm_nonneg _)]
    · have hm : ρ • w ∉ Metric.ball (0 : Rd d) ρ := by
        rw [mem_ball_zero_iff] at hw ⊢
        rw [norm_smul, Real.norm_of_nonneg hρ.le]
        push Not at hw ⊢
        nlinarith
      rw [indicator_of_notMem hm, indicator_of_notMem hw, mul_zero]
  simp_rw [hpt, integral_const_mul, smul_eq_mul] at key
  rw [← integral_indicator measurableSet_ball, ← integral_indicator measurableSet_ball]
  have hρd : (ρ ^ d : ℝ) ≠ 0 := by positivity
  set A := ∫ x, (Metric.ball (0 : Rd d) ρ).indicator (fun v => ‖v‖ ^ (2 - (d : ℝ))) x
  set B := ∫ x, (Metric.ball (0 : Rd d) 1).indicator (fun v => ‖v‖ ^ (2 - (d : ℝ))) x
  calc A = ρ ^ d * ((ρ ^ d)⁻¹ * A) := by field_simp
    _ = ρ ^ d * (ρ ^ (2 - (d : ℝ)) * B) := by rw [key]
    _ = ρ ^ 2 * B := by
      rw [← mul_assoc, ← Real.rpow_natCast ρ d, ← Real.rpow_add hρ,
        show (d : ℝ) + (2 - d) = ((2 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]

/-- **Subgoal** (Lemma A.2 proof, in dimensions `d ≥ 2` the remaining integral admits a bound independent of the parameters, in
scaled form): `∫ |z - u|^{2-d} e^{-|u|²/(8τ)} du ≤ τ (∫_{B(0,1)} |v|^{2-d} dv + (8π)^{d/2})`. -/
theorem lintegral_rpow_mul_exp_le (hd : 2 ≤ d) {τ : ℝ} (hτ : 0 < τ) (z : Rd d) :
    ∫⁻ u, ENNReal.ofReal (‖z - u‖ ^ (2 - (d : ℝ))) * ENNReal.ofReal (Real.exp (-‖u‖ ^ 2 / (8 * τ))) ≤
      ENNReal.ofReal (τ * ((∫ v in Metric.ball (0 : Rd d) 1, ‖v‖ ^ (2 - (d : ℝ))) +
        (8 * Real.pi) ^ ((d : ℝ) / 2))) := by
  set ρ : ℝ := τ ^ (1 / 2 : ℝ) with hρdef
  have hρ : 0 < ρ := Real.rpow_pos_of_pos hτ _
  have hρ2 : ρ ^ 2 = τ := by
    rw [hρdef, ← Real.rpow_natCast, ← Real.rpow_mul hτ.le]; norm_num
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  set K := ∫ v in Metric.ball (0 : Rd d) 1, ‖v‖ ^ (2 - (d : ℝ)) with hK
  set f : Rd d → ℝ≥0∞ := fun u => ENNReal.ofReal (‖z - u‖ ^ (2 - (d : ℝ))) with hf
  set e : Rd d → ℝ≥0∞ := fun u => ENNReal.ofReal (Real.exp (-‖u‖ ^ 2 / (8 * τ))) with he
  have hpt : ∀ u, f u * e u ≤ (Metric.ball z ρ).indicator f u + ENNReal.ofReal (ρ ^ (2 - (d : ℝ))) * e u := by
    intro u
    by_cases hu : u ∈ Metric.ball z ρ
    · rw [indicator_of_mem hu]
      have he1 : e u ≤ 1 := by
        rw [he, ENNReal.ofReal_le_one, Real.exp_le_one_iff]
        have : 0 < 8 * τ := by positivity
        exact div_nonpos_of_nonpos_of_nonneg (by nlinarith [sq_nonneg ‖u‖]) this.le
      calc f u * e u ≤ f u * 1 := by gcongr
        _ ≤ _ := by rw [mul_one]; exact le_self_add
    · rw [indicator_of_notMem hu, zero_add]
      rw [Metric.mem_ball, dist_eq_norm, not_lt] at hu
      refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
      exact Real.rpow_le_rpow_of_nonpos hρ (show ρ ≤ ‖z - u‖ by rw [norm_sub_rev]; exact hu)
        (by linarith)
  have hball : ∫⁻ u, (Metric.ball z ρ).indicator f u = ENNReal.ofReal (τ * K) := by
    set g : Rd d → ℝ≥0∞ :=
      (Metric.ball (0 : Rd d) ρ).indicator fun v => ENNReal.ofReal (‖v‖ ^ (2 - (d : ℝ))) with hg
    have hfg : ∀ u, (Metric.ball z ρ).indicator f u = g (z - u) := by
      intro u
      have hiff : u ∈ Metric.ball z ρ ↔ z - u ∈ Metric.ball (0 : Rd d) ρ := by
        rw [Metric.mem_ball, mem_ball_zero_iff, dist_eq_norm, norm_sub_rev]
      by_cases hu : u ∈ Metric.ball z ρ
      · rw [indicator_of_mem hu, hg, indicator_of_mem (hiff.1 hu)]
      · rw [indicator_of_notMem hu, hg, indicator_of_notMem (fun h => hu (hiff.2 h))]
    simp_rw [hfg]
    rw [lintegral_sub_left_eq_self g z, hg, lintegral_indicator measurableSet_ball,
      ← ofReal_integral_eq_lintegral_ofReal]
    · rw [integral_ball_rpow hρ, hρ2]
    · have := occupationConstant.integrableOn_term (0 : Rd d) ρ
      simp only [sub_zero] at this
      exact this
    · exact ae_of_all _ fun _ => Real.rpow_nonneg (norm_nonneg _) _
  have hmeas : AEMeasurable ((Metric.ball z ρ).indicator f) volume := by
    refine (Measurable.indicator ?_ measurableSet_ball).aemeasurable
    exact ENNReal.measurable_ofReal.comp ((measurable_const.sub measurable_id).norm.pow_const _)
  calc ∫⁻ u, f u * e u ≤ ∫⁻ u, ((Metric.ball z ρ).indicator f u +
        ENNReal.ofReal (ρ ^ (2 - (d : ℝ))) * e u) := lintegral_mono hpt
    _ = ENNReal.ofReal (τ * K) + ENNReal.ofReal (ρ ^ (2 - (d : ℝ))) *
        ENNReal.ofReal ((8 * Real.pi * τ) ^ ((d : ℝ) / 2)) := by
      rw [lintegral_add_left' hmeas, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hball, he,
        lintegral_exp_neg hτ]
    _ = ENNReal.ofReal (τ * (K + (8 * Real.pi) ^ ((d : ℝ) / 2))) := by
      have hK0 : 0 ≤ K := setIntegral_nonneg measurableSet_ball fun _ _ => Real.rpow_nonneg (norm_nonneg _) _
      rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hρ.le _), ← ENNReal.ofReal_add (by positivity)
        (mul_nonneg (Real.rpow_nonneg hρ.le _) (Real.rpow_nonneg (by positivity) _))]
      congr 1
      have h1 : ρ ^ (2 - (d : ℝ)) = τ ^ ((1 / 2 : ℝ) * (2 - d)) := by
        rw [hρdef, ← Real.rpow_mul hτ.le]
      have h2 : (8 * Real.pi * τ) ^ ((d : ℝ) / 2) = (8 * Real.pi) ^ ((d : ℝ) / 2) * τ ^ ((d : ℝ) / 2) :=
        Real.mul_rpow (by positivity) hτ.le
      have h3 : τ ^ ((1 / 2 : ℝ) * (2 - d)) * τ ^ ((d : ℝ) / 2) = τ := by
        rw [← Real.rpow_add hτ, show (1 / 2 : ℝ) * (2 - d) + d / 2 = 1 by ring, Real.rpow_one]
      rw [h1, h2]
      linear_combination (8 * Real.pi) ^ ((d : ℝ) / 2) * h3

/-- **Subgoal** (Lemma A.2 proof, lower bound on `[8τ, 16τ]`):
`τ (2πτ)^{-d/2} e^{-|z|²/(16τ)} ≤ (16^{d/2}/8) ∫_0^{16τ} p_s(z) ds`. -/
theorem lower_far {τ : ℝ} (hτ : 0 < τ) (z : Rd d) :
    ENNReal.ofReal (τ * (2 * Real.pi * τ) ^ (-(d : ℝ) / 2) * Real.exp (-‖z‖ ^ 2 / (16 * τ))) ≤
      ENNReal.ofReal (16 ^ ((d : ℝ) / 2) / 8) *
        ∫⁻ s in Ioc 0 (16 * τ), ENNReal.ofReal (heatKernel d s z) := by
  set w := (2 * Real.pi * τ) ^ (-(d : ℝ) / 2) with hw
  set E := Real.exp (-‖z‖ ^ 2 / (16 * τ)) with hE
  have h16 : (16 : ℝ) ^ (-(d : ℝ) / 2) * (16 : ℝ) ^ ((d : ℝ) / 2) = 1 := by
    rw [← Real.rpow_add (by norm_num), show -(d : ℝ) / 2 + d / 2 = 0 by ring, Real.rpow_zero]
  have hpt : ∀ s ∈ Icc (8 * τ) (16 * τ), ENNReal.ofReal ((16 : ℝ) ^ (-(d : ℝ) / 2) * w * E) ≤
      ENNReal.ofReal (heatKernel d s z) := by
    intro s hs
    apply ENNReal.ofReal_le_ofReal
    unfold heatKernel
    have hs0 : 0 < s := by linarith [hs.1]
    gcongr ?_ * ?_
    · rw [hw, ← Real.mul_rpow (by norm_num) (by positivity)]
      exact Real.rpow_le_rpow_of_nonpos (by positivity) (by nlinarith [hs.2, Real.pi_pos])
        (by have : (0 : ℝ) ≤ d := Nat.cast_nonneg d; linarith)
    · apply Real.exp_le_exp.2
      rw [neg_div, neg_div, neg_le_neg_iff]
      exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith [hs.1])
  have hsub : Icc (8 * τ) (16 * τ) ⊆ Ioc 0 (16 * τ) := fun s hs => ⟨by linarith [hs.1], hs.2⟩
  calc ENNReal.ofReal (τ * w * E) =
      ENNReal.ofReal (16 ^ ((d : ℝ) / 2) / 8) * (ENNReal.ofReal ((16 : ℝ) ^ (-(d : ℝ) / 2) * w * E) *
        volume (Icc (8 * τ) (16 * τ))) := by
        rw [Real.volume_Icc, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        linear_combination (-(τ * w * E)) * h16
    _ = ENNReal.ofReal (16 ^ ((d : ℝ) / 2) / 8) *
        ∫⁻ s in Icc (8 * τ) (16 * τ), ENNReal.ofReal ((16 : ℝ) ^ (-(d : ℝ) / 2) * w * E) := by
        rw [setLIntegral_const]
    _ ≤ ENNReal.ofReal (16 ^ ((d : ℝ) / 2) / 8) *
        ∫⁻ s in Icc (8 * τ) (16 * τ), ENNReal.ofReal (heatKernel d s z) :=
        mul_le_mul' le_rfl (setLIntegral_mono' measurableSet_Icc hpt)
    _ ≤ _ := mul_le_mul' le_rfl (lintegral_mono_set hsub)

/-- **Subgoal** (Lemma A.2 proof, lower bound near the origin, integration over the time window `[|z|², 2|z|²]`):
for `0 < |z|`, `2|z|² ≤ 16τ`: `|z|^{2-d} ≤ (4π)^{d/2} e^{1/2} ∫_0^{16τ} p_s(z) ds`. -/
theorem lower_near {τ : ℝ} {z : Rd d} (hz : 0 < ‖z‖) (hzτ : 2 * ‖z‖ ^ 2 ≤ 16 * τ) :
    ENNReal.ofReal (‖z‖ ^ (2 - (d : ℝ))) ≤ ENNReal.ofReal ((4 * Real.pi) ^ ((d : ℝ) / 2) * Real.exp (1 / 2)) *
      ∫⁻ s in Ioc 0 (16 * τ), ENNReal.ofReal (heatKernel d s z) := by
  set r := ‖z‖ with hr
  have hr2 : 0 < r ^ 2 := by positivity
  set L := r ^ 2 * (4 * Real.pi * r ^ 2) ^ (-(d : ℝ) / 2) * Real.exp (-1 / 2) with hL
  have hpt : ∀ s ∈ Icc (r ^ 2) (2 * r ^ 2), ENNReal.ofReal ((4 * Real.pi * r ^ 2) ^ (-(d : ℝ) / 2) *
      Real.exp (-1 / 2)) ≤ ENNReal.ofReal (heatKernel d s z) := by
    intro s hs
    apply ENNReal.ofReal_le_ofReal
    unfold heatKernel
    have hs0 : 0 < s := by linarith [hs.1]
    gcongr ?_ * ?_
    · exact Real.rpow_le_rpow_of_nonpos (by positivity) (by nlinarith [hs.2, Real.pi_pos])
        (by have : (0 : ℝ) ≤ d := Nat.cast_nonneg d; linarith)
    · apply Real.exp_le_exp.2
      have h1 : r ^ 2 / (2 * s) ≤ 1 / 2 := by
        rw [div_le_iff₀ (by positivity)]; nlinarith [hs.1]
      have h2 : -r ^ 2 / (2 * s) = -(r ^ 2 / (2 * s)) := neg_div _ _
      show (-1 / 2 : ℝ) ≤ -r ^ 2 / (2 * s)
      linarith
  have hsub : Icc (r ^ 2) (2 * r ^ 2) ⊆ Ioc 0 (16 * τ) := fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hI : ENNReal.ofReal L ≤ ∫⁻ s in Ioc 0 (16 * τ), ENNReal.ofReal (heatKernel d s z) := by
    calc ENNReal.ofReal L = ∫⁻ s in Icc (r ^ 2) (2 * r ^ 2),
          ENNReal.ofReal ((4 * Real.pi * r ^ 2) ^ (-(d : ℝ) / 2) * Real.exp (-1 / 2)) := by
          rw [setLIntegral_const, Real.volume_Icc, ← ENNReal.ofReal_mul (by positivity), hL]
          congr 1; ring
      _ ≤ ∫⁻ s in Icc (r ^ 2) (2 * r ^ 2), ENNReal.ofReal (heatKernel d s z) :=
          setLIntegral_mono' measurableSet_Icc hpt
      _ ≤ _ := lintegral_mono_set hsub
  have hid : r ^ (2 - (d : ℝ)) = (4 * Real.pi) ^ ((d : ℝ) / 2) * Real.exp (1 / 2) * L := by
    have e1 : (4 * Real.pi * r ^ 2) ^ (-(d : ℝ) / 2) =
        (4 * Real.pi) ^ (-(d : ℝ) / 2) * (r ^ 2) ^ (-(d : ℝ) / 2) := Real.mul_rpow (by positivity) hr2.le
    have e2 : (r ^ 2) ^ (-(d : ℝ) / 2) = r ^ (-(d : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hz.le]; congr 1; push_cast; ring
    have e3 : r ^ (2 - (d : ℝ)) = r ^ 2 * r ^ (-(d : ℝ)) := by
      rw [sub_eq_add_neg, Real.rpow_add hz, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have e4 : (4 * Real.pi) ^ ((d : ℝ) / 2) * (4 * Real.pi) ^ (-(d : ℝ) / 2) = 1 := by
      rw [← Real.rpow_add (by positivity), show (d : ℝ) / 2 + -(d : ℝ) / 2 = 0 by ring, Real.rpow_zero]
    have e5 : Real.exp (1 / 2) * Real.exp (-1 / 2) = 1 := by rw [← Real.exp_add]; norm_num
    rw [hL, e1, e2, e3]
    calc r ^ 2 * r ^ (-(d : ℝ)) = r ^ 2 * r ^ (-(d : ℝ)) * ((4 * Real.pi) ^ ((d : ℝ) / 2) *
          (4 * Real.pi) ^ (-(d : ℝ) / 2)) * (Real.exp (1 / 2) * Real.exp (-1 / 2)) := by
          rw [e4, e5]; ring
      _ = _ := by ring
  rw [hid, ENNReal.ofReal_mul (by positivity)]
  gcongr

/-- **Subgoal** (Lemma A.2): transferring a lower bound through a constant factor. -/
theorem aux_mul {k m Y : ℝ} {I : ℝ≥0∞} (hk : 0 ≤ k) (hY : ENNReal.ofReal Y ≤ ENNReal.ofReal m * I) :
    ENNReal.ofReal (k * Y) ≤ ENNReal.ofReal (k * m) * I := by
  rw [ENNReal.ofReal_mul hk, ENNReal.ofReal_mul hk, mul_assoc]
  exact mul_le_mul' le_rfl hY

/-- **Subgoal** (Lemma A.2): `(2πτ)^{-d/2} (8πτ)^{d/2} = 4^{d/2}`. -/
theorem w4 {τ : ℝ} (hτ : 0 < τ) :
    (2 * Real.pi * τ) ^ (-(d : ℝ) / 2) * (8 * Real.pi * τ) ^ ((d : ℝ) / 2) = 4 ^ ((d : ℝ) / 2) := by
  rw [show 8 * Real.pi * τ = 4 * (2 * Real.pi * τ) by ring,
    Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 4) (by positivity : (0 : ℝ) ≤ 2 * Real.pi * τ), neg_div,
    Real.rpow_neg (by positivity : (0 : ℝ) ≤ 2 * Real.pi * τ)]
  have : 0 < (2 * Real.pi * τ) ^ ((d : ℝ) / 2) := by positivity
  rw [mul_comm, mul_assoc, mul_inv_cancel₀ this.ne', mul_one]

/-- **Subgoal** (Lemma A.2): the far lower bound with the weaker exponent `e^{-|z|²/(8τ)}`. -/
theorem lower_far' {τ : ℝ} (hτ : 0 < τ) (z : Rd d) :
    ENNReal.ofReal (τ * (2 * Real.pi * τ) ^ (-(d : ℝ) / 2) * Real.exp (-‖z‖ ^ 2 / (8 * τ))) ≤
      ENNReal.ofReal (16 ^ ((d : ℝ) / 2) / 8) *
        ∫⁻ s in Ioc 0 (16 * τ), ENNReal.ofReal (heatKernel d s z) := by
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) (lower_far hτ z)
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
  rw [neg_div, neg_div, neg_le_neg_iff]
  exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)

/-- **Subgoal** (Lemma A.2, `d ≥ 2`): `|z|^{2-d} e^{-|z|²/(8τ)} ≤ M ∫_0^{16τ} p_s(z) ds`. -/
theorem lower_rpow (hd : 2 ≤ d) {τ : ℝ} (hτ : 0 < τ) {z : Rd d} (hz : 0 < ‖z‖) :
    ENNReal.ofReal (‖z‖ ^ (2 - (d : ℝ)) * Real.exp (-‖z‖ ^ 2 / (8 * τ))) ≤
      ENNReal.ofReal ((4 * Real.pi) ^ ((d : ℝ) / 2) * Real.exp (1 / 2) +
        (4 / Real.pi) ^ (-(d : ℝ) / 2) * 16 ^ ((d : ℝ) / 2)) *
        ∫⁻ s in Ioc 0 (16 * τ), ENNReal.ofReal (heatKernel d s z) := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hE0 : 0 ≤ Real.exp (-‖z‖ ^ 2 / (8 * τ)) := (Real.exp_pos _).le
  by_cases hn : 2 * ‖z‖ ^ 2 ≤ 16 * τ
  · have hE1 : Real.exp (-‖z‖ ^ 2 / (8 * τ)) ≤ 1 :=
      Real.exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg (by nlinarith) (by positivity))
    calc ENNReal.ofReal (‖z‖ ^ (2 - (d : ℝ)) * Real.exp (-‖z‖ ^ 2 / (8 * τ)))
        ≤ ENNReal.ofReal (‖z‖ ^ (2 - (d : ℝ))) :=
          ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right (by positivity) hE1)
      _ ≤ _ := lower_near hz hn
      _ ≤ _ := mul_le_mul' (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right (by positivity))) le_rfl
  · push Not at hn
    have e1 : ‖z‖ ^ (2 - (d : ℝ)) = (‖z‖ ^ 2) ^ ((2 - (d : ℝ)) / 2) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]; congr 1; push_cast; ring
    have e2 : (8 * τ) ^ ((2 - (d : ℝ)) / 2) =
        8 * τ * ((4 / Real.pi) ^ (-(d : ℝ) / 2) * (2 * Real.pi * τ) ^ (-(d : ℝ) / 2)) := by
      rw [show ((2 : ℝ) - d) / 2 = 1 + (-(d : ℝ) / 2) by ring, Real.rpow_add (by positivity),
        Real.rpow_one, ← Real.mul_rpow (by positivity) (by positivity)]
      congr 2
      rw [div_mul_eq_mul_div, eq_div_iff Real.pi_ne_zero]; ring
    have h1 : ‖z‖ ^ (2 - (d : ℝ)) ≤
        8 * τ * ((4 / Real.pi) ^ (-(d : ℝ) / 2) * (2 * Real.pi * τ) ^ (-(d : ℝ) / 2)) := by
      rw [e1, ← e2]
      exact Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
    have h2 : Real.exp (-‖z‖ ^ 2 / (8 * τ)) ≤ Real.exp (-‖z‖ ^ 2 / (16 * τ)) := by
      apply Real.exp_le_exp.2
      rw [neg_div, neg_div, neg_le_neg_iff]
      exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)
    have hk : 0 ≤ 8 * (4 / Real.pi) ^ (-(d : ℝ) / 2) := by positivity
    calc ENNReal.ofReal (‖z‖ ^ (2 - (d : ℝ)) * Real.exp (-‖z‖ ^ 2 / (8 * τ)))
        ≤ ENNReal.ofReal (8 * (4 / Real.pi) ^ (-(d : ℝ) / 2) *
            (τ * (2 * Real.pi * τ) ^ (-(d : ℝ) / 2) * Real.exp (-‖z‖ ^ 2 / (16 * τ)))) := by
          apply ENNReal.ofReal_le_ofReal
          calc _ ≤ 8 * τ * ((4 / Real.pi) ^ (-(d : ℝ) / 2) * (2 * Real.pi * τ) ^ (-(d : ℝ) / 2)) *
                Real.exp (-‖z‖ ^ 2 / (16 * τ)) := mul_le_mul h1 h2 hE0 (by positivity)
            _ = _ := by ring
      _ ≤ ENNReal.ofReal (8 * (4 / Real.pi) ^ (-(d : ℝ) / 2) * (16 ^ ((d : ℝ) / 2) / 8)) *
            ∫⁻ s in Ioc 0 (16 * τ), ENNReal.ofReal (heatKernel d s z) := aux_mul hk (lower_far hτ z)
      _ ≤ _ := by
          refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
          have : 0 ≤ (4 * Real.pi) ^ ((d : ℝ) / 2) * Real.exp (1 / 2) := by positivity
          linarith

/-- **Subgoal** (Lemma A.2): a measurable majorant of `|u|^{2(a-1)} L_{0,u}(z)`. -/
def majorant (a : ℝ) (z : Rd d) (u : Rd d) : ℝ :=
  {u : Rd d | ‖z‖ ≤ ‖u‖}.indicator (fun u => ‖u‖ ^ (2 * (a - 1)) * (occupationConstant d *
    (‖z‖ ^ (2 - (d : ℝ)) + ‖z - u‖ ^ (2 - (d : ℝ))))) u

/-- **Subgoal** (Lemma A.2): `|u|^{2(a-1)} L_{0,u}(z)` is bounded by the majorant. -/
theorem le_majorant (a : ℝ) (u z : Rd d) : ‖u‖ ^ (2 * (a - 1)) * piece 0 u z ≤ majorant a z u := by
  have h := piece_zero_le u z
  have hc := occupationConstant_nonneg d
  unfold majorant
  split_ifs at h with hcnd
  · rw [indicator_of_mem (show u ∈ {u : Rd d | ‖z‖ ≤ ‖u‖} from hcnd.1)]
    exact mul_le_mul_of_nonneg_left h (by positivity)
  · have h0 : piece 0 u z = 0 := le_antisymm h (piece_nonneg _ _ _)
    rw [h0, mul_zero]
    exact indicator_nonneg (fun u _ => mul_nonneg (by positivity)
      (mul_nonneg hc (add_nonneg (by positivity) (by positivity)))) u

/-- **Subgoal** (Lemma A.2): the majorant is measurable. -/
theorem measurable_majorant (a : ℝ) (z : Rd d) : Measurable (majorant a z) := by
  unfold majorant
  exact Measurable.indicator (by fun_prop) (measurableSet_le measurable_const measurable_norm)

/-- **Subgoal** (Lemma A.2): pointwise Gaussian bound for `p_τ(u)` times the majorant. -/
theorem heat_majorant_le {a : ℝ} (ha1 : 1 ≤ a) (ha2 : a ≤ 2) {τ : ℝ} (hτ : 0 < τ) (z u : Rd d) :
    heatKernel d τ u * majorant a z u ≤ occupationConstant d * (32 * τ ^ (a - 1) *
      (2 * Real.pi * τ) ^ (-(d : ℝ) / 2) * Real.exp (-‖z‖ ^ 2 / (8 * τ))) *
      ((‖z‖ ^ (2 - (d : ℝ)) + ‖z - u‖ ^ (2 - (d : ℝ))) * Real.exp (-‖u‖ ^ 2 / (8 * τ))) := by
  have hc := occupationConstant_nonneg d
  unfold majorant
  by_cases hcz : ‖z‖ ≤ ‖u‖
  · rw [indicator_of_mem (show u ∈ {u : Rd d | ‖z‖ ≤ ‖u‖} from hcz)]
    have key := rpow_mul_heatKernel_le (d := d) hτ (β := a - 1) (by linarith) (by linarith)
      (norm_nonneg z) hcz
    have hA : 0 ≤ ‖z‖ ^ (2 - (d : ℝ)) + ‖z - u‖ ^ (2 - (d : ℝ)) := by positivity
    calc heatKernel d τ u * (‖u‖ ^ (2 * (a - 1)) * (occupationConstant d *
          (‖z‖ ^ (2 - (d : ℝ)) + ‖z - u‖ ^ (2 - (d : ℝ)))))
        = occupationConstant d * (‖z‖ ^ (2 - (d : ℝ)) + ‖z - u‖ ^ (2 - (d : ℝ))) *
            (‖u‖ ^ (2 * (a - 1)) * heatKernel d τ u) := by ring
      _ ≤ occupationConstant d * (‖z‖ ^ (2 - (d : ℝ)) + ‖z - u‖ ^ (2 - (d : ℝ))) *
            (32 * τ ^ (a - 1) * (2 * Real.pi * τ) ^ (-(d : ℝ) / 2) *
              Real.exp (-‖z‖ ^ 2 / (8 * τ)) * Real.exp (-‖u‖ ^ 2 / (8 * τ))) :=
          mul_le_mul_of_nonneg_left key (mul_nonneg hc hA)
      _ = _ := by ring
  · rw [indicator_of_notMem (show u ∉ {u : Rd d | ‖z‖ ≤ ‖u‖} from hcz), mul_zero]
    exact mul_nonneg (mul_nonneg hc (by positivity)) (by positivity)

/-- **Subgoal** (Lemma A.2, `d ≥ 2`): the deterministic Gaussian estimate. -/
theorem det_two (hd : 2 ≤ d) {a : ℝ} (ha1 : 1 ≤ a) (ha2 : a ≤ 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ τ : ℝ, 0 < τ → ∀ z : Rd d, 0 < ‖z‖ →
      ∫⁻ u, ENNReal.ofReal (heatKernel d τ u) * ENNReal.ofReal (majorant a z u) ≤
        ENNReal.ofReal (C * τ ^ (a - 1)) *
          ∫⁻ s in Ioc 0 (16 * τ), ENNReal.ofReal (heatKernel d s z) := by
  have hc := occupationConstant_nonneg d
  set Kb := ∫ v in Metric.ball (0 : Rd d) 1, ‖v‖ ^ (2 - (d : ℝ)) with hKbdef
  have hKb : 0 ≤ Kb := setIntegral_nonneg measurableSet_ball fun v _ => by positivity
  set M2 := (4 * Real.pi) ^ ((d : ℝ) / 2) * Real.exp (1 / 2) +
    (4 / Real.pi) ^ (-(d : ℝ) / 2) * 16 ^ ((d : ℝ) / 2) with hM2def
  have hM2 : 0 ≤ M2 := by positivity
  set k1 := occupationConstant d * 32 * 4 ^ ((d : ℝ) / 2) with hk1def
  set k2 := occupationConstant d * 32 * (Kb + (8 * Real.pi) ^ ((d : ℝ) / 2)) with hk2def
  have hk1 : 0 ≤ k1 := mul_nonneg (mul_nonneg hc (by norm_num)) (by positivity)
  have hk2 : 0 ≤ k2 := mul_nonneg (mul_nonneg hc (by norm_num)) (by positivity)
  have hm : 0 ≤ (16 : ℝ) ^ ((d : ℝ) / 2) / 8 := by positivity
  refine ⟨k1 * M2 + k2 * (16 ^ ((d : ℝ) / 2) / 8),
    add_nonneg (mul_nonneg hk1 hM2) (mul_nonneg hk2 hm), fun τ hτ z hz => ?_⟩
  set w := (2 * Real.pi * τ) ^ (-(d : ℝ) / 2) with hw
  set E := Real.exp (-‖z‖ ^ 2 / (8 * τ)) with hE
  set K1 := occupationConstant d * (32 * τ ^ (a - 1) * w * E) with hK1def
  have hK1 : 0 ≤ K1 := mul_nonneg hc (by positivity)
  have hpt : ∀ u, ENNReal.ofReal (heatKernel d τ u) * ENNReal.ofReal (majorant a z u) ≤
      ENNReal.ofReal K1 * (ENNReal.ofReal (‖z‖ ^ (2 - (d : ℝ))) *
          ENNReal.ofReal (Real.exp (-‖u‖ ^ 2 / (8 * τ))) +
        ENNReal.ofReal (‖z - u‖ ^ (2 - (d : ℝ))) * ENNReal.ofReal (Real.exp (-‖u‖ ^ 2 / (8 * τ)))) := by
    intro u
    rw [← ENNReal.ofReal_mul (by unfold heatKernel; positivity)]
    refine (ENNReal.ofReal_le_ofReal (heat_majorant_le ha1 ha2 hτ z u)).trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul hK1]
    congr 1; ring
  have hmeas : Measurable fun u : Rd d => ENNReal.ofReal (‖z‖ ^ (2 - (d : ℝ))) *
      ENNReal.ofReal (Real.exp (-‖u‖ ^ 2 / (8 * τ))) :=
    measurable_const.mul (by fun_prop : Measurable fun u : Rd d =>
      Real.exp (-‖u‖ ^ 2 / (8 * τ))).ennreal_ofReal
  have hint : ∫⁻ u, ENNReal.ofReal (heatKernel d τ u) * ENNReal.ofReal (majorant a z u) ≤
      ENNReal.ofReal K1 * (ENNReal.ofReal (‖z‖ ^ (2 - (d : ℝ))) *
          ENNReal.ofReal ((8 * Real.pi * τ) ^ ((d : ℝ) / 2)) +
        ENNReal.ofReal (τ * (Kb + (8 * Real.pi) ^ ((d : ℝ) / 2)))) := by
    refine (lintegral_mono hpt).trans ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left hmeas,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_exp_neg hτ]
    exact mul_le_mul' le_rfl (add_le_add le_rfl (lintegral_rpow_mul_exp_le hd hτ z))
  have hw4 : w * (8 * Real.pi * τ) ^ ((d : ℝ) / 2) = 4 ^ ((d : ℝ) / 2) := w4 hτ
  have hsplit : ENNReal.ofReal K1 * (ENNReal.ofReal (‖z‖ ^ (2 - (d : ℝ))) *
          ENNReal.ofReal ((8 * Real.pi * τ) ^ ((d : ℝ) / 2)) +
        ENNReal.ofReal (τ * (Kb + (8 * Real.pi) ^ ((d : ℝ) / 2)))) =
      ENNReal.ofReal ((τ ^ (a - 1) * k1) * (‖z‖ ^ (2 - (d : ℝ)) * E)) +
        ENNReal.ofReal ((τ ^ (a - 1) * k2) * (τ * w * E)) := by
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_mul hK1,
      ← ENNReal.ofReal_add (mul_nonneg (mul_nonneg (by positivity) hk1) (by positivity))
        (mul_nonneg (mul_nonneg (by positivity) hk2) (by positivity))]
    congr 1
    rw [hK1def, hk1def, hk2def]
    linear_combination (occupationConstant d * 32 * τ ^ (a - 1) * E * ‖z‖ ^ (2 - (d : ℝ))) * hw4
  calc _ ≤ _ := hint
    _ = _ := hsplit
    _ ≤ ENNReal.ofReal ((τ ^ (a - 1) * k1) * M2) *
          (∫⁻ s in Ioc 0 (16 * τ), ENNReal.ofReal (heatKernel d s z)) +
        ENNReal.ofReal ((τ ^ (a - 1) * k2) * (16 ^ ((d : ℝ) / 2) / 8)) *
          (∫⁻ s in Ioc 0 (16 * τ), ENNReal.ofReal (heatKernel d s z)) :=
        add_le_add (aux_mul (mul_nonneg (Real.rpow_nonneg hτ.le _) hk1) (lower_rpow hd hτ hz))
          (aux_mul (mul_nonneg (Real.rpow_nonneg hτ.le _) hk2) (lower_far' hτ z))
    _ = _ := by
        rw [← add_mul, ← ENNReal.ofReal_add (mul_nonneg (mul_nonneg (by positivity) hk1) hM2)
          (mul_nonneg (mul_nonneg (by positivity) hk2) hm)]
        congr 2; ring

/-- **Subgoal** (Lemma A.2, `d = 1`): pointwise Gaussian bound, with the support bound
`|z| + |z - u| ≤ 3|u|` absorbed into the polynomial weight. -/
theorem heat_majorant_le_one {a : ℝ} (ha1 : 1 ≤ a) (ha2 : a ≤ 2) {τ : ℝ} (hτ : 0 < τ) (z u : Rd 1) :
    heatKernel 1 τ u * majorant a z u ≤ 3 * occupationConstant 1 * (32 * τ ^ (a - 1 / 2) *
      (2 * Real.pi * τ) ^ (-((1 : ℕ) : ℝ) / 2) * Real.exp (-‖z‖ ^ 2 / (8 * τ))) *
      Real.exp (-‖u‖ ^ 2 / (8 * τ)) := by
  have hc := occupationConstant_nonneg 1
  unfold majorant
  by_cases hcz : ‖z‖ ≤ ‖u‖
  · rw [indicator_of_mem (show u ∈ {u : Rd 1 | ‖z‖ ≤ ‖u‖} from hcz)]
    have key := rpow_mul_heatKernel_le (d := 1) hτ (β := a - 1 / 2) (by linarith) (by linarith)
      (norm_nonneg z) hcz
    have h21 : (2 - ((1 : ℕ) : ℝ)) = 1 := by norm_num
    rw [h21, Real.rpow_one, Real.rpow_one]
    have hA : ‖z‖ + ‖z - u‖ ≤ 3 * ‖u‖ := by have := norm_sub_le z u; linarith
    have hpow : ‖u‖ ^ (2 * (a - 1)) * ‖u‖ = ‖u‖ ^ (2 * (a - 1 / 2)) := by
      rw [← Real.rpow_add_one' (norm_nonneg u) (by linarith)]; congr 1; ring
    have hheat : 0 ≤ heatKernel 1 τ u := by unfold heatKernel; positivity
    calc heatKernel 1 τ u * (‖u‖ ^ (2 * (a - 1)) * (occupationConstant 1 * (‖z‖ + ‖z - u‖)))
        ≤ heatKernel 1 τ u * (‖u‖ ^ (2 * (a - 1)) * (occupationConstant 1 * (3 * ‖u‖))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hA hc) (by positivity)) hheat
      _ = 3 * occupationConstant 1 * (‖u‖ ^ (2 * (a - 1 / 2)) * heatKernel 1 τ u) := by
          rw [← hpow]; ring
      _ ≤ 3 * occupationConstant 1 * (32 * τ ^ (a - 1 / 2) * (2 * Real.pi * τ) ^ (-((1 : ℕ) : ℝ) / 2) *
            Real.exp (-‖z‖ ^ 2 / (8 * τ)) * Real.exp (-‖u‖ ^ 2 / (8 * τ))) :=
          mul_le_mul_of_nonneg_left key (mul_nonneg (by norm_num) hc)
      _ = _ := by ring
  · rw [indicator_of_notMem (show u ∉ {u : Rd 1 | ‖z‖ ≤ ‖u‖} from hcz), mul_zero]
    exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hc) (by positivity)) (by positivity)

/-- **Subgoal** (Lemma A.2, `d = 1`): the deterministic Gaussian estimate. -/
theorem det_one {a : ℝ} (ha1 : 1 ≤ a) (ha2 : a ≤ 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ τ : ℝ, 0 < τ → ∀ z : Rd 1,
      ∫⁻ u, ENNReal.ofReal (heatKernel 1 τ u) * ENNReal.ofReal (majorant a z u) ≤
        ENNReal.ofReal (C * τ ^ (a - 1)) *
          ∫⁻ s in Ioc 0 (16 * τ), ENNReal.ofReal (heatKernel 1 s z) := by
  have hc := occupationConstant_nonneg 1
  set k := 3 * occupationConstant 1 * 32 * 2 * (2 * Real.pi) ^ (1 / 2 : ℝ) with hkdef
  have hk : 0 ≤ k := mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hc)
    (by norm_num)) (by norm_num)) (by positivity)
  set m := (16 : ℝ) ^ (((1 : ℕ) : ℝ) / 2) / 8 with hmdef
  have hm : 0 ≤ m := by positivity
  refine ⟨k * m, mul_nonneg hk hm, fun τ hτ z => ?_⟩
  set w := (2 * Real.pi * τ) ^ (-((1 : ℕ) : ℝ) / 2) with hw
  set E := Real.exp (-‖z‖ ^ 2 / (8 * τ)) with hE
  set K := 3 * occupationConstant 1 * (32 * τ ^ (a - 1 / 2) * w * E) with hKdef
  have hK : 0 ≤ K := mul_nonneg (mul_nonneg (by norm_num) hc) (by positivity)
  have hpt : ∀ u, ENNReal.ofReal (heatKernel 1 τ u) * ENNReal.ofReal (majorant a z u) ≤
      ENNReal.ofReal K * ENNReal.ofReal (Real.exp (-‖u‖ ^ 2 / (8 * τ))) := by
    intro u
    rw [← ENNReal.ofReal_mul (by unfold heatKernel; positivity), ← ENNReal.ofReal_mul hK]
    exact ENNReal.ofReal_le_ofReal (heat_majorant_le_one ha1 ha2 hτ z u)
  have hint : ∫⁻ u, ENNReal.ofReal (heatKernel 1 τ u) * ENNReal.ofReal (majorant a z u) ≤
      ENNReal.ofReal K * ENNReal.ofReal ((8 * Real.pi * τ) ^ (((1 : ℕ) : ℝ) / 2)) := by
    refine (lintegral_mono hpt).trans_eq ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_exp_neg hτ]
  have hw4 : w * (8 * Real.pi * τ) ^ (((1 : ℕ) : ℝ) / 2) = 4 ^ (((1 : ℕ) : ℝ) / 2) := w4 hτ
  have h4 : (4 : ℝ) ^ (((1 : ℕ) : ℝ) / 2) = 2 := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
  have h1 : τ ^ (a - 1 / 2) = τ ^ (a - 1) * τ ^ (1 : ℝ) * τ ^ (-1 / 2 : ℝ) := by
    rw [← Real.rpow_add hτ, ← Real.rpow_add hτ]; congr 1; ring
  have h2 : w = (2 * Real.pi) ^ (-1 / 2 : ℝ) * τ ^ (-1 / 2 : ℝ) := by
    rw [hw, Nat.cast_one]; exact Real.mul_rpow (by positivity) hτ.le
  have h3 : (2 * Real.pi) ^ (1 / 2 : ℝ) * (2 * Real.pi) ^ (-1 / 2 : ℝ) = 1 := by
    rw [← Real.rpow_add (by positivity)]; norm_num
  have hid : K * (8 * Real.pi * τ) ^ (((1 : ℕ) : ℝ) / 2) = (τ ^ (a - 1) * k) * (τ * w * E) := by
    calc K * (8 * Real.pi * τ) ^ (((1 : ℕ) : ℝ) / 2)
        = 3 * occupationConstant 1 * 32 * τ ^ (a - 1 / 2) * E *
            (w * (8 * Real.pi * τ) ^ (((1 : ℕ) : ℝ) / 2)) := by rw [hKdef]; ring
      _ = 3 * occupationConstant 1 * 32 * τ ^ (a - 1 / 2) * E * 2 := by rw [hw4, h4]
      _ = _ := by
          rw [h1, hkdef, h2, Real.rpow_one]
          linear_combination (-(3 * occupationConstant 1 * 32 * τ ^ (a - 1) * τ *
            τ ^ (-1 / 2 : ℝ) * E * 2)) * h3
  calc _ ≤ _ := hint
    _ = ENNReal.ofReal ((τ ^ (a - 1) * k) * (τ * w * E)) := by
        rw [← ENNReal.ofReal_mul hK, hid]
    _ ≤ ENNReal.ofReal ((τ ^ (a - 1) * k) * m) *
          ∫⁻ s in Ioc 0 (16 * τ), ENNReal.ofReal (heatKernel 1 s z) :=
        aux_mul (mul_nonneg (Real.rpow_nonneg hτ.le _) hk) (lower_far' hτ z)
    _ = _ := by congr 2; ring

end lemma_A_2

open lemma_A_2 discreteOccupationDensity

universe u

/-- **Lemma A.2** (v3, eq. (34)). Let `1 ≤ a ≤ 2`. There is a constant `C > 0` depending only on
`a` and `d` such that for every `τ > 0` and every `R_τ ~ N(0, τ I_d)` (law with density `p_τ`),
every `c ≥ 16` and almost every `z`,
`E[|R_τ|^{2(a-1)} L_{0,R_τ}(z)] ≤ C τ^{a-1} ∫_0^{cτ} p_s(z) ds`. -/
theorem lemma_A_2 {d : ℕ} {a : ℝ} (ha1 : 1 ≤ a) (ha2 : a ≤ 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) (τ : ℝ), 0 < τ →
      ∀ R : Ω → Rd d, HasLaw R (volume.withDensity fun x => ENNReal.ofReal (heatKernel d τ x)) P →
      ∀ c : ℝ, 16 ≤ c → ∀ᵐ z ∂(volume : Measure (Rd d)),
        ∫⁻ ω, ENNReal.ofReal (‖R ω‖ ^ (2 * (a - 1)) * piece 0 (R ω) z) ∂P ≤
          ENNReal.ofReal (C * τ ^ (a - 1)) *
            ∫⁻ s in Ioc 0 (c * τ), ENNReal.ofReal (heatKernel d s z) := by
  obtain ⟨C, hC, hdet⟩ : ∃ C : ℝ, 0 ≤ C ∧ ∀ τ : ℝ, 0 < τ → ∀ z : Rd d, z ≠ 0 →
      ∫⁻ u, ENNReal.ofReal (heatKernel d τ u) * ENNReal.ofReal (majorant a z u) ≤
        ENNReal.ofReal (C * τ ^ (a - 1)) *
          ∫⁻ s in Ioc 0 (16 * τ), ENNReal.ofReal (heatKernel d s z) := by
    rcases Nat.lt_or_ge d 2 with hd | hd
    · interval_cases d
      · exact ⟨0, le_rfl, fun τ _ z hz => absurd (by ext i; exact i.elim0) hz⟩
      · obtain ⟨C, hC, h⟩ := det_one ha1 ha2
        exact ⟨C, hC, fun τ hτ z _ => h τ hτ z⟩
    · obtain ⟨C, hC, h⟩ := det_two hd ha1 ha2
      exact ⟨C, hC, fun τ hτ z hz => h τ hτ z (norm_pos_iff.2 hz)⟩
  refine ⟨C + 1, by linarith, fun Ω _ P τ hτ R hR c hc => ?_⟩
  rcases Nat.eq_zero_or_pos d with h0 | hpos
  · subst h0
    refine Eventually.of_forall fun z => ?_
    have hp : ∀ ω, piece 0 (R ω) z = 0 := fun ω => by
      rw [show R ω = 0 by ext i; exact i.elim0]; unfold piece; simp
    simp [hp]
  have : Nontrivial (Rd d) := Module.nontrivial_of_finrank_pos (R := ℝ)
    (by rw [finrank_euclideanSpace_fin]; exact hpos)
  have hae : ∀ᵐ z ∂(volume : Measure (Rd d)), z ≠ 0 := by
    rw [ae_iff]; simp
  filter_upwards [hae] with z hz
  have hmh : Measurable fun x : Rd d => ENNReal.ofReal (heatKernel d τ x) :=
    (by unfold heatKernel; fun_prop : Measurable fun x : Rd d => heatKernel d τ x).ennreal_ofReal
  have hmm : Measurable fun x : Rd d => ENNReal.ofReal (majorant a z x) :=
    (measurable_majorant a z).ennreal_ofReal
  calc ∫⁻ ω, ENNReal.ofReal (‖R ω‖ ^ (2 * (a - 1)) * piece 0 (R ω) z) ∂P
      ≤ ∫⁻ ω, ENNReal.ofReal (majorant a z (R ω)) ∂P :=
        lintegral_mono fun ω => ENNReal.ofReal_le_ofReal (le_majorant a (R ω) z)
    _ = ∫⁻ u, ENNReal.ofReal (majorant a z u) ∂(volume.withDensity fun x =>
          ENNReal.ofReal (heatKernel d τ x)) := by
        rw [← hR.map_eq, lintegral_map' hmm.aemeasurable hR.aemeasurable]
    _ = ∫⁻ u, ENNReal.ofReal (heatKernel d τ u) * ENNReal.ofReal (majorant a z u) := by
        rw [lintegral_withDensity_eq_lintegral_mul _ hmh hmm]; rfl
    _ ≤ ENNReal.ofReal (C * τ ^ (a - 1)) *
          ∫⁻ s in Ioc 0 (16 * τ), ENNReal.ofReal (heatKernel d s z) := hdet τ hτ z hz
    _ ≤ _ := by
        refine mul_le_mul' (ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hτ.le _)))
          (lintegral_mono_set (Ioc_subset_Ioc le_rfl ?_))
        exact mul_le_mul_of_nonneg_right hc hτ.le

end WeakPathwiseIto
