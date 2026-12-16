/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache-2.0 license as described in file LICENSE.
-/
module

public import Mathlib
public import WeakPathwiseIto.Appendix.LemmaA2
public import WeakPathwiseIto.Appendix.AppendixBGaussian

/-!
# Theorem 5.2 (v3), Appendix B: one-step moment bounds, eq. (36)

For each of the three rewards `Y_i(h)` of eq. (35) of Appendix B (the weighted occupation
integral, `Δt_i h(b_{i+1})` and `|Δ_i B|^2 h(b_{i+1})`), the Gaussian average over the increment is
bounded by `C τ^{a-1} ∫_0^{cτ} P_s(h^a)(y) ds` (eq. (36), with `c = 16`), uniformly in the
starting point `y`. With `lintegral_past_increment` these give the paper's conditional bound
`E_x[Y_i(h)^a | 𝓕_{t_i}] ≤ C (Δt_i)^{a-1} ∫_0^{cΔt_i} P_s(h^a)(b_i) ds`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Set ProbabilityTheory
open scoped ENNReal NNReal
open WeakPathwiseIto.discreteOccupationDensity

namespace WeakPathwiseIto

namespace appendix_B

variable {d : ℕ}

/-- **Subgoal** (Theorem 5.2, Appendix B, eq. (36)): the heat kernel `(s, u) ↦ p_s(u)` is
jointly Borel. -/
theorem measurable_heatKernel_uncurry :
    Measurable fun q : ℝ × Rd d => ENNReal.ofReal (heatKernel d q.1 q.2) := by
  unfold heatKernel
  fun_prop

/-- **Subgoal** (Theorem 5.2, Appendix B, eq. (36)): Tonelli and translation,
`∫ (∫_I p_s(u) ds) g(y + u) du = ∫_I P_s g(y) ds`. -/
theorem lintegral_timeIntegral_heat_translate (I : Set ℝ) {g : Rd d → ℝ≥0∞} (hg : Measurable g)
    (y : Rd d) :
    ∫⁻ u, (∫⁻ s in I, ENNReal.ofReal (heatKernel d s u)) * g (y + u) =
      ∫⁻ s in I, brownianHitting.heatSemigroup d s g y := by
  have hm : Measurable fun q : ℝ × Rd d => ENNReal.ofReal (heatKernel d q.1 q.2) * g (y + q.2) :=
    measurable_heatKernel_uncurry.mul (hg.comp (measurable_const.add measurable_snd))
  calc ∫⁻ u, (∫⁻ s in I, ENNReal.ofReal (heatKernel d s u)) * g (y + u)
      = ∫⁻ u, ∫⁻ s in I, ENNReal.ofReal (heatKernel d s u) * g (y + u) := by
        refine lintegral_congr fun u => ?_
        exact (lintegral_mul_const _ (measurable_heatKernel_uncurry.comp
          (measurable_id.prodMk measurable_const))).symm
    _ = ∫⁻ s in I, ∫⁻ u, ENNReal.ofReal (heatKernel d s u) * g (y + u) :=
        lintegral_lintegral_swap ((hm.comp measurable_swap).aemeasurable)
    _ = _ := by
        refine lintegral_congr fun s => ?_
        unfold brownianHitting.heatSemigroup
        rw [← lintegral_add_left_eq_self (fun z => ENNReal.ofReal (heatKernel d s (z - y)) * g z) y]
        simp only [add_sub_cancel_left]

/-- **Subgoal** (Theorem 5.2, Appendix B, eq. (36)): `p_s ≥ 0` for `s ≥ 0`. -/
theorem heatKernel_nonneg {s : ℝ} (hs : 0 ≤ s) (u : Rd d) : 0 ≤ heatKernel d s u := by
  unfold heatKernel
  have : 0 ≤ 2 * Real.pi * s := by positivity
  positivity

/-- **Subgoal** (Theorem 5.2, Appendix B, eq. (36), Gaussian weight bound): for `0 ≤ β ≤ 2`,
`|u|^{2β} p_τ(u) ≤ C τ^{β-1} ∫_0^{16τ} p_s(u) ds` with `C = 32 · 16^{d/2} / 8` (the paper's
`|u|^{2a} p_τ ≤ C τ^a p_{2τ}` and `τ p_{2τ} ≤ C ∫_{2τ}^{4τ} p_s ds`, combined). -/
theorem rpow_mul_heatKernel_le_time {τ β : ℝ} (hτ : 0 < τ) (hβ0 : 0 ≤ β) (hβ2 : β ≤ 2)
    (u : Rd d) :
    ENNReal.ofReal (‖u‖ ^ (2 * β) * heatKernel d τ u) ≤
      ENNReal.ofReal (32 * τ ^ (β - 1) * (16 ^ ((d : ℝ) / 2) / 8)) *
        ∫⁻ s in Ioc 0 (16 * τ), ENNReal.ofReal (heatKernel d s u) := by
  have h1 := lemma_A_2.rpow_mul_heatKernel_le (d := d) hτ hβ0 hβ2 le_rfl (norm_nonneg u)
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero, zero_div,
    Real.exp_zero, mul_one] at h1
  have h2 := lemma_A_2.lower_far' hτ u
  have hk : 0 ≤ 32 * τ ^ (β - 1) := by positivity
  have h3 := lemma_A_2.aux_mul hk h2
  refine le_trans (ENNReal.ofReal_le_ofReal (h1.trans (le_of_eq ?_))) h3
  rw [show β = (β - 1) + 1 by ring, Real.rpow_add hτ, Real.rpow_one]
  ring_nf

/-- **Subgoal** (Theorem 5.2, Appendix B, eq. (36) for `Y_i = Δt_i h(b_{i+1})`): for `h ≥ 0`
Borel and `a ≥ 0`, `∫ p_τ(u) (τ h(y + u))^a du ≤ C τ^{a-1} ∫_0^{16τ} P_s(h^a)(y) ds`. -/
theorem lintegral_timeReward_le {τ a : ℝ} (hτ : 0 < τ) (ha : 0 ≤ a) {h : Rd d → ℝ≥0∞}
    (hh : Measurable h) (y : Rd d) :
    ∫⁻ u, ENNReal.ofReal (heatKernel d τ u) * (ENNReal.ofReal τ * h (y + u)) ^ a ≤
      ENNReal.ofReal (32 * τ ^ (a - 1) * (16 ^ ((d : ℝ) / 2) / 8)) *
        ∫⁻ s in Ioc 0 (16 * τ), brownianHitting.heatSemigroup d s (fun z => h z ^ a) y := by
  rw [← lintegral_timeIntegral_heat_translate _ (hh.pow_const a), ← lintegral_const_mul']
  · refine lintegral_mono fun u => ?_
    have hw := rpow_mul_heatKernel_le_time (d := d) hτ le_rfl (by norm_num : (0 : ℝ) ≤ 2) u
    simp only [mul_zero, Real.rpow_zero, one_mul, zero_sub] at hw
    rw [ENNReal.mul_rpow_of_nonneg _ _ ha, ENNReal.ofReal_rpow_of_pos hτ, ← mul_assoc,
      ← mul_assoc, ← ENNReal.ofReal_mul (heatKernel_nonneg hτ.le u)]
    refine mul_le_mul' ?_ le_rfl
    calc ENNReal.ofReal (heatKernel d τ u * τ ^ a)
        = ENNReal.ofReal (τ ^ a) * ENNReal.ofReal (heatKernel d τ u) := by
          rw [← ENNReal.ofReal_mul (by positivity), mul_comm]
      _ ≤ ENNReal.ofReal (τ ^ a) * (ENNReal.ofReal (32 * τ ^ (-1 : ℝ) * (16 ^ ((d : ℝ) / 2) / 8)) *
            ∫⁻ s in Ioc 0 (16 * τ), ENNReal.ofReal (heatKernel d s u)) := mul_le_mul' le_rfl hw
      _ = _ := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
          congr 2
          rw [show a - 1 = a + (-1) by ring, Real.rpow_add hτ]
          ring
  · exact ENNReal.ofReal_ne_top

/-- **Subgoal** (Theorem 5.2, Appendix B, eq. (36) for `Y_i = |Δ_i B|^2 h(b_{i+1})`): for
`h ≥ 0` Borel and `0 ≤ a ≤ 2`,
`∫ p_τ(u) (|u|^2 h(y + u))^a du ≤ C τ^{a-1} ∫_0^{16τ} P_s(h^a)(y) ds`. -/
theorem lintegral_qvReward_le {τ a : ℝ} (hτ : 0 < τ) (ha : 0 ≤ a) (ha2 : a ≤ 2)
    {h : Rd d → ℝ≥0∞} (hh : Measurable h) (y : Rd d) :
    ∫⁻ u, ENNReal.ofReal (heatKernel d τ u) * (ENNReal.ofReal (‖u‖ ^ 2) * h (y + u)) ^ a ≤
      ENNReal.ofReal (32 * τ ^ (a - 1) * (16 ^ ((d : ℝ) / 2) / 8)) *
        ∫⁻ s in Ioc 0 (16 * τ), brownianHitting.heatSemigroup d s (fun z => h z ^ a) y := by
  rw [← lintegral_timeIntegral_heat_translate _ (hh.pow_const a), ← lintegral_const_mul']
  · refine lintegral_mono fun u => ?_
    have hw := rpow_mul_heatKernel_le_time (d := d) hτ ha ha2 u
    rw [ENNReal.mul_rpow_of_nonneg _ _ ha, ENNReal.ofReal_rpow_of_nonneg (by positivity) ha,
      ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (heatKernel_nonneg hτ.le u)]
    refine mul_le_mul' (le_of_eq_of_le ?_ hw) le_rfl
    rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _), mul_comm (heatKernel d τ u)]
    norm_num
  · exact ENNReal.ofReal_ne_top

/-- **Subgoal** (Theorem 5.2, Appendix B, eq. (36)): `𝓛_{a,b}` is Borel. -/
theorem measurable_piece (a b : Rd d) : Measurable (piece a b) := by
  unfold piece
  split_ifs
  · exact measurable_const
  · exact Measurable.indicator (by fun_prop) Metric.isClosed_closedBall.measurableSet

/-- **Subgoal** (Theorem 5.2, Appendix B, eq. (36)): `(u, w) ↦ 𝓛_{0,u}(w)` is jointly Borel. -/
theorem measurable_piece_zero_uncurry :
    Measurable fun q : Rd d × Rd d => piece 0 q.1 q.2 := by
  have h : (fun q : Rd d × Rd d => piece 0 q.1 q.2) = fun q =>
      if (0 : Rd d) = q.1 then 0 else
        {q : Rd d × Rd d | dist q.2 ((2 : ℝ)⁻¹ • q.1) ≤ ‖q.1‖ / 2}.indicator
          (fun q => occupationConstant d * (‖q.2 - 0‖ ^ (2 - (d : ℝ)) +
            ‖q.2 - q.1‖ ^ (2 - (d : ℝ)))) q := by
    funext q
    unfold piece
    split_ifs with hq
    · rfl
    · simp only [Set.indicator, incrementBall, Metric.mem_closedBall, mem_ofPred_eq,
        midpoint_eq_smul_add, invOf_eq_inv, zero_add, dist_zero_left]
  rw [h]
  refine Measurable.ite (measurableSet_eq_fun measurable_const measurable_fst) measurable_const ?_
  exact Measurable.indicator (by fun_prop) (measurableSet_le (by fun_prop) (by fun_prop))

/-- **Subgoal** (Theorem 5.2, Appendix B, eq. (36)): translation invariance
`𝓛_{y, y+u}(y + w) = 𝓛_{0,u}(w)`. -/
theorem piece_add (y u w : Rd d) : piece y (y + u) (y + w) = piece 0 u w := by
  unfold piece
  have h1 : (y = y + u) ↔ ((0 : Rd d) = u) := by
    constructor <;> intro h
    · have := congrArg (· - y) h; simpa using this
    · rw [← h, add_zero]
  by_cases hu : (0 : Rd d) = u
  · simp [hu]
  · rw [ite_eq_right (fun h => hu (h1.1 h)), ite_eq_right hu]
    simp only [Set.indicator, incrementBall, Metric.mem_closedBall, midpoint_eq_smul_add,
      invOf_eq_inv, dist_eq_norm, zero_add, sub_zero, add_sub_cancel_left, zero_sub, norm_neg]
    have e1 : y + w - (2 : ℝ)⁻¹ • (y + (y + u)) = w - (2 : ℝ)⁻¹ • u := by module
    have e2 : y + w - (y + u) = w - u := by abel
    rw [e1, e2, show y - (y + u) = -u by abel, norm_neg]

/-- **Subgoal** (Theorem 5.2, Appendix B, eq. (36), Jensen step): for `a ≥ 1` and `g ≥ 0`,
`(∫ g 𝓛_{x,y})^a ≤ |y - x|^{2(a-1)} ∫ g^a 𝓛_{x,y}`, since `∫ 𝓛_{x,y} = |y - x|^2`. -/
theorem lintegral_mul_piece_rpow_le {a : ℝ} (ha : 1 ≤ a) {g : Rd d → ℝ≥0∞} (hg : Measurable g)
    (x y : Rd d) :
    (∫⁻ z, g z * ENNReal.ofReal (piece x y z)) ^ a ≤
      ENNReal.ofReal (‖y - x‖ ^ (2 * (a - 1))) * ∫⁻ z, g z ^ a * ENNReal.ofReal (piece x y z) := by
  have hw : ∫⁻ z, ENNReal.ofReal (piece x y z) = ENNReal.ofReal (‖y - x‖ ^ 2) := by
    rw [← ofReal_integral_eq_lintegral_ofReal (integrable_piece x y)
      (Eventually.of_forall (piece_nonneg x y)), integral_piece]
  have hwm : Measurable fun z => ENNReal.ofReal (piece x y z) :=
    ENNReal.measurable_ofReal.comp (measurable_piece x y)
  rcases ha.eq_or_lt with rfl | ha1
  · simp
  set q : ℝ := a / (a - 1) with hq
  have hpq : a.HolderConjugate q := Real.HolderConjugate.conjExponent ha1
  have hH := ENNReal.lintegral_mul_le_Lp_mul_Lq volume hpq
    (f := fun z => g z * ENNReal.ofReal (piece x y z) ^ (1 / a))
    (g := fun z => ENNReal.ofReal (piece x y z) ^ (1 / q))
    (hg.mul (hwm.pow_const _)).aemeasurable (hwm.pow_const _).aemeasurable
  have ha0 : 0 < a := by linarith
  have hq0 : 0 < q := hpq.symm.pos
  have e1 : ∀ z, (g z * ENNReal.ofReal (piece x y z) ^ (1 / a)) *
      ENNReal.ofReal (piece x y z) ^ (1 / q) = g z * ENNReal.ofReal (piece x y z) := fun z => by
    have h1 : 1 / a + 1 / q = 1 := by rw [one_div, one_div]; exact hpq.inv_add_inv_eq_one
    rw [mul_assoc, ← ENNReal.rpow_add_of_nonneg _ _ (by positivity) (by positivity), h1,
      ENNReal.rpow_one]
  have e2 : ∀ z, (g z * ENNReal.ofReal (piece x y z) ^ (1 / a)) ^ a =
      g z ^ a * ENNReal.ofReal (piece x y z) := fun z => by
    rw [ENNReal.mul_rpow_of_nonneg _ _ ha0.le, ← ENNReal.rpow_mul,
      one_div_mul_cancel ha0.ne', ENNReal.rpow_one]
  have e3 : ∀ z, (ENNReal.ofReal (piece x y z) ^ (1 / q)) ^ q = ENNReal.ofReal (piece x y z) :=
    fun z => by rw [← ENNReal.rpow_mul, one_div_mul_cancel hq0.ne', ENNReal.rpow_one]
  simp only [Pi.mul_apply, e1, e2, e3, hw] at hH
  calc (∫⁻ z, g z * ENNReal.ofReal (piece x y z)) ^ a
      ≤ ((∫⁻ z, g z ^ a * ENNReal.ofReal (piece x y z)) ^ (1 / a) *
          ENNReal.ofReal (‖y - x‖ ^ 2) ^ (1 / q)) ^ a :=
        ENNReal.rpow_le_rpow hH ha0.le
    _ = _ := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ ha0.le, ← ENNReal.rpow_mul, one_div_mul_cancel ha0.ne',
          ENNReal.rpow_one, ← ENNReal.rpow_mul, mul_comm]
        congr 1
        rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity), ← Real.rpow_natCast,
          ← Real.rpow_mul (norm_nonneg _)]
        congr 2
        rw [hq]
        field_simp
        push_cast
        ring

/-- **Subgoal** (Theorem 5.2, Appendix B, eq. (36) for `Y_i = ∫ h L_B^{n,i}`): for `1 ≤ a ≤ 2`
there is `C > 0` (depending only on `a, d`) such that for every `τ > 0`, Borel `h ≥ 0` and
`y`, `∫ p_τ(u) (∫ h 𝓛_{y,y+u})^a du ≤ C τ^{a-1} ∫_0^{16τ} P_s(h^a)(y) ds`. As in the paper: Jensen
(`lintegral_mul_piece_rpow_le`), then Lemma A.2 for `R_τ ∼ N(0, τ I_d)`. -/
theorem lintegral_occupationReward_le {a : ℝ} (ha1 : 1 ≤ a) (ha2 : a ≤ 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ τ : ℝ, 0 < τ → ∀ h : Rd d → ℝ≥0∞, Measurable h → ∀ y : Rd d,
      ∫⁻ u, ENNReal.ofReal (heatKernel d τ u) *
          (∫⁻ z, h z * ENNReal.ofReal (piece y (y + u) z)) ^ a ≤
        ENNReal.ofReal (C * τ ^ (a - 1)) *
          ∫⁻ s in Ioc 0 (16 * τ), brownianHitting.heatSemigroup d s (fun z => h z ^ a) y := by
  obtain ⟨C, hC, hA2⟩ := lemma_A_2 (d := d) ha1 ha2
  refine ⟨C, hC, fun τ hτ h hh y => ?_⟩
  set μ : Measure (Rd d) := volume.withDensity fun u => ENNReal.ofReal (heatKernel d τ u)
  have hz := hA2 (Rd d) μ τ hτ id ⟨aemeasurable_id, Measure.map_id⟩ 16 le_rfl
  have hha : Measurable fun z => h z ^ a := hh.pow_const a
  have hK : Measurable fun q : Rd d × Rd d =>
      ENNReal.ofReal (heatKernel d τ q.1) *
        (h (y + q.2) ^ a * ENNReal.ofReal (‖q.1‖ ^ (2 * (a - 1)) * piece 0 q.1 q.2)) :=
    ((measurable_heatKernel τ).comp measurable_fst).mul ((hha.comp (measurable_const.add
      measurable_snd)).mul (ENNReal.measurable_ofReal.comp
        (((measurable_norm.comp measurable_fst).pow_const _).mul measurable_piece_zero_uncurry)))
  have htr : ∀ u : Rd d, ∀ g : Rd d → ℝ≥0∞, ∫⁻ z, g z * ENNReal.ofReal (piece y (y + u) z) =
      ∫⁻ w, g (y + w) * ENNReal.ofReal (piece 0 u w) := fun u g => by
    rw [← lintegral_add_left_eq_self (fun z => g z * ENNReal.ofReal (piece y (y + u) z)) y]
    simp only [piece_add]
  calc ∫⁻ u, ENNReal.ofReal (heatKernel d τ u) *
          (∫⁻ z, h z * ENNReal.ofReal (piece y (y + u) z)) ^ a
      ≤ ∫⁻ u, ∫⁻ w, ENNReal.ofReal (heatKernel d τ u) *
          (h (y + w) ^ a * ENNReal.ofReal (‖u‖ ^ (2 * (a - 1)) * piece 0 u w)) := by
        refine lintegral_mono fun u => ?_
        rw [htr, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine mul_le_mul' le_rfl ?_
        refine (lintegral_mul_piece_rpow_le ha1 (hh.comp (measurable_const.add measurable_id)) 0 u).trans
          (le_of_eq ?_)
        rw [sub_zero, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_congr fun w => ?_
        rw [ENNReal.ofReal_mul (by positivity)]
        simp only [Function.comp, Pi.add_apply, id]
        ring
    _ = ∫⁻ w, h (y + w) ^ a *
          ∫⁻ u, ENNReal.ofReal (‖u‖ ^ (2 * (a - 1)) * piece 0 u w) ∂μ := by
        rw [lintegral_lintegral_swap hK.aemeasurable]
        refine lintegral_congr fun w => ?_
        have hm : Measurable fun u : Rd d =>
            ENNReal.ofReal (‖u‖ ^ (2 * (a - 1)) * piece 0 u w) :=
          ENNReal.measurable_ofReal.comp (((measurable_norm).pow_const _).mul
            (measurable_piece_zero_uncurry.comp (measurable_id.prodMk measurable_const)))
        rw [lintegral_withDensity_eq_lintegral_mul _ (measurable_heatKernel τ) hm,
          ← lintegral_const_mul _ ((measurable_heatKernel τ).mul hm)]
        refine lintegral_congr fun u => ?_
        simp only [Pi.mul_apply]
        ring
    _ ≤ ∫⁻ w, h (y + w) ^ a * (ENNReal.ofReal (C * τ ^ (a - 1)) *
          ∫⁻ s in Ioc 0 (16 * τ), ENNReal.ofReal (heatKernel d s w)) := by
        refine lintegral_mono_ae ?_
        filter_upwards [hz] with w hw
        exact mul_le_mul' le_rfl hw
    _ = _ := by
        rw [← lintegral_timeIntegral_heat_translate _ hha, ← lintegral_const_mul' _ _
          ENNReal.ofReal_ne_top]
        refine lintegral_congr fun w => ?_
        ring

end appendix_B

end WeakPathwiseIto
