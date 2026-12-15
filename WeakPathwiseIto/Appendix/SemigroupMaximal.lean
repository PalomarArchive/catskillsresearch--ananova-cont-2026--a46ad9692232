/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache-2.0 license as described in file LICENSE.
-/
module

public import Mathlib
public import WeakPathwiseIto.Appendix.HeatKernel
public import WeakPathwiseIto.Bessel.HittingSteps
public import WeakPathwiseIto.Sobolev.LocalMaximalFunction

/-!
# Appendix A, eq. (35): the semigroup–maximal estimate

For `h ≥ 0`, `c ≥ 1` and `u > 0`, `P_{cu} h(x) ≤ C_{c,d} P_u(Mh)(x)`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal

namespace WeakPathwiseIto

namespace semigroup_maximal

variable {d : ℕ}

/-- **Subgoal** (eq. (35)): averages over balls are bounded by the maximal function,
`∫_{B(y,ρ)} |h| ≤ |B(y,ρ)| Mh(y)`. -/
theorem setLIntegral_ball_le (h : Rd d → ℝ) (y : Rd d) {ρ : ℝ} (hρ : 0 < ρ) :
    ∫⁻ z in ball y ρ, ‖h z‖ₑ ≤ volume (ball y ρ) * localMaximalFunction.full h y := by
  have : IsFiniteMeasure (volume.restrict (ball y ρ)) :=
    isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  rw [← measure_mul_laverage, Measure.restrict_apply_univ]
  gcongr
  unfold localMaximalFunction.full localMaximalFunction
  exact le_iSup_of_le ρ (le_iSup_of_le hρ (le_iSup_of_le ENNReal.ofReal_lt_top le_rfl))

/-- **Subgoal** (eq. (35), scaling of the Gaussian normalization): for `s > 0`,
`(2π c s²)^{-d/2} s^d = (2π c)^{-d/2}`. -/
theorem rpow_mul_pow_eq {c s : ℝ} (hc : 0 < c) (hs : 0 < s) :
    (2 * Real.pi * (c * s ^ 2)) ^ (-(d : ℝ) / 2) * s ^ d = (2 * Real.pi * c) ^ (-(d : ℝ) / 2) := by
  rw [show 2 * Real.pi * (c * s ^ 2) = (2 * Real.pi * c) * s ^ 2 by ring,
    Real.mul_rpow (by positivity) (by positivity)]
  have h2 : (s ^ 2 : ℝ) ^ (-(d : ℝ) / 2) = (s ^ d)⁻¹ := by
    rw [← Real.rpow_natCast s 2, ← Real.rpow_mul hs.le,
      show ((2 : ℕ) : ℝ) * (-(d : ℝ) / 2) = -(d : ℝ) by push_cast; ring,
      Real.rpow_neg hs.le, Real.rpow_natCast]
  rw [h2, mul_assoc, inv_mul_cancel₀ (pow_pos hs d).ne', mul_one]

/-- **Subgoal** (eq. (35), Gaussian majorant by balls): with `s = √u` and
`a_k = (2π c u)^{-d/2} e^{(1 - 4^k)/(8c)}`, `p_{cu}(z - x) ≤ ∑_k a_k 1_{B(x, 2^k s)}(z)`. -/
theorem heatKernel_le_tsum {c s : ℝ} (hc : 0 < c) (hs : 0 < s) (x z : Rd d) :
    ENNReal.ofReal (heatKernel d (c * s ^ 2) (z - x)) ≤
      ∑' k : ℕ, ENNReal.ofReal ((2 * Real.pi * (c * s ^ 2)) ^ (-(d : ℝ) / 2) *
        Real.exp ((1 - 4 ^ k) / (8 * c))) * (ball x (2 ^ k * s)).indicator 1 z := by
  classical
  have hex : ∃ k : ℕ, ‖z - x‖ < 2 ^ k * s := by
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (‖z - x‖ / s) (by norm_num : (1 : ℝ) < 2)
    exact ⟨k, by rwa [div_lt_iff₀ hs] at hk⟩
  set k := Nat.find hex with hk
  have hkmem : z ∈ ball x (2 ^ k * s) := by
    rw [mem_ball, dist_eq_norm]; exact Nat.find_spec hex
  refine le_trans ?_ (ENNReal.le_tsum k)
  rw [indicator_of_mem hkmem, Pi.one_apply, mul_one]
  refine ENNReal.ofReal_le_ofReal ?_
  unfold heatKernel
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (Real.rpow_nonneg (by positivity) _)
  have hA : 0 < 2 * (c * s ^ 2) := by positivity
  rcases Nat.eq_zero_or_pos k with hk0 | hk0
  · rw [hk0, pow_zero, sub_self, zero_div]
    exact div_nonpos_of_nonpos_of_nonneg (by have := sq_nonneg ‖z - x‖; linarith) hA.le
  · have hmin : ¬ ‖z - x‖ < 2 ^ (k - 1) * s := Nat.find_min hex (Nat.sub_lt hk0 one_pos)
    push Not at hmin
    have h4 : (4 : ℝ) ^ k = 4 * (2 ^ (k - 1)) ^ 2 := by
      rw [← pow_mul, show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul]
      rw [show (2 : ℝ) ^ 2 * 2 ^ ((k - 1) * 2) = 2 ^ (2 + (k - 1) * 2) by rw [pow_add]]
      congr 1; omega
    have hsq : (2 ^ (k - 1) * s) ^ 2 ≤ ‖z - x‖ ^ 2 :=
      pow_le_pow_left₀ (by positivity) hmin 2
    rw [div_le_div_iff₀ hA (by positivity), h4]
    nlinarith [sq_nonneg s, pow_pos (two_pos (α := ℝ)) (k - 1), hc]

/-- **Subgoal** (eq. (35), summability of the annular weights). -/
theorem summable_weights {c : ℝ} (hc : 0 < c) :
    Summable fun k : ℕ => (2 * Real.pi * c) ^ (-(d : ℝ) / 2) *
      Real.exp ((1 - 4 ^ k) / (8 * c)) * (2 ^ (k + 1)) ^ d := by
  set N := d + 1
  set A := (2 * Real.pi * c) ^ (-(d : ℝ) / 2) with hA
  have hA0 : 0 ≤ A := Real.rpow_nonneg (by positivity) _
  set q : ℝ := 2 ^ d / 4 ^ N with hq
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q < 1 := by
    rw [hq, div_lt_one (by positivity), show N = d + 1 from rfl, pow_succ,
      show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul]
    have : (2 : ℝ) ^ d ≤ 2 ^ (2 * d) := pow_le_pow_right₀ (by norm_num) (by omega)
    nlinarith [pow_pos (two_pos (α := ℝ)) (2 * d)]
  set K := A * Real.exp (1 / (8 * c)) * (N.factorial * (8 * c) ^ N) * 2 ^ d
  refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_)
    ((summable_geometric_of_lt_one hq0 hq1).mul_left K)
  have hx : 0 ≤ (4 : ℝ) ^ k / (8 * c) := by positivity
  have hexp := Real.pow_div_factorial_le_exp _ hx N
  have hE : Real.exp (-(4 ^ k / (8 * c))) ≤ N.factorial * (8 * c) ^ N / (4 ^ k) ^ N := by
    have h1 : (N.factorial : ℝ) / (4 ^ k / (8 * c)) ^ N =
        N.factorial * (8 * c) ^ N / (4 ^ k) ^ N := by
      rw [div_pow]; field_simp
    rw [← h1, Real.exp_neg]
    exact inv_le_of_inv_le₀ (by positivity) (by rw [inv_div]; exact hexp)
  have hsplit : Real.exp ((1 - 4 ^ k) / (8 * c)) =
      Real.exp (1 / (8 * c)) * Real.exp (-(4 ^ k / (8 * c))) := by
    rw [← Real.exp_add]; congr 1; ring
  have hpow : ((2 : ℝ) ^ (k + 1)) ^ d = 2 ^ d * (2 ^ d) ^ k := by
    rw [← pow_mul, ← pow_mul, ← pow_add]; congr 1; ring
  have hq' : (2 ^ d) ^ k / ((4 : ℝ) ^ k) ^ N = q ^ k := by
    rw [hq, div_pow]; ring
  rw [hsplit, hpow]
  calc A * (Real.exp (1 / (8 * c)) * Real.exp (-(4 ^ k / (8 * c)))) * (2 ^ d * (2 ^ d) ^ k)
      ≤ A * (Real.exp (1 / (8 * c)) * (N.factorial * (8 * c) ^ N / (4 ^ k) ^ N)) *
          (2 ^ d * (2 ^ d) ^ k) := by gcongr
    _ = K * ((2 ^ d) ^ k / ((4 : ℝ) ^ k) ^ N) := by
        simp only [K]; field_simp
    _ = K * q ^ k := by rw [hq']

end semigroup_maximal

/-- **Eq. (35)** (semigroup–maximal estimate). For `c ≥ 1` there is `C_{c,d} < ∞` such that for
`u > 0`, (measurable) `h` and `x ∈ ℝ^d`, `P_{cu}|h|(x) ≤ C_{c,d} P_u(M h)(x)` (stated for `|h|`,
which covers `h ≥ 0`; `d ≥ 1`). -/
theorem semigroup_maximal {d : ℕ} (hd : 0 < d) {c : ℝ} (hc : 1 ≤ c) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ u : ℝ, 0 < u → ∀ h : Rd d → ℝ, AEStronglyMeasurable h → ∀ x : Rd d,
      brownianHitting.heatSemigroup d (c * u) (fun z => ‖h z‖ₑ) x ≤
        C * brownianHitting.heatSemigroup d u (localMaximalFunction.full h) x := by
  have : Nontrivial (Rd d) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; exact hd)
  have hfin : Module.finrank ℝ (Rd d) = d := finrank_euclideanSpace_fin
  have hc0 : 0 < c := by linarith
  set b : ℕ → ℝ := fun k => (2 * Real.pi * c) ^ (-(d : ℝ) / 2) *
      Real.exp ((1 - 4 ^ k) / (8 * c)) * (2 ^ (k + 1)) ^ d with hbdef
  have hb : Summable b := semigroup_maximal.summable_weights hc0
  have hb0 : ∀ k, 0 ≤ b k := fun k => by positivity
  set S : ℝ≥0∞ := ENNReal.ofReal (∑' k, b k) with hS
  set V1 := volume (ball (0 : Rd d) 1) with hV1
  have hV0 : V1 ≠ 0 := (measure_ball_pos _ _ one_pos).ne'
  have hVt : V1 ≠ ⊤ := measure_ball_lt_top.ne
  set κ : ℝ≥0∞ := ENNReal.ofReal ((2 * Real.pi * 1) ^ (-(d : ℝ) / 2) * Real.exp (-(1 / 2)))
    with hκ
  have hκ0 : κ ≠ 0 := (ENNReal.ofReal_pos.2 (by positivity)).ne'
  refine ⟨κ⁻¹ * S, ENNReal.mul_lt_top (ENNReal.inv_lt_top.2 (pos_iff_ne_zero.2 hκ0))
    ENNReal.ofReal_lt_top, fun u hu h hh x => ?_⟩
  set s := Real.sqrt u with hsdef
  have hs : 0 < s := Real.sqrt_pos.2 hu
  have hu' : u = s ^ 2 := (Real.sq_sqrt hu.le).symm
  rw [hu']
  set P := brownianHitting.heatSemigroup d (c * s ^ 2) (fun z => ‖h z‖ₑ) x with hP
  -- step 1: `P ≤ S |B_1| Mh(y)` for `|y - x| < s`
  have hD : ∀ y ∈ ball x s, P ≤ S * V1 * localMaximalFunction.full h y := by
    intro y hy
    rw [mem_ball, dist_comm] at hy
    set a : ℕ → ℝ≥0∞ := fun k => ENNReal.ofReal ((2 * Real.pi * (c * s ^ 2)) ^ (-(d : ℝ) / 2) *
      Real.exp ((1 - 4 ^ k) / (8 * c))) with ha
    have hk : ∀ k : ℕ, ∫⁻ z, a k * (ball x (2 ^ k * s)).indicator 1 z * ‖h z‖ₑ ≤
        ENNReal.ofReal (b k) * V1 * localMaximalFunction.full h y := by
      intro k
      have h1 : (fun z => a k * (ball x (2 ^ k * s)).indicator 1 z * ‖h z‖ₑ) =
          fun z => a k * (ball x (2 ^ k * s)).indicator (fun z => ‖h z‖ₑ) z := by
        funext z
        by_cases hz : z ∈ ball x (2 ^ k * s)
        · rw [indicator_of_mem hz, indicator_of_mem hz, Pi.one_apply, mul_one]
        · rw [indicator_of_notMem hz, indicator_of_notMem hz, mul_zero, zero_mul]
      have hsub : ball x (2 ^ k * s) ⊆ ball y (2 ^ (k + 1) * s) := fun z hz => by
        rw [mem_ball] at hz ⊢
        have h2k : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
        calc dist z y ≤ dist z x + dist x y := dist_triangle _ _ _
          _ < 2 ^ k * s + s := add_lt_add hz hy
          _ ≤ 2 ^ (k + 1) * s := by rw [pow_succ]; nlinarith
      have hvol : volume (ball y (2 ^ (k + 1) * s)) =
          ENNReal.ofReal ((2 ^ (k + 1) * s) ^ d) * V1 := by
        rw [Measure.addHaar_ball _ _ (by positivity), hfin]
      have hab : a k * ENNReal.ofReal ((2 ^ (k + 1) * s) ^ d) = ENNReal.ofReal (b k) := by
        rw [ha, ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        rw [hbdef, mul_pow, ← semigroup_maximal.rpow_mul_pow_eq hc0 hs]
        ring
      rw [h1, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        lintegral_indicator measurableSet_ball]
      calc a k * ∫⁻ z in ball x (2 ^ k * s), ‖h z‖ₑ
          ≤ a k * ∫⁻ z in ball y (2 ^ (k + 1) * s), ‖h z‖ₑ := by
            gcongr
        _ ≤ a k * (volume (ball y (2 ^ (k + 1) * s)) * localMaximalFunction.full h y) := by
            gcongr; exact semigroup_maximal.setLIntegral_ball_le h y (by positivity)
        _ = ENNReal.ofReal (b k) * V1 * localMaximalFunction.full h y := by
            rw [hvol, ← hab]; ring
    rw [hP]
    unfold brownianHitting.heatSemigroup
    calc ∫⁻ z, ENNReal.ofReal (heatKernel d (c * s ^ 2) (z - x)) * ‖h z‖ₑ
        ≤ ∫⁻ z, ∑' k, a k * (ball x (2 ^ k * s)).indicator 1 z * ‖h z‖ₑ :=
          lintegral_mono fun z => by
            rw [ENNReal.tsum_mul_right]
            exact mul_le_mul_left (semigroup_maximal.heatKernel_le_tsum hc0 hs x z) _
      _ = ∑' k, ∫⁻ z, a k * (ball x (2 ^ k * s)).indicator 1 z * ‖h z‖ₑ :=
          lintegral_tsum fun k => (aemeasurable_const.mul
            ((measurable_const.indicator measurableSet_ball).aemeasurable)).mul hh.enorm
      _ ≤ ∑' k, ENNReal.ofReal (b k) * V1 * localMaximalFunction.full h y :=
          ENNReal.tsum_le_tsum hk
      _ = S * V1 * localMaximalFunction.full h y := by
          rw [ENNReal.tsum_mul_right, ENNReal.tsum_mul_right,
            ← ENNReal.ofReal_tsum_of_nonneg hb0 hb]
  -- step 2: integrate step 1 against `p_u(· - x)` on `B(x, s)`
  set κ' : ℝ≥0∞ := ENNReal.ofReal ((2 * Real.pi * (1 * s ^ 2)) ^ (-(d : ℝ) / 2) *
    Real.exp (-(1 / 2))) with hκ'
  have hlow : ∀ y ∈ ball x s, κ' ≤ ENNReal.ofReal (heatKernel d (s ^ 2) (y - x)) := by
    intro y hy
    rw [mem_ball, dist_eq_norm] at hy
    refine ENNReal.ofReal_le_ofReal ?_
    unfold heatKernel
    rw [one_mul]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (Real.rpow_nonneg (by positivity) _)
    rw [neg_div, neg_le_neg_iff, div_le_iff₀ (by positivity)]
    nlinarith [norm_nonneg (y - x)]
  have hκκ : κ' * volume (ball x s) = κ * V1 := by
    rw [Measure.addHaar_ball _ _ hs.le, hfin, ← mul_assoc, hκ', ← ENNReal.ofReal_mul (by positivity)]
    congr 2
    rw [mul_right_comm, semigroup_maximal.rpow_mul_pow_eq one_pos hs]
  have hSV : S * V1 ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hVt
  have hstep : κ * V1 * P ≤ S * V1 *
      brownianHitting.heatSemigroup d (s ^ 2) (localMaximalFunction.full h) x := by
    calc κ * V1 * P = ∫⁻ y in ball x s, κ' * P := by
          rw [setLIntegral_const, ← hκκ]; ring
      _ ≤ ∫⁻ y in ball x s, κ' * (S * V1 * localMaximalFunction.full h y) :=
          setLIntegral_mono' measurableSet_ball fun y hy => by gcongr; exact hD y hy
      _ = S * V1 * ∫⁻ y in ball x s, κ' * localMaximalFunction.full h y := by
          rw [← lintegral_const_mul' _ _ hSV]; congr 1; funext y; ring
      _ ≤ S * V1 * ∫⁻ y in ball x s,
            ENNReal.ofReal (heatKernel d (s ^ 2) (y - x)) * localMaximalFunction.full h y := by
          exact mul_le_mul_right (setLIntegral_mono' measurableSet_ball
            fun y hy => mul_le_mul_left (hlow y hy) _) _
      _ ≤ S * V1 * brownianHitting.heatSemigroup d (s ^ 2) (localMaximalFunction.full h) x := by
          gcongr
          exact setLIntegral_le_lintegral _ _
  have hstep' : κ * P ≤ S * brownianHitting.heatSemigroup d (s ^ 2) (localMaximalFunction.full h) x := by
    rw [← ENNReal.mul_le_mul_iff_right hV0 hVt]
    calc V1 * (κ * P) = κ * V1 * P := by ring
      _ ≤ _ := hstep
      _ = _ := by ring
  calc P = κ⁻¹ * (κ * P) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel hκ0 ENNReal.ofReal_ne_top, one_mul]
    _ ≤ κ⁻¹ * (S * brownianHitting.heatSemigroup d (s ^ 2) (localMaximalFunction.full h) x) := by
        gcongr
    _ = _ := by ring

end WeakPathwiseIto
