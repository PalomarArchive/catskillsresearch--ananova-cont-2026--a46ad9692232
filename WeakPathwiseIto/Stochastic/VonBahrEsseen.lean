/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache-2.0 license as described in file LICENSE.
-/
module

public import Mathlib
public import WeakPathwiseIto.Stochastic.DoobLr

/-!
# The discrete martingale moment inequality, `1 < r ≤ 2` (Theorem 5.2, original authors' proof)

For martingale differences `D_i` (adapted to `𝓕_{i+1}`, conditionally centred given `𝓕_i`) in `L^r`,
`1 < r ≤ 2`,

* `E|∑_{i<m} D_i|^r ≤ 2 ∑_{i<m} E|D_i|^r` (von Bahr–Esseen type inequality,
  `vonBahrEsseen.integral_rpow_sum_le`);
* eq. (39) of Ananova–Cont (v3, Appendix B):
  `E max_{k ≤ m} |∑_{i<k} D_i|^r ≤ C_r ∑_{i<m} E|D_i|^r` with `C_r = 2 (r/(r-1))^r`
  (`vonBahrEsseen.eq_39`), by combining the previous bound with Doob's `L^r` maximal inequality
  (`doobLr.lintegral_sup_rpow_le`);
* conditional Jensen in the form `E|X - E[X | 𝓖]|^r ≤ 2^r E|X|^r`
  (`vonBahrEsseen.lintegral_rpow_sub_condExp_le`).

**Route note.** The paper proves eq. (39) by the discrete Burkholder–Davis–Gundy inequality and
`(∑ D_i²)^{r/2} ≤ ∑ |D_i|^r`; here the same inequality (with an explicit constant) is proved by the
elementary inequality `|a + b|^r ≤ |a|^r + r sgn(a)|a|^{r-1} b + 2|b|^r` (von Bahr–Esseen) and Doob's
`L^r` inequality, since Mathlib has neither the discrete BDG inequality nor von Bahr–Esseen.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Set Finset
open scoped ENNReal NNReal

namespace WeakPathwiseIto

namespace vonBahrEsseen

/-- The signed power `sgn(x) |x|^α`. -/
def signedPow (α x : ℝ) : ℝ := if 0 ≤ x then x ^ α else -((-x) ^ α)

/-- **Subgoal** (eq. (39)): `|sgn(x)|x|^α| = |x|^α`. -/
theorem abs_signedPow (α x : ℝ) : |signedPow α x| = |x| ^ α := by
  unfold signedPow
  split_ifs with h
  · rw [abs_of_nonneg h, abs_of_nonneg (Real.rpow_nonneg h _)]
  · push Not at h
    rw [abs_neg, abs_of_neg h, abs_of_nonneg (Real.rpow_nonneg (by linarith) _)]

/-- **Subgoal** (eq. (39)). -/
theorem measurable_signedPow (α : ℝ) : Measurable (signedPow α) := by
  unfold signedPow
  exact Measurable.ite (measurableSet_le measurable_const measurable_id)
    (measurable_id.pow_const _) ((measurable_id.neg.pow_const _).neg)

/-- **Subgoal** (eq. (39)): `d/dx |x|^r = r sgn(x)|x|^{r-1}` for `r > 1`. -/
theorem hasDerivAt_abs_rpow' (x : ℝ) {r : ℝ} (hr : 1 < r) :
    HasDerivAt (fun x : ℝ => |x| ^ r) (r * signedPow (r - 1) x) x := by
  have h := hasDerivAt_abs_rpow x hr
  convert h using 1
  rw [mul_assoc]
  congr 1
  unfold signedPow
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [ite_eq_right (not_le.2 hx), abs_of_neg hx]
    have hx' : -x ≠ 0 := by linarith
    rw [show r - 1 = (r - 2) + 1 by ring, Real.rpow_add_one hx']
    ring
  · simp only [le_refl, ite_true, abs_zero, mul_zero]
    exact Real.zero_rpow (by linarith)
  · rw [ite_eq_left hx.le, abs_of_pos hx, show r - 1 = (r - 2) + 1 by ring,
      Real.rpow_add_one hx.ne']

/-- **Subgoal** (eq. (39)): `|x^α - y^α| ≤ |x - y|^α` for `x, y ≥ 0`, `0 ≤ α ≤ 1`. -/
theorem abs_rpow_sub_rpow_le {α x y : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |x ^ α - y ^ α| ≤ |x - y| ^ α := by
  have key : ∀ a b : ℝ, 0 ≤ b → b ≤ a → a ^ α - b ^ α ≤ (a - b) ^ α := by
    intro a b hb hba
    have h := NNReal.rpow_add_le_add_rpow (Real.toNNReal b) (Real.toNNReal (a - b)) hα0 hα1
    rw [← NNReal.coe_le_coe] at h
    push_cast at h
    rw [Real.coe_toNNReal _ hb, Real.coe_toNNReal _ (by linarith)] at h
    rw [show b + (a - b) = a by ring] at h
    linarith
  rcases le_total y x with h | h
  · rw [abs_of_nonneg (by linarith : 0 ≤ x - y),
      abs_of_nonneg (by linarith [Real.rpow_le_rpow hy h hα0])]
    exact key x y hy h
  · rw [abs_sub_comm (x ^ α), abs_sub_comm x y, abs_of_nonneg (by linarith : 0 ≤ y - x),
      abs_of_nonneg (by linarith [Real.rpow_le_rpow hx h hα0])]
    exact key y x hx h

/-- **Subgoal** (eq. (39)): Hölder continuity of the signed power,
`|sgn(a)|a|^α - sgn(b)|b|^α| ≤ 2|a - b|^α`, `0 < α ≤ 1`. -/
theorem abs_signedPow_sub_le {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (a b : ℝ) :
    |signedPow α a - signedPow α b| ≤ 2 * |a - b| ^ α := by
  have hp : 0 ≤ |a - b| ^ α := Real.rpow_nonneg (abs_nonneg _) _
  have opp : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → x ^ α + y ^ α ≤ 2 * (x + y) ^ α := by
    intro x y hx hy
    have h1 := Real.rpow_le_rpow hx (by linarith : x ≤ x + y) hα0.le
    have h2 := Real.rpow_le_rpow hy (by linarith : y ≤ x + y) hα0.le
    linarith
  unfold signedPow
  split_ifs with ha hb hb
  · exact (abs_rpow_sub_rpow_le hα0.le hα1 ha hb).trans (by linarith)
  · push Not at hb
    have := opp a (-b) ha (by linarith)
    have h1 := Real.rpow_nonneg ha α
    have h2 := Real.rpow_nonneg (by linarith : 0 ≤ -b) α
    rw [show a - b = a + -b by ring, abs_of_nonneg (by linarith : 0 ≤ a + -b),
      abs_of_nonneg (by linarith)]
    linarith
  · push Not at ha
    have := opp (-a) b (by linarith) hb
    have h1 := Real.rpow_nonneg hb α
    have h2 := Real.rpow_nonneg (by linarith : 0 ≤ -a) α
    rw [show a - b = -(-a + b) by ring, abs_neg, abs_of_nonneg (by linarith : 0 ≤ -a + b),
      abs_of_nonpos (by linarith)]
    linarith
  · push Not at ha hb
    have := abs_rpow_sub_rpow_le hα0.le hα1 (by linarith : 0 ≤ -b) (by linarith : 0 ≤ -a)
    rw [show -(-a) ^ α - -(-b) ^ α = (-b) ^ α - (-a) ^ α by ring]
    rw [show -b - -a = a - b by ring] at this
    linarith

/-- **Subgoal** (eq. (39)): the elementary von Bahr–Esseen inequality, `1 < r ≤ 2`:
`|a + b|^r ≤ |a|^r + r sgn(a)|a|^{r-1} b + 2|b|^r`. -/
theorem abs_add_rpow_le {r : ℝ} (hr1 : 1 < r) (hr2 : r ≤ 2) (a b : ℝ) :
    |a + b| ^ r ≤ |a| ^ r + r * signedPow (r - 1) a * b + 2 * |b| ^ r := by
  set g : ℝ → ℝ := fun s => |a + s * b| ^ r - |a| ^ r - s * (r * signedPow (r - 1) a * b) -
    2 * (s ^ r * |b| ^ r) with hg
  have hderiv : ∀ s : ℝ, 0 < s → HasDerivAt g (r * signedPow (r - 1) (a + s * b) * (1 * b) -
      0 - 1 * (r * signedPow (r - 1) a * b) - 2 * ((r * s ^ (r - 1)) * |b| ^ r)) s := by
    intro s hs
    have h1 : HasDerivAt (fun s : ℝ => a + s * b) (1 * b) s :=
      ((hasDerivAt_id s).mul_const b).const_add a
    have h2 := (hasDerivAt_abs_rpow' (a + s * b) hr1).comp s h1
    have h3 := Real.hasDerivAt_rpow_const (x := s) (p := r) (Or.inl hs.ne')
    exact ((h2.sub (hasDerivAt_const s _)).sub ((hasDerivAt_id s).mul_const _)).sub
      ((h3.mul_const _).const_mul 2)
  have hcont : Continuous g := by
    have hr0 : 0 ≤ r := by linarith
    refine Continuous.sub (Continuous.sub (Continuous.sub ?_ continuous_const) ?_) ?_
    · exact (continuous_const.add (continuous_id.mul continuous_const)).abs.rpow_const
        (fun _ => Or.inr hr0)
    · exact continuous_id.mul continuous_const
    · exact continuous_const.mul ((Real.continuous_rpow_const hr0).mul continuous_const)
  have hanti : AntitoneOn g (Icc 0 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 1) hcont.continuousOn ?_ ?_
    · intro s hs
      rw [interior_Icc] at hs
      exact (hderiv s hs.1).differentiableAt.differentiableWithinAt
    · intro s hs
      rw [interior_Icc] at hs
      rw [(hderiv s hs.1).deriv]
      have hH := abs_signedPow_sub_le (α := r - 1) (by linarith) (by linarith) (a + s * b) a
      rw [show a + s * b - a = s * b by ring, abs_mul, abs_of_pos hs.1,
        Real.mul_rpow hs.1.le (abs_nonneg b)] at hH
      have hb : |b| ^ (r - 1) * |b| = |b| ^ r := by
        conv_rhs => rw [show r = (r - 1) + 1 by ring]
        rw [Real.rpow_add' (abs_nonneg b) (by linarith), Real.rpow_one]
      have hle : (signedPow (r - 1) (a + s * b) - signedPow (r - 1) a) * b ≤
          2 * (s ^ (r - 1) * |b| ^ (r - 1)) * |b| := by
        calc (signedPow (r - 1) (a + s * b) - signedPow (r - 1) a) * b
            ≤ |(signedPow (r - 1) (a + s * b) - signedPow (r - 1) a) * b| := le_abs_self _
          _ = |signedPow (r - 1) (a + s * b) - signedPow (r - 1) a| * |b| := abs_mul _ _
          _ ≤ _ := mul_le_mul_of_nonneg_right hH (abs_nonneg b)
      have hr0 : 0 < r := by linarith
      have : r * ((signedPow (r - 1) (a + s * b) - signedPow (r - 1) a) * b) ≤
          r * (2 * (s ^ (r - 1) * (|b| ^ (r - 1) * |b|))) := by
        refine mul_le_mul_of_nonneg_left ?_ hr0.le
        linarith
      rw [hb] at this
      nlinarith
  have h01 := hanti (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) zero_le_one
  simp only [hg, zero_mul, add_zero, sub_self, one_mul, Real.one_rpow,
    Real.zero_rpow (by linarith : r ≠ 0), mul_zero] at h01
  linarith

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

/-- **Subgoal** (eq. (39)): `|f|^r` is integrable for `f ∈ L^r`. -/
theorem integrable_abs_rpow {f : Ω → ℝ} {r : ℝ} (hr : 0 < r) (hf : MemLp f (ENNReal.ofReal r) μ) :
    Integrable (fun ω => |f ω| ^ r) μ := by
  have h := hf.integrable_norm_rpow (by simp [hr]) ENNReal.ofReal_ne_top
  rw [ENNReal.toReal_ofReal hr.le] at h
  simpa only [Real.norm_eq_abs] using h

/-- **Subgoal** (eq. (39)): `∫⁻ ‖f‖ₑ^r = ∫ |f|^r` for `f ∈ L^r`. -/
theorem lintegral_enorm_rpow_eq {f : Ω → ℝ} {r : ℝ} (hr : 0 < r)
    (hf : MemLp f (ENNReal.ofReal r) μ) :
    ∫⁻ ω, ‖f ω‖ₑ ^ r ∂μ = ENNReal.ofReal (∫ ω, |f ω| ^ r ∂μ) := by
  rw [ofReal_integral_eq_lintegral_ofReal (integrable_abs_rpow hr hf)
    (Eventually.of_forall fun ω => Real.rpow_nonneg (abs_nonneg _) _)]
  refine lintegral_congr fun ω => ?_
  rw [Real.enorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hr.le]

/-- **Subgoal** (eq. (39)): `|x|^{r-1} |y| ≤ |x|^r + |y|^r` (`r ≥ 1`). -/
theorem abs_rpow_mul_abs_le {r : ℝ} (hr : 1 ≤ r) (x y : ℝ) :
    |x| ^ (r - 1) * |y| ≤ |x| ^ r + |y| ^ r := by
  have hpow : ∀ z : ℝ, |z| ^ (r - 1) * |z| = |z| ^ r := by
    intro z
    conv_rhs => rw [show r = (r - 1) + 1 by ring]
    rw [Real.rpow_add' (abs_nonneg z) (by linarith), Real.rpow_one]
  have hx0 := Real.rpow_nonneg (abs_nonneg x) r
  have hy0 := Real.rpow_nonneg (abs_nonneg y) r
  rcases le_total |x| |y| with h | h
  · calc |x| ^ (r - 1) * |y| ≤ |y| ^ (r - 1) * |y| :=
          mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (abs_nonneg x) h (by linarith))
            (abs_nonneg y)
      _ = |y| ^ r := hpow y
      _ ≤ _ := by linarith
  · calc |x| ^ (r - 1) * |y| ≤ |x| ^ (r - 1) * |x| :=
          mul_le_mul_of_nonneg_left h (Real.rpow_nonneg (abs_nonneg x) _)
      _ = |x| ^ r := hpow x
      _ ≤ _ := by linarith

/-- **Subgoal** (eq. (39)): the partial sums `S_k = ∑_{i<k} D_i` of martingale differences form a
martingale. -/
theorem martingale_sum [IsFiniteMeasure μ] {𝓕 : Filtration ℕ mΩ} {D : ℕ → Ω → ℝ}
    (hDm : ∀ i, StronglyMeasurable[𝓕 (i + 1)] (D i)) (hDi : ∀ i, Integrable (D i) μ)
    (hD0 : ∀ i, μ[D i | 𝓕 i] =ᵐ[μ] 0) :
    Martingale (fun k ω => ∑ i ∈ range k, D i ω) 𝓕 μ := by
  refine martingale_of_condExp_sub_eq_zero_nat ?_ ?_ ?_
  · intro k
    show StronglyMeasurable[𝓕 k] (fun ω => ∑ i ∈ range k, D i ω)
    have : (fun ω => ∑ i ∈ range k, D i ω) = ∑ i ∈ range k, D i := by
      funext ω; simp
    rw [this]
    refine Finset.stronglyMeasurable_sum _ fun i hi => ?_
    exact (hDm i).mono (𝓕.mono (by simpa using hi))
  · intro k
    exact integrable_finsetSum _ fun i _ => hDi i
  · intro k
    have : ((fun ω => ∑ i ∈ range (k + 1), D i ω) - fun ω => ∑ i ∈ range k, D i ω) = D k := by
      funext ω; simp [Finset.sum_range_succ]
    rw [this]
    exact hD0 k

/-- **Subgoal** (eq. (39)): martingale differences are orthogonal to `𝓕_i`-measurable
multipliers: `E[Z D_i] = 0` for `Z` `𝓕_i`-measurable with `Z D_i` integrable. -/
theorem integral_mul_eq_zero [IsFiniteMeasure μ] {𝓕 : Filtration ℕ mΩ} {D Z : Ω → ℝ} {i : ℕ}
    (hZ : StronglyMeasurable[𝓕 i] Z) (hZD : Integrable (Z * D) μ) (hD : Integrable D μ)
    (hD0 : μ[D | 𝓕 i] =ᵐ[μ] 0) : ∫ ω, Z ω * D ω ∂μ = 0 := by
  have h1 := condExp_mul_of_stronglyMeasurable_left hZ hZD hD
  calc ∫ ω, Z ω * D ω ∂μ = ∫ ω, (Z * D) ω ∂μ := rfl
    _ = ∫ ω, (μ[Z * D | 𝓕 i]) ω ∂μ := (integral_condExp (𝓕.le i)).symm
    _ = ∫ ω, (Z * μ[D | 𝓕 i]) ω ∂μ := integral_congr_ae h1
    _ = 0 := by
        rw [integral_congr_ae (g := fun _ => (0 : ℝ))]
        · simp
        filter_upwards [hD0] with ω hω
        simp [hω]

/-- **Subgoal** (eq. (39), von Bahr–Esseen): for martingale differences `D_i ∈ L^r`, `1 < r ≤ 2`,
`E|∑_{i<m} D_i|^r ≤ 2 ∑_{i<m} E|D_i|^r`. -/
theorem integral_rpow_sum_le [IsFiniteMeasure μ] {𝓕 : Filtration ℕ mΩ} {D : ℕ → Ω → ℝ} {r : ℝ}
    (hr1 : 1 < r) (hr2 : r ≤ 2) (hDm : ∀ i, StronglyMeasurable[𝓕 (i + 1)] (D i))
    (hDr : ∀ i, MemLp (D i) (ENNReal.ofReal r) μ) (hD0 : ∀ i, μ[D i | 𝓕 i] =ᵐ[μ] 0) (m : ℕ) :
    ∫ ω, |∑ i ∈ range m, D i ω| ^ r ∂μ ≤ 2 * ∑ i ∈ range m, ∫ ω, |D i ω| ^ r ∂μ := by
  have hr0 : 0 < r := by linarith
  have hr1' : (1 : ℝ≥0∞) ≤ ENNReal.ofReal r := by simp [hr1.le]
  have hDi : ∀ i, Integrable (D i) μ := fun i => (hDr i).integrable hr1'
  have hSr : ∀ k, MemLp (fun ω => ∑ i ∈ range k, D i ω) (ENNReal.ofReal r) μ := fun k =>
    memLp_finsetSum _ fun i _ => hDr i
  induction m with
  | zero => simp [Real.zero_rpow hr0.ne']
  | succ m ih =>
    set S : Ω → ℝ := fun ω => ∑ i ∈ range m, D i ω with hS
    have hSm : StronglyMeasurable[𝓕 m] S := by
      have : S = ∑ i ∈ range m, D i := by funext ω; simp [hS]
      rw [this]
      exact Finset.stronglyMeasurable_sum _ fun i hi => (hDm i).mono (𝓕.mono (by simpa using hi))
    have hgS : StronglyMeasurable[𝓕 m] fun ω => signedPow (r - 1) (S ω) :=
      ((measurable_signedPow (r - 1)).comp hSm.measurable).stronglyMeasurable
    have hint_mid : Integrable ((fun ω => signedPow (r - 1) (S ω)) * D m) μ := by
      refine Integrable.mono' (((integrable_abs_rpow hr0 (hSr m)).add
        (integrable_abs_rpow hr0 (hDr m)))) ?_ (Eventually.of_forall fun ω => ?_)
      · exact (hgS.mono (𝓕.le m)).aestronglyMeasurable.mul (hDi m).aestronglyMeasurable
      · simp only [Pi.mul_apply, Real.norm_eq_abs, abs_mul, abs_signedPow]
        exact abs_rpow_mul_abs_le hr1.le _ _
    have hmid : ∫ ω, signedPow (r - 1) (S ω) * D m ω ∂μ = 0 :=
      integral_mul_eq_zero hgS hint_mid (hDi m) (hD0 m)
    have hpt : ∀ ω, |∑ i ∈ range (m + 1), D i ω| ^ r ≤
        |S ω| ^ r + r * (signedPow (r - 1) (S ω) * D m ω) + 2 * |D m ω| ^ r := by
      intro ω
      rw [Finset.sum_range_succ, ← mul_assoc]
      exact abs_add_rpow_le hr1 hr2 _ _
    have hIS : Integrable (fun ω => |S ω| ^ r) μ := integrable_abs_rpow hr0 (hSr m)
    have hID : Integrable (fun ω => |D m ω| ^ r) μ := integrable_abs_rpow hr0 (hDr m)
    have hImid : Integrable (fun ω => signedPow (r - 1) (S ω) * D m ω) μ := hint_mid
    calc ∫ ω, |∑ i ∈ range (m + 1), D i ω| ^ r ∂μ
        ≤ ∫ ω, (|S ω| ^ r + r * (signedPow (r - 1) (S ω) * D m ω) + 2 * |D m ω| ^ r) ∂μ :=
          integral_mono (integrable_abs_rpow hr0 (hSr (m + 1)))
            ((hIS.add (hImid.const_mul r)).add (hID.const_mul 2)) hpt
      _ = ∫ ω, |S ω| ^ r ∂μ + r * 0 + 2 * ∫ ω, |D m ω| ^ r ∂μ := by
          have e1 : ∫ ω, (|S ω| ^ r + r * (signedPow (r - 1) (S ω) * D m ω) + 2 * |D m ω| ^ r) ∂μ =
              ∫ ω, (|S ω| ^ r + r * (signedPow (r - 1) (S ω) * D m ω)) ∂μ +
                ∫ ω, 2 * |D m ω| ^ r ∂μ :=
            integral_add (hIS.add (hImid.const_mul r)) (hID.const_mul 2)
          have e2 : ∫ ω, (|S ω| ^ r + r * (signedPow (r - 1) (S ω) * D m ω)) ∂μ =
              ∫ ω, |S ω| ^ r ∂μ + ∫ ω, r * (signedPow (r - 1) (S ω) * D m ω) ∂μ :=
            integral_add hIS (hImid.const_mul r)
          rw [e1, e2, integral_const_mul, integral_const_mul, hmid]
      _ ≤ 2 * ∑ i ∈ range m, ∫ ω, |D i ω| ^ r ∂μ + 2 * ∫ ω, |D m ω| ^ r ∂μ := by
          simp only [mul_zero, add_zero]
          linarith
      _ = 2 * ∑ i ∈ range (m + 1), ∫ ω, |D i ω| ^ r ∂μ := by
          rw [Finset.sum_range_succ]; ring

/-- **Eq. (39)** (martingale-moments; Theorem 5.2, Appendix B, original authors' proof).
For martingale differences `D_i ∈ L^r` (`D_i` `𝓕_{i+1}`-measurable, `E[D_i | 𝓕_i] = 0`),
`1 < r ≤ 2`, and every `m`,
`E max_{k ≤ m} |∑_{i<k} D_i|^r ≤ C_r ∑_{i<m} E|D_i|^r`, with `C_r = 2 (r/(r-1))^r`.
Proof: von Bahr–Esseen (`integral_rpow_sum_le`) and Doob's `L^r` inequality
(`doobLr.lintegral_sup_rpow_le`), in place of the paper's discrete BDG inequality. -/
theorem eq_39 [IsFiniteMeasure μ] {𝓕 : Filtration ℕ mΩ} {D : ℕ → Ω → ℝ} {r : ℝ}
    (hr1 : 1 < r) (hr2 : r ≤ 2) (hDm : ∀ i, StronglyMeasurable[𝓕 (i + 1)] (D i))
    (hDr : ∀ i, MemLp (D i) (ENNReal.ofReal r) μ) (hD0 : ∀ i, μ[D i | 𝓕 i] =ᵐ[μ] 0) (m : ℕ) :
    ∫⁻ ω, (⨆ k ∈ range (m + 1), ‖∑ i ∈ range k, D i ω‖ₑ) ^ r ∂μ ≤
      ENNReal.ofReal (r / (r - 1)) ^ r * (2 * ∑ i ∈ range m, ∫⁻ ω, ‖D i ω‖ₑ ^ r ∂μ) := by
  have hr0 : 0 < r := by linarith
  have hr1' : (1 : ℝ≥0∞) ≤ ENNReal.ofReal r := by simp [hr1.le]
  have hSr : ∀ k, MemLp (fun ω => ∑ i ∈ range k, D i ω) (ENNReal.ofReal r) μ := fun k =>
    memLp_finsetSum _ fun i _ => hDr i
  have hmart := martingale_sum hDm (fun i => (hDr i).integrable hr1') hD0
  refine (doobLr.lintegral_sup_rpow_le hmart hr1 hSr m).trans (mul_le_mul' le_rfl ?_)
  rw [lintegral_enorm_rpow_eq hr0 (hSr m)]
  simp_rw [lintegral_enorm_rpow_eq hr0 (hDr _)]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => integral_nonneg fun ω =>
    Real.rpow_nonneg (abs_nonneg _) _), show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp,
    ← ENNReal.ofReal_mul (by norm_num)]
  exact ENNReal.ofReal_le_ofReal (integral_rpow_sum_le hr1 hr2 hDm hDr hD0 m)

/-- **Subgoal** (eq. (39)): `∫⁻ ‖f‖ₑ^r = ‖f‖_r^r`. -/
theorem lintegral_enorm_rpow_eq_eLpNorm {f : Ω → ℝ} {r : ℝ} (hr : 0 < r)
    (hf : AEStronglyMeasurable f μ) :
    ∫⁻ ω, ‖f ω‖ₑ ^ r ∂μ = eLpNorm f (ENNReal.ofReal r) μ ^ r := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by simp [hr]) ENNReal.ofReal_ne_top hf,
    ENNReal.toReal_ofReal hr.le, ← ENNReal.rpow_mul, one_div_mul_cancel hr.ne', ENNReal.rpow_one]

/-- **Subgoal** (Appendix B, via the conditional form of Jensen's inequality): for `X ∈ L^r`, `r ≥ 1`,
`E|X - E[X | 𝓖]|^r ≤ 2^r E|X|^r`. -/
theorem lintegral_rpow_sub_condExp_le [IsFiniteMeasure μ] {m : MeasurableSpace Ω} {X : Ω → ℝ}
    {r : ℝ} (hr : 1 ≤ r) (hX : MemLp X (ENNReal.ofReal r) μ) :
    ∫⁻ ω, ‖X ω - (μ[X | m]) ω‖ₑ ^ r ∂μ ≤ 2 ^ r * ∫⁻ ω, ‖X ω‖ₑ ^ r ∂μ := by
  have hr0 : 0 < r := by linarith
  have hr1' : (1 : ℝ≥0∞) ≤ ENNReal.ofReal r := by simp [hr]
  have h1 : eLpNorm (X - μ[X | m]) (ENNReal.ofReal r) μ ≤ 2 * eLpNorm X (ENNReal.ofReal r) μ := by
    calc eLpNorm (X - μ[X | m]) (ENNReal.ofReal r) μ
        ≤ eLpNorm X (ENNReal.ofReal r) μ + eLpNorm (μ[X | m]) (ENNReal.ofReal r) μ :=
          eLpNorm_sub_le hr1'
      _ ≤ eLpNorm X (ENNReal.ofReal r) μ + eLpNorm X (ENNReal.ofReal r) μ :=
          add_le_add le_rfl (eLpNorm_condExp_le_eLpNorm X hr1')
      _ = _ := by rw [two_mul]
  have h2 := lintegral_enorm_rpow_eq_eLpNorm (μ := μ) (f := X - μ[X | m]) hr0
    (hX.aestronglyMeasurable.sub integrable_condExp.aestronglyMeasurable)
  have h3 := lintegral_enorm_rpow_eq_eLpNorm (μ := μ) (f := X) hr0 hX.aestronglyMeasurable
  simp only [Pi.sub_apply] at h2
  rw [h2, h3, ← ENNReal.mul_rpow_of_nonneg _ _ hr0.le]
  exact ENNReal.rpow_le_rpow h1 hr0.le

end vonBahrEsseen

end WeakPathwiseIto
