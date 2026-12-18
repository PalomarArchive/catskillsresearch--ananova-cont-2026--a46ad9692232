/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache-2.0 license as described in file LICENSE.
-/
module

public import Mathlib
public import WeakPathwiseIto.Main.Theorem52
public import WeakPathwiseIto.Main.SuccessiveRatioBound
public import WeakPathwiseIto.Appendix.AppendixBEq41Rewards
public import WeakPathwiseIto.Appendix.AppendixBFluctuation
public import WeakPathwiseIto.Appendix.AppendixBMoments
public import WeakPathwiseIto.Appendix.AppendixBSums
public import WeakPathwiseIto.Appendix.AppendixBGaussian
public import WeakPathwiseIto.Appendix.AppendixBSmoothSums
public import WeakPathwiseIto.Bessel.HittingSteps

/-!
# Lemma C.1 (v3, Appendix C): endpoint estimates for Brownian paths

Under eq. (16) with `r = min(p, 2)` and `M₂ < ∞`, for nonnegative Borel `g ∈ L^p`, outside a polar
set, almost surely
`limsup_n ∑_{i ≥ 1} |Δ_i^n B|² (g(b_i^n) + g(b_{i+1}^n)) ≤ d (1 + M₂) ∫_0^T g(B(s)) ds` (eq. (42)).

Route. As in the paper: right endpoints from eq. (20) (Theorem 5.2); left endpoints from the
martingale differences `D_i = g(b_i)(|Δ_i B|² - d Δt_i)`, whose `r`-th moments are bounded by
`C M₂^r ∑_{i ≥ 1} (Δt_{i-1})^r E_x g(b_i)^r` and eq. (38) for the right-endpoint time sums; then
`∑_{i ≥ 1} Δt_i g(b_i) ≤ M₂ ∑_{i ≥ 0} Δt_i g(b_{i+1})` and eq. (19); localization to balls for
`p > 2`. Difference: the martingale moment inequality (39)-(40) + Borel–Cantelli step is replaced
by the truncation / `L²`-orthogonality / Borel–Cantelli argument of the alternative proof of Theorem 5.2
(only the upper bound `E[|Δ_i B|² g(b_i) | 𝓕_{t_i}] ≤ d Δt_i g(b_i)` for the truncated means is used),
and the `i = 0` term of the moment sum is bounded directly (`b_0 = x`).
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Set ProbabilityTheory
open scoped ENNReal NNReal

namespace WeakPathwiseIto

namespace lemma_C_1

variable {d : ℕ} {T : ℝ}

/-- **Subgoal** (Lemma C.1, Gaussian second moment): `∫ |u|² p_τ(u) du = d τ`. -/
theorem lintegral_sq_incLaw {τ : ℝ} (hτ : 0 < τ) :
    ∫⁻ u, ENNReal.ofReal (‖u‖ ^ 2) ∂appendix_B.incLaw d τ = ENNReal.ofReal (d * τ) := by
  have hs : (0 : ℝ≥0) < τ.toNNReal := Real.toNNReal_pos.2 hτ
  have hmap := appendix_B.map_toLp_pi_gaussianReal (d := d) hs
  rw [Real.coe_toNNReal _ hτ.le] at hmap
  rw [appendix_B.incLaw, ← hmap, lintegral_map (by fun_prop) (by fun_prop)]
  have hj : ∀ j : Fin d, ∫⁻ v : Fin d → ℝ, ENNReal.ofReal (v j ^ 2)
      ∂(Measure.pi fun _ : Fin d => gaussianReal 0 τ.toNNReal) = ENNReal.ofReal τ := by
    intro j
    rw [(measurePreserving_eval (fun _ : Fin d => gaussianReal 0 τ.toNNReal) j).lintegral_comp
      (f := fun x : ℝ => ENNReal.ofReal (x ^ 2)) (by fun_prop)]
    have h2 : ∫ x, x ^ 2 ∂gaussianReal 0 τ.toNNReal = τ := by
      have := variance_fun_id_gaussianReal (μ := 0) (v := τ.toNNReal)
      rw [variance_eq_integral (by fun_prop)] at this
      simpa [integral_id_gaussianReal, Real.coe_toNNReal _ hτ.le] using this
    rw [← ofReal_integral_eq_lintegral_ofReal, h2]
    · exact (memLp_id_gaussianReal (μ := 0) (v := τ.toNNReal) 2).integrable_norm_pow' |>.mono'
        (by fun_prop) (Eventually.of_forall fun x => by simp [norm_pow])
    · exact Eventually.of_forall fun x => sq_nonneg x
  calc ∫⁻ v, ENNReal.ofReal (‖WithLp.toLp 2 v‖ ^ 2) ∂(Measure.pi fun _ : Fin d => gaussianReal 0 τ.toNNReal)
      = ∫⁻ v, ∑ j : Fin d, ENNReal.ofReal (v j ^ 2) ∂(Measure.pi fun _ : Fin d => gaussianReal 0 τ.toNNReal) := by
        refine lintegral_congr fun v => ?_
        rw [EuclideanSpace.norm_sq_eq, ENNReal.ofReal_sum_of_nonneg (fun j _ => by positivity)]
        simp [Real.norm_eq_abs, sq_abs]
    _ = ∑ j : Fin d, ENNReal.ofReal τ := by
        rw [lintegral_finsetSum _ (fun j _ => by fun_prop)]
        exact Finset.sum_congr rfl fun j _ => hj j
    _ = ENNReal.ofReal (d * τ) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]

/-- **Subgoal** (Lemma C.1): `P_s 1 = 1` for `s > 0`. -/
theorem heatSemigroup_one {s : ℝ} (hs : 0 < s) (y : Rd d) :
    brownianHitting.heatSemigroup d s (fun _ => 1) y = 1 := by
  have := appendix_B.isProbabilityMeasure_incLaw (d := d) hs
  have h1 : ∫⁻ u, ENNReal.ofReal (heatKernel d s u) = 1 := by
    have h := this.measure_univ
    rwa [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h
  unfold brownianHitting.heatSemigroup
  simp only [mul_one]
  rw [lintegral_sub_right_eq_self (fun z => ENNReal.ofReal (heatKernel d s z)) y, h1]

/-- **Subgoal** (Lemma C.1, Gaussian moment bound): `∫ p_τ(u) |u|^{2r} du ≤ C τ^r` for
`0 ≤ r ≤ 2`, `C = 64 · 16^{d/2}`. -/
theorem lintegral_sq_rpow_le {τ r : ℝ} (hτ : 0 < τ) (hr0 : 0 ≤ r) (hr2 : r ≤ 2) :
    ∫⁻ u, ENNReal.ofReal (heatKernel d τ u) * ENNReal.ofReal (‖u‖ ^ 2) ^ r ≤
      ENNReal.ofReal (64 * 16 ^ ((d : ℝ) / 2) * τ ^ r) := by
  have h := appendix_B.lintegral_qvReward_le (d := d) hτ hr0 hr2 (h := fun _ => 1) measurable_const 0
  simp only [mul_one, ENNReal.one_rpow] at h
  refine h.trans (le_of_eq ?_)
  rw [setLIntegral_congr_fun measurableSet_Ioc (fun s hs => heatSemigroup_one hs.1 0)]
  rw [setLIntegral_const, Real.volume_Ioc, one_mul, sub_zero, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [show r = (r - 1) + 1 by ring, Real.rpow_add hτ, Real.rpow_one]
  ring_nf


variable {g : Rd d → ℝ}

/-- **Subgoal** (Lemma C.1): the left-endpoint quadratic reward `Φ_τ(y, u) = |u|² |g(y)|`, so that
the interval reward is `|Δ_i B|² |g(b_i)|`. -/
def leftQvReward (g : Rd d → ℝ) (_τ : ℝ) (q : Rd d × Rd d) : ℝ≥0∞ :=
  ENNReal.ofReal (‖q.2‖ ^ 2) * ‖g q.1‖ₑ

/-- **Subgoal** (Lemma C.1): the left-endpoint quadratic reward is Borel. -/
theorem measurable_leftQvReward (hg : Measurable g) (τ : ℝ) : Measurable (leftQvReward g τ) := by
  unfold leftQvReward; fun_prop

/-- **Subgoal** (Lemma C.1, conditional mean of `D_i`): for `g ≥ 0` the truncated conditional mean
of `|Δ_i B|² g(b_i)` given `𝓕_{t_i}` is at most `d Δt_i g(b_i)`. -/
theorem truncMean_le (hg : Measurable g) (hg0 : ∀ z, 0 ≤ g z) (π : Partition T) (i : Fin π.m)
    (ω : CanonicalWienerSpace d T) :
    appendix_B.truncMean (leftQvReward g) π i ω ≤
      d * (π.right i - π.left i) * g (CanonicalWienerSpace.B (π.left i) ω) := by
  have hτ : 0 < π.right i - π.left i := sub_pos.2 (π.left_lt_right i)
  have := appendix_B.isProbabilityMeasure_incLaw (d := d) hτ
  set y := CanonicalWienerSpace.B (π.left i) ω
  have hm : Measurable fun u : Rd d =>
      appendix_B.truncReward (leftQvReward g) (π.right i - π.left i) (y, u) :=
    (appendix_B.measurable_truncReward (measurable_leftQvReward hg) _).comp measurable_prodMk_left
  rw [← ENNReal.ofReal_le_ofReal_iff (by have := hg0 y; positivity)]
  unfold appendix_B.truncMean
  rw [ofReal_integral_eq_lintegral_ofReal]
  · calc ∫⁻ u, ENNReal.ofReal (appendix_B.truncReward (leftQvReward g) (π.right i - π.left i) (y, u))
          ∂appendix_B.incLaw d (π.right i - π.left i)
        ≤ ∫⁻ u, ENNReal.ofReal (g y) * ENNReal.ofReal (‖u‖ ^ 2)
          ∂appendix_B.incLaw d (π.right i - π.left i) := by
          refine lintegral_mono fun u => ?_
          unfold appendix_B.truncReward
          rw [ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _))]
          refine (min_le_left _ _).trans (le_of_eq ?_)
          simp only [leftQvReward, Real.enorm_of_nonneg (hg0 y)]
          rw [mul_comm]
      _ = ENNReal.ofReal (d * (π.right i - π.left i) * g y) := by
          rw [lintegral_const_mul _ (by fun_prop), lintegral_sq_incLaw hτ,
            ← ENNReal.ofReal_mul (hg0 y)]
          congr 1; ring
  · exact Integrable.of_bound hm.aestronglyMeasurable 1 (Eventually.of_forall fun u => by
      rw [Real.norm_eq_abs, abs_of_nonneg (appendix_B.truncReward_nonneg _ _)]
      exact appendix_B.truncReward_le_one _ _)
  · exact Eventually.of_forall fun u => appendix_B.truncReward_nonneg _ _

/-- **Subgoal** (Lemma C.1, `E_x|D_i|^r` bound): independence of increments and the Gaussian
moment bound, `E_x (|Δ_i B|² |g(b_i)|)^r ≤ C (Δt_i)^r E_x |g(b_i)|^r`. -/
theorem lintegral_reward_rpow_le (hg : Measurable g) (x : Rd d) (π : Partition T) (i : Fin π.m)
    {r : ℝ} (hr0 : 0 ≤ r) (hr2 : r ≤ 2) :
    ∫⁻ ω, appendix_B.reward (leftQvReward g) π i ω ^ r ∂CanonicalWienerSpace.P (T := T) x ≤
      ENNReal.ofReal (64 * 16 ^ ((d : ℝ) / 2) * (π.right i - π.left i) ^ r) *
        ∫⁻ ω, ‖g (CanonicalWienerSpace.B (π.left i) ω)‖ₑ ^ r ∂CanonicalWienerSpace.P (T := T) x := by
  have hl : π.left i ∈ Icc 0 T := π.t_mem _
  have hr : π.right i ∈ Icc 0 T := π.t_mem _
  have hlt := π.left_lt_right i
  have hτ : 0 < π.right i - π.left i := sub_pos.2 hlt
  unfold appendix_B.reward
  rw [appendix_B.lintegral_past_increment x hl.1 hlt hr.2
    (itoL2.measurable_B_naturalSigma hl le_rfl)
    (Φ := fun q => leftQvReward g (π.right i - π.left i) q ^ r)
    ((measurable_leftQvReward hg _).pow_const r)]
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun ω => ?_
  calc ∫⁻ u, ENNReal.ofReal (heatKernel d (π.right i - π.left i) u) *
        leftQvReward g (π.right i - π.left i) (CanonicalWienerSpace.B (π.left i) ω, u) ^ r
      = ‖g (CanonicalWienerSpace.B (π.left i) ω)‖ₑ ^ r * ∫⁻ u,
          ENNReal.ofReal (heatKernel d (π.right i - π.left i) u) * ENNReal.ofReal (‖u‖ ^ 2) ^ r := by
        rw [← lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hr0 enorm_ne_top)]
        refine lintegral_congr fun u => ?_
        simp only [leftQvReward]
        rw [ENNReal.mul_rpow_of_nonneg _ _ hr0]; ring
    _ ≤ ‖g (CanonicalWienerSpace.B (π.left i) ω)‖ₑ ^ r *
          ENNReal.ofReal (64 * 16 ^ ((d : ℝ) / 2) * (π.right i - π.left i) ^ r) :=
        mul_le_mul' le_rfl (lintegral_sq_rpow_le hτ hr0 hr2)
    _ = _ := mul_comm _ _

/-- **Subgoal** (Lemma C.1, martingale step, alternative route): for `1 ≤ r ≤ 2`, `π` with eq. (16), `M₂ < ∞`
and `g ∈ L^r` Borel, outside a polar set, almost surely
`∑_{i ≥ 1} |Δ_i B|² |g(b_i)| - ∑_{i ≥ 1} m_i → 0` (`m_i` the truncated conditional means). The
moment sum `∑_n ∑_i E_x Y_i^r` is bounded as in the paper (`Δt_i ≤ M₂ Δt_{i-1}` and eq. (38) for the
right-endpoint time rewards), but the martingale moment inequality is replaced by the truncation and
`L²`-orthogonality argument of the alternative proof of Theorem 5.2 (`ae_tendsto_sum_reward_sub_truncMean`). -/
theorem exists_polar_ae_tendsto_fluct (hT : 0 < T) {r : ℝ} (hr1 : 1 ≤ r) (hr2 : r ≤ 2)
    {π : ℕ → Partition T} (hπ : MeshSummable π r) (hM : BddAbove (successiveRatioBound.ratios π))
    (hg : Measurable g) (hgr : ∫⁻ z, ‖g z‖ₑ ^ r ≠ ∞) :
    ∃ E : Set (Rd d), IsBrownianPolar d T E ∧ ∀ x ∉ E,
      ∀ᵐ ω ∂CanonicalWienerSpace.P (T := T) x,
        Tendsto (fun n => ∑ i ∈ Finset.univ.filter (fun i : Fin (π (n + 1)).m => 1 ≤ i.val),
            (appendix_B.reward (leftQvReward g) (π (n + 1)) i ω).toReal -
          ∑ i ∈ Finset.univ.filter (fun i : Fin (π (n + 1)).m => 1 ≤ i.val),
            appendix_B.truncMean (leftQvReward g) (π (n + 1)) i ω) atTop (𝓝 0) := by
  obtain ⟨E, hE, hU⟩ :=
    appendix_B.exists_polar_setLIntegral_heatSemigroup_lt_top T (hg.enorm.pow_const r) hgr
  refine ⟨E, hE, fun x hx => ?_⟩
  set M := successiveRatioBound π with hMdef
  have hM0 : 0 ≤ M := successiveRatioBound.nonneg π
  set I := ∫⁻ s in Ioc 0 (16 * T), brownianHitting.heatSemigroup d s (fun z => ‖g z‖ₑ ^ r) x
  have hI : I ≠ ∞ := (hU (16 * T) (by positivity) x hx).ne
  set c : ℝ := 64 * 16 ^ ((d : ℝ) / 2) with hcdef
  have hc : 0 ≤ c := by positivity
  set A : ℝ≥0∞ := ENNReal.ofReal (c * T) * ‖g x‖ₑ ^ r with hA
  set Bk : ℝ≥0∞ := ENNReal.ofReal (c * M ^ r * (32 * (16 ^ ((d : ℝ) / 2) / 8))) *
    (ENNReal.ofReal (16 ^ ((d : ℝ) / 2)) * I) with hBk
  have hK : A + Bk ≠ ∞ := ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.rpow_ne_top_of_nonneg (by linarith) enorm_ne_top),
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hI)⟩
  have hP := CanonicalWienerSpace.isProbabilityMeasure_P (T := T) x
  have hB0 := brownianHitting.ae_B_zero (T := T) hT.le x
  have hbound : ∀ k, 1 ≤ k → ∑ i, ∫⁻ ω, appendix_B.reward (leftQvReward g) (π k) i ω ^ r
      ∂CanonicalWienerSpace.P (T := T) x ≤ ENNReal.ofReal (1 * (π k).mesh ^ (r - 1)) * (A + Bk) := by
    intro k hk
    have hmesh := appendix_B.mesh_pos hT (π k)
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin (π k).m => 1 ≤ i.val)]
    calc _ ≤ ENNReal.ofReal ((π k).mesh ^ (r - 1)) * Bk + ENNReal.ofReal ((π k).mesh ^ (r - 1)) * A :=
          add_le_add ?_ ?_
      _ = _ := by rw [one_mul]; ring
    · calc ∑ i ∈ Finset.univ.filter (fun i : Fin (π k).m => 1 ≤ i.val),
            ∫⁻ ω, appendix_B.reward (leftQvReward g) (π k) i ω ^ r ∂CanonicalWienerSpace.P (T := T) x
          ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin (π k).m => 1 ≤ i.val), ENNReal.ofReal (c * M ^ r) *
              (fun j => ∫⁻ ω, appendix_B.reward (appendix_B.timeReward g) (π k) j ω ^ r
                ∂CanonicalWienerSpace.P (T := T) x) (successiveRatioBound.prev (π k) i) := by
            refine Finset.sum_le_sum fun i hi => ?_
            have hi' : 1 ≤ i.val := (Finset.mem_filter.1 hi).2
            have hj := successiveRatioBound.right_prev (π k) i hi'
            have hgap := successiveRatioBound.gap_le π hM hk i hi'
            have hτj := sub_pos.2 ((π k).left_lt_right (successiveRatioBound.prev (π k) i))
            refine (lintegral_reward_rpow_le hg x (π k) i (by linarith) hr2).trans ?_
            have h1 : ENNReal.ofReal (c * ((π k).right i - (π k).left i) ^ r) ≤
                ENNReal.ofReal (c * M ^ r) *
                  ENNReal.ofReal ((π k).right (successiveRatioBound.prev (π k) i) - (π k).left (successiveRatioBound.prev (π k) i)) ^ r := by
              rw [ENNReal.ofReal_rpow_of_nonneg hτj.le (by linarith), ← ENNReal.ofReal_mul (by positivity)]
              refine ENNReal.ofReal_le_ofReal ?_
              have h2 := Real.rpow_le_rpow (sub_pos.2 ((π k).left_lt_right i)).le hgap
                (by linarith : (0 : ℝ) ≤ r)
              rw [Real.mul_rpow hM0 hτj.le] at h2
              calc c * ((π k).right i - (π k).left i) ^ r ≤
                  c * (M ^ r * ((π k).right (successiveRatioBound.prev (π k) i) - (π k).left (successiveRatioBound.prev (π k) i)) ^ r) :=
                    mul_le_mul_of_nonneg_left h2 hc
                _ = _ := by ring
            refine (mul_le_mul' h1 le_rfl).trans (le_of_eq ?_)
            rw [mul_assoc, ← lintegral_const_mul' _ _
              (ENNReal.rpow_ne_top_of_nonneg (by linarith) ENNReal.ofReal_ne_top)]
            congr 1
            refine lintegral_congr fun ω => ?_
            rw [appendix_B.reward_timeReward, ENNReal.mul_rpow_of_nonneg _ _ (by linarith), hj]
        _ = ENNReal.ofReal (c * M ^ r) * ∑ i ∈ Finset.univ.filter (fun i : Fin (π k).m => 1 ≤ i.val),
              (fun j => ∫⁻ ω, appendix_B.reward (appendix_B.timeReward g) (π k) j ω ^ r
                ∂CanonicalWienerSpace.P (T := T) x) (successiveRatioBound.prev (π k) i) := (Finset.mul_sum _ _ _).symm
        _ ≤ ENNReal.ofReal (c * M ^ r) * ∑ j, ∫⁻ ω, appendix_B.reward (appendix_B.timeReward g) (π k) j ω ^ r
                ∂CanonicalWienerSpace.P (T := T) x :=
            mul_le_mul' le_rfl (successiveRatioBound.sum_prev_le (π k) (fun j => ∫⁻ ω, appendix_B.reward (appendix_B.timeReward g) (π k) j ω ^ r
                ∂CanonicalWienerSpace.P (T := T) x) fun _ => zero_le)
        _ ≤ ENNReal.ofReal (c * M ^ r) * (ENNReal.ofReal (32 * (16 ^ ((d : ℝ) / 2) / 8) * (π k).mesh ^ (r - 1)) *
              (ENNReal.ofReal (16 ^ ((d : ℝ) / 2)) * I)) := by
            refine mul_le_mul' le_rfl ?_
            refine appendix_B.sum_lintegral_reward_le (Φ := fun τ q => appendix_B.timeReward g τ q ^ r)
              x (π k) hr1 (by positivity) (hg.enorm.pow_const r)
              (fun τ => (appendix_B.measurable_timeReward hg τ).pow_const r) (fun τ hτ y => ?_)
            have h := appendix_B.lintegral_timeReward_le (d := d) hτ (by linarith : (0 : ℝ) ≤ r)
              hg.enorm y
            show ∫⁻ u, _ * (ENNReal.ofReal τ * ‖g (y + u)‖ₑ) ^ r ≤ _
            exact le_of_le_of_eq h (by congr 2; ring)
        _ = _ := by
            have h3 : ENNReal.ofReal (c * M ^ r) *
                ENNReal.ofReal (32 * (16 ^ ((d : ℝ) / 2) / 8) * (π k).mesh ^ (r - 1)) =
                ENNReal.ofReal ((π k).mesh ^ (r - 1)) *
                  ENNReal.ofReal (c * M ^ r * (32 * (16 ^ ((d : ℝ) / 2) / 8))) := by
              rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
              congr 1; ring
            rw [hBk, ← mul_assoc, h3, mul_assoc]
    · calc ∑ i ∈ Finset.univ.filter (fun i : Fin (π k).m => ¬ 1 ≤ i.val),
            ∫⁻ ω, appendix_B.reward (leftQvReward g) (π k) i ω ^ r ∂CanonicalWienerSpace.P (T := T) x
          ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin (π k).m => ¬ 1 ≤ i.val),
              ENNReal.ofReal ((π k).mesh ^ (r - 1)) * A := by
            refine Finset.sum_le_sum fun i hi => ?_
            have hi0 : i.val = 0 := by simp at hi; omega
            have hl0 : (π k).left i = 0 := by
              unfold Partition.left
              rw [show i.castSucc = 0 from Fin.ext (by simp [hi0]), (π k).t_zero]
            refine (lintegral_reward_rpow_le hg x (π k) i (by linarith) hr2).trans ?_
            have hE : ∫⁻ ω, ‖g (CanonicalWienerSpace.B ((π k).left i) ω)‖ₑ ^ r
                ∂CanonicalWienerSpace.P (T := T) x = ‖g x‖ₑ ^ r := by
              rw [hl0, lintegral_congr_ae (hB0.mono fun ω hω => by rw [hω]), lintegral_const,
                measure_univ, mul_one]
            rw [hE, hA, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
            refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
            have hτ := sub_pos.2 ((π k).left_lt_right i)
            have hΔ : (π k).right i - (π k).left i ≤ (π k).mesh := (π k).gap_le_mesh i
            have hΔT : (π k).right i - (π k).left i ≤ T := by
              have := ((π k).t_mem i.succ).2
              have := ((π k).t_mem i.castSucc).1
              unfold Partition.right Partition.left; linarith
            have hsplit : ((π k).right i - (π k).left i) ^ r =
                ((π k).right i - (π k).left i) ^ (r - 1) * ((π k).right i - (π k).left i) := by
              rw [← Real.rpow_add_one hτ.ne']; ring_nf
            rw [hsplit]
            calc c * (((π k).right i - (π k).left i) ^ (r - 1) * ((π k).right i - (π k).left i))
                ≤ c * ((π k).mesh ^ (r - 1) * T) :=
                  mul_le_mul_of_nonneg_left (mul_le_mul (Real.rpow_le_rpow hτ.le hΔ (by linarith))
                    hΔT hτ.le (by positivity)) hc
              _ = (π k).mesh ^ (r - 1) * (c * T) := by ring
        _ ≤ ENNReal.ofReal ((π k).mesh ^ (r - 1)) * A := by
            rw [Finset.sum_const]
            have hcard : (Finset.univ.filter fun i : Fin (π k).m => ¬ 1 ≤ i.val).card ≤ 1 :=
              Finset.card_le_one.2 fun a ha b hb => by simp at ha hb; ext; omega
            calc _ ≤ 1 • (ENNReal.ofReal ((π k).mesh ^ (r - 1)) * A) := nsmul_le_nsmul_left zero_le hcard
              _ = _ := one_nsmul _
  have hπ' : MeshSummable (fun n => π (n + 1)) r := (summable_nat_add_iff 1).2 hπ
  have hsum : ∑' n, ∑ i, ∫⁻ ω, appendix_B.reward (leftQvReward g) (π (n + 1)) i ω ^ r
      ∂CanonicalWienerSpace.P (T := T) x ≠ ∞ := by
    refine ne_top_of_le_ne_top (ENNReal.mul_ne_top
      (appendix_B.tsum_ofReal_mesh_rpow_ne_top hπ' zero_le_one) hK) ?_
    rw [← ENNReal.tsum_mul_right]
    exact ENNReal.tsum_le_tsum fun n => hbound (n + 1) (by omega)
  exact appendix_B.ae_tendsto_sum_reward_sub_truncMean (measurable_leftQvReward hg) x
    (fun n => π (n + 1)) hr1 hr2 hsum (fun n => Finset.univ.filter fun i => 1 ≤ i.val)


end lemma_C_1

variable {d : ℕ} {T : ℝ}

/-- **Lemma C.1** (v3, Appendix C, eq. (42), endpoint estimates for Brownian paths). Let
`1 < p < ∞`, let `π` satisfy eq. (16) with `r = min(p, 2)`, and suppose that
`M₂ := sup_{n, 1 ≤ i < m(n)} Δt_i^n / Δt_{i-1}^n < ∞`. For each fixed nonnegative finite-valued Borel
function `g ∈ L^p(ℝ^d)` there exists a polar set of starting points outside which, almost surely,
`limsup_n ∑_{i ≥ 1} |Δ_i^n B|² (g(b_i^n) + g(b_{i+1}^n)) ≤ d (1 + M₂) ∫_0^T g(B(s)) ds`.

The real `limsup` is stated together with eventual boundedness of the sums, so it is the genuine
limit superior. `d ≥ 1` is explicit (as in Theorem 5.2). Proof: the right-endpoint terms by eq. (20)
of Theorem 5.2; the left-endpoint terms by the martingale step
(`lemma_C_1.exists_polar_ae_tendsto_fluct`, applied to `g 1_{B̄(0,R)} ∈ L^r`, `R ∈ ℕ`), the bound
`E[|Δ_i B|² g(b_i) | 𝓕_{t_i}] ≤ d Δt_i g(b_i)`, `∑_{i ≥ 1} Δt_i g(b_i) ≤ M₂ ∑_{i ≥ 0} Δt_i g(b_{i+1})` and
eq. (19); localization to balls by boundedness of the path. -/
theorem lemma_C_1 (hd : 0 < d) (hT : 0 < T) {p : ℝ} (hp : 1 < p) {π : ℕ → Partition T}
    (hπ : MeshSummable π (min p 2)) (hM : BddAbove (successiveRatioBound.ratios π))
    {g : Rd d → ℝ} (hm : Measurable g) (hg0 : ∀ z, 0 ≤ g z) (hg : MemLp g (ENNReal.ofReal p)) :
    ∃ E : Set (Rd d), IsBrownianPolar d T E ∧ ∀ x ∉ E,
      ∀ᵐ ω ∂CanonicalWienerSpace.P (T := T) x,
        IsBoundedUnder (· ≤ ·) atTop (fun n =>
          ∑ i ∈ Finset.univ.filter (fun i : Fin (π n).m => 1 ≤ i.val),
            ‖CanonicalWienerSpace.B ((π n).right i) ω - CanonicalWienerSpace.B ((π n).left i) ω‖ ^ 2 *
              (g (CanonicalWienerSpace.B ((π n).left i) ω) +
                g (CanonicalWienerSpace.B ((π n).right i) ω))) ∧
        limsup (fun n => ∑ i ∈ Finset.univ.filter (fun i : Fin (π n).m => 1 ≤ i.val),
            ‖CanonicalWienerSpace.B ((π n).right i) ω - CanonicalWienerSpace.B ((π n).left i) ω‖ ^ 2 *
              (g (CanonicalWienerSpace.B ((π n).left i) ω) +
                g (CanonicalWienerSpace.B ((π n).right i) ω))) atTop ≤
          d * (1 + successiveRatioBound π) * ∫ s in (0 : ℝ)..T, g (CanonicalWienerSpace.B s ω) := by
  have hr1 : 1 < min p 2 := lt_min hp one_lt_two
  have hr2 : min p 2 ≤ 2 := min_le_right _ _
  have hr0 : (0 : ℝ) < min p 2 := by linarith
  have hh : ∀ R : ℝ, MemLp ((Metric.closedBall (0 : Rd d) R).indicator g) (ENNReal.ofReal p) :=
    fun R => hg.indicator (measurableSet_closedBall : MeasurableSet (Metric.closedBall (0 : Rd d) R)).nullMeasurableSet
  obtain ⟨E₁, hE₁, H₁⟩ := theorem_5_2 hd hT hp hπ hm hh
  have hmR : ∀ R : ℕ, Measurable ((Metric.closedBall (0 : Rd d) R).indicator g) := fun R =>
    hm.indicator measurableSet_closedBall
  have hnR : ∀ (R : ℕ) z, 0 ≤ (Metric.closedBall (0 : Rd d) R).indicator g z := fun R z =>
    indicator_nonneg (fun z _ => hg0 z) z
  have hgR : ∀ R : ℕ,
      ∫⁻ z, ‖(Metric.closedBall (0 : Rd d) R).indicator g z‖ₑ ^ (min p 2) ≠ ∞ := by
    intro R
    have hLp : MemLp ((Metric.closedBall (0 : Rd d) R).indicator g) (ENNReal.ofReal (min p 2)) :=
      (hh R).mono_exponent_of_measure_support_ne_top (fun x hx => indicator_of_notMem hx _)
        measure_closedBall_lt_top.ne (ENNReal.ofReal_le_ofReal (min_le_left _ _))
    have h1 := hLp.eLpNorm_lt_top
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal
      (by rw [Ne, ENNReal.ofReal_eq_zero, not_le]; exact hr0) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hr0.le] at h1
    exact ((ENNReal.rpow_lt_top_iff_of_pos (by positivity : (0 : ℝ) < 1 / min p 2)).1 h1).ne
    exact (hmR R).aestronglyMeasurable
  choose E₂ hE₂ H₂ using fun R : ℕ =>
    lemma_C_1.exists_polar_ae_tendsto_fluct hT hr1.le hr2 hπ hM (hmR R) (hgR R)
  refine ⟨E₁ ∪ ⋃ R, E₂ R, appendix_B.isBrownianPolar_union hE₁ (IsBrownianPolar.iUnion hE₂),
    fun x hx => ?_⟩
  simp only [mem_union, mem_iUnion, not_or, not_exists] at hx
  filter_upwards [H₁ x hx.1, ae_all_iff.2 fun R => H₂ R x (hx.2 R)] with ω h1 h2
  obtain ⟨-, -, h19, h20⟩ := h1
  set M := successiveRatioBound π with hMdef
  have hM0 : 0 ≤ M := successiveRatioBound.nonneg π
  set I := ∫ s in (0 : ℝ)..T, g (CanonicalWienerSpace.B s ω) with hIdef
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (appendix_B.continuousOn_path ω)
  set R0 : ℕ := ⌈C⌉₊ with hR0def
  have hR0 : ∀ s ∈ Icc 0 T, ‖CanonicalWienerSpace.B s ω‖ ≤ R0 := fun s hs =>
    (hC s hs).trans (Nat.le_ceil C)
  have hpt : ∀ s ∈ Icc 0 T, (Metric.closedBall (0 : Rd d) R0).indicator g
      (CanonicalWienerSpace.B s ω) = g (CanonicalWienerSpace.B s ω) := fun s hs =>
    indicator_of_mem (mem_closedBall_zero_iff.2 (hR0 s hs)) _
  have hfilt : ∀ n, Finset.univ.filter (fun i : Fin (π n).m => (π n).right i ≤ T) =
      Finset.univ := fun n => Finset.filter_true_of_mem fun i _ => ((π n).t_mem _).2
  have hW := (h19.tendsto_at (right_mem_Icc.2 hT.le)).comp (tendsto_add_atTop_nat 1)
  have hRr := (h20.tendsto_at (right_mem_Icc.2 hT.le)).comp (tendsto_add_atTop_nat 1)
  simp only [hfilt, Function.comp_def] at hW hRr
  have hu := ((h2 R0).add (hW.const_mul ((d : ℝ) * M))).add hRr
  have hL : (0 : ℝ) + d * M * I + d * I = d * (1 + M) * I := by ring
  rw [hL] at hu
  have hev : ∀ n, (∑ i ∈ Finset.univ.filter (fun i : Fin (π (n + 1)).m => 1 ≤ i.val),
      ‖CanonicalWienerSpace.B ((π (n + 1)).right i) ω -
          CanonicalWienerSpace.B ((π (n + 1)).left i) ω‖ ^ 2 *
        (g (CanonicalWienerSpace.B ((π (n + 1)).left i) ω) +
          g (CanonicalWienerSpace.B ((π (n + 1)).right i) ω))) ≤
      (∑ i ∈ Finset.univ.filter (fun i : Fin (π (n + 1)).m => 1 ≤ i.val),
          (appendix_B.reward (lemma_C_1.leftQvReward ((Metric.closedBall (0 : Rd d) R0).indicator g))
            (π (n + 1)) i ω).toReal -
        ∑ i ∈ Finset.univ.filter (fun i : Fin (π (n + 1)).m => 1 ≤ i.val),
          appendix_B.truncMean (lemma_C_1.leftQvReward ((Metric.closedBall (0 : Rd d) R0).indicator g))
            (π (n + 1)) i ω) +
      d * M * (∑ i, ((π (n + 1)).right i - (π (n + 1)).left i) *
          g (CanonicalWienerSpace.B ((π (n + 1)).right i) ω)) +
      ∑ i, ‖CanonicalWienerSpace.B ((π (n + 1)).right i) ω -
          CanonicalWienerSpace.B ((π (n + 1)).left i) ω‖ ^ 2 *
        g (CanonicalWienerSpace.B ((π (n + 1)).right i) ω) := by
    intro n
    have hk : 1 ≤ n + 1 := by omega
    have e1 : (∑ i ∈ Finset.univ.filter (fun i : Fin (π (n + 1)).m => 1 ≤ i.val),
        ‖CanonicalWienerSpace.B ((π (n + 1)).right i) ω -
            CanonicalWienerSpace.B ((π (n + 1)).left i) ω‖ ^ 2 *
          (g (CanonicalWienerSpace.B ((π (n + 1)).left i) ω) +
            g (CanonicalWienerSpace.B ((π (n + 1)).right i) ω))) =
        (∑ i ∈ Finset.univ.filter (fun i : Fin (π (n + 1)).m => 1 ≤ i.val),
          ‖CanonicalWienerSpace.B ((π (n + 1)).right i) ω -
            CanonicalWienerSpace.B ((π (n + 1)).left i) ω‖ ^ 2 *
          g (CanonicalWienerSpace.B ((π (n + 1)).left i) ω)) +
        ∑ i ∈ Finset.univ.filter (fun i : Fin (π (n + 1)).m => 1 ≤ i.val),
          ‖CanonicalWienerSpace.B ((π (n + 1)).right i) ω -
            CanonicalWienerSpace.B ((π (n + 1)).left i) ω‖ ^ 2 *
          g (CanonicalWienerSpace.B ((π (n + 1)).right i) ω) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => mul_add _ _ _
    have e2 : (∑ i ∈ Finset.univ.filter (fun i : Fin (π (n + 1)).m => 1 ≤ i.val),
          ‖CanonicalWienerSpace.B ((π (n + 1)).right i) ω -
            CanonicalWienerSpace.B ((π (n + 1)).left i) ω‖ ^ 2 *
          g (CanonicalWienerSpace.B ((π (n + 1)).right i) ω)) ≤
        ∑ i, ‖CanonicalWienerSpace.B ((π (n + 1)).right i) ω -
            CanonicalWienerSpace.B ((π (n + 1)).left i) ω‖ ^ 2 *
          g (CanonicalWienerSpace.B ((π (n + 1)).right i) ω) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun i _ _ => mul_nonneg (sq_nonneg _) (hg0 _))
    have e3 : (∑ i ∈ Finset.univ.filter (fun i : Fin (π (n + 1)).m => 1 ≤ i.val),
          ‖CanonicalWienerSpace.B ((π (n + 1)).right i) ω -
            CanonicalWienerSpace.B ((π (n + 1)).left i) ω‖ ^ 2 *
          g (CanonicalWienerSpace.B ((π (n + 1)).left i) ω)) =
        ∑ i ∈ Finset.univ.filter (fun i : Fin (π (n + 1)).m => 1 ≤ i.val),
          (appendix_B.reward (lemma_C_1.leftQvReward ((Metric.closedBall (0 : Rd d) R0).indicator g))
            (π (n + 1)) i ω).toReal := by
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [appendix_B.reward, lemma_C_1.leftQvReward]
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg _), toReal_enorm, Real.norm_eq_abs,
        abs_of_nonneg (hnR R0 _), hpt ((π (n + 1)).left i) ((π (n + 1)).t_mem _)]
    have e4 : (∑ i ∈ Finset.univ.filter (fun i : Fin (π (n + 1)).m => 1 ≤ i.val),
          appendix_B.truncMean (lemma_C_1.leftQvReward ((Metric.closedBall (0 : Rd d) R0).indicator g))
            (π (n + 1)) i ω) ≤
        d * M * (∑ i, ((π (n + 1)).right i - (π (n + 1)).left i) *
          g (CanonicalWienerSpace.B ((π (n + 1)).right i) ω)) := by
      calc _ ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin (π (n + 1)).m => 1 ≤ i.val),
            (d : ℝ) * ((π (n + 1)).right i - (π (n + 1)).left i) *
              g (CanonicalWienerSpace.B ((π (n + 1)).left i) ω) :=
            Finset.sum_le_sum fun i _ => (lemma_C_1.truncMean_le (hmR R0) (hnR R0) _ i ω).trans
              (le_of_eq (by rw [hpt ((π (n + 1)).left i) ((π (n + 1)).t_mem _)]))
        _ ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin (π (n + 1)).m => 1 ≤ i.val),
            (d : ℝ) * M * ((fun j => ((π (n + 1)).right j - (π (n + 1)).left j) *
              g (CanonicalWienerSpace.B ((π (n + 1)).right j) ω)) (successiveRatioBound.prev (π (n + 1)) i)) := by
            refine Finset.sum_le_sum fun i hi => ?_
            have hi' : 1 ≤ i.val := (Finset.mem_filter.1 hi).2
            have hgap := successiveRatioBound.gap_le π hM hk i hi'
            simp only
            calc (d : ℝ) * ((π (n + 1)).right i - (π (n + 1)).left i) *
                  g (CanonicalWienerSpace.B ((π (n + 1)).left i) ω)
                ≤ d * (M * ((π (n + 1)).right (successiveRatioBound.prev (π (n + 1)) i) -
                    (π (n + 1)).left (successiveRatioBound.prev (π (n + 1)) i))) *
                  g (CanonicalWienerSpace.B ((π (n + 1)).left i) ω) :=
                  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hgap (Nat.cast_nonneg d))
                    (hg0 _)
              _ = _ := by rw [successiveRatioBound.right_prev _ i hi']; ring
        _ = (d : ℝ) * M * ∑ i ∈ Finset.univ.filter (fun i : Fin (π (n + 1)).m => 1 ≤ i.val),
            (fun j => ((π (n + 1)).right j - (π (n + 1)).left j) *
              g (CanonicalWienerSpace.B ((π (n + 1)).right j) ω)) (successiveRatioBound.prev (π (n + 1)) i) :=
            (Finset.mul_sum _ _ _).symm
        _ ≤ _ := mul_le_mul_of_nonneg_left (successiveRatioBound.sum_prev_le (π (n + 1))
            (fun j => ((π (n + 1)).right j - (π (n + 1)).left j) *
              g (CanonicalWienerSpace.B ((π (n + 1)).right j) ω))
            fun j => mul_nonneg (sub_pos.2 ((π (n + 1)).left_lt_right j)).le (hg0 _))
            (mul_nonneg (Nat.cast_nonneg d) hM0)
    rw [e1]
    linarith [e2, e3, e4]
  have hS0 : ∀ n, 0 ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin (π n).m => 1 ≤ i.val),
      ‖CanonicalWienerSpace.B ((π n).right i) ω - CanonicalWienerSpace.B ((π n).left i) ω‖ ^ 2 *
        (g (CanonicalWienerSpace.B ((π n).left i) ω) +
          g (CanonicalWienerSpace.B ((π n).right i) ω)) := fun n =>
    Finset.sum_nonneg fun i _ => mul_nonneg (sq_nonneg _) (add_nonneg (hg0 _) (hg0 _))
  have hbd : ∀ ε > 0, ∀ᶠ n in atTop,
      (∑ i ∈ Finset.univ.filter (fun i : Fin (π n).m => 1 ≤ i.val),
        ‖CanonicalWienerSpace.B ((π n).right i) ω - CanonicalWienerSpace.B ((π n).left i) ω‖ ^ 2 *
          (g (CanonicalWienerSpace.B ((π n).left i) ω) +
            g (CanonicalWienerSpace.B ((π n).right i) ω))) ≤ d * (1 + M) * I + ε := by
    intro ε hε
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hu.eventually (Iic_mem_nhds (lt_add_of_pos_right _ hε)))
    refine eventually_atTop.2 ⟨N + 1, fun n hn => ?_⟩
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    exact (hev k).trans (Set.mem_Iic.1 (hN k (by omega)))
  exact ⟨isBoundedUnder_of_eventually_le (hbd 1 one_pos),
    le_of_forall_pos_le_add fun ε hε =>
      limsup_le_of_le (isCoboundedUnder_le_of_le atTop hS0) (hbd ε hε)⟩

end WeakPathwiseIto
