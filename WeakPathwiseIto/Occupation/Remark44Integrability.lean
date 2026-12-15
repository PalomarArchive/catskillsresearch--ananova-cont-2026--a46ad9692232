/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache-2.0 license as described in file LICENSE.
-/
module

public import Mathlib
public import WeakPathwiseIto.Occupation.DiscreteOccupationDensity
public import WeakPathwiseIto.Occupation.Remark44

/-!
# Remark 4.4 (v3 additions): integrability of the discrete densities

The v3 text of Remark 4.4 justifies the admissible range of exponents: for `d = 1, 2` each
discrete density is bounded with compact support; for `d ≥ 3` a nonzero single-increment density
(hence any nonzero `𝓛^{π_n}_ω`) lies in `L^r`, `1 ≤ r ≤ ∞`, iff `r < d/(d-2)`. It also notes that
the weak-`L^r` hypothesis fails for paths whose range is Lebesgue-null while `tr[ω]_π` is nonzero.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal

namespace WeakPathwiseIto

namespace remark_4_4

variable {d : ℕ}

open discreteOccupationDensity

/-- **Subgoal** (Remark 4.4): the constant `c_d` of (7) is positive. -/
theorem occupationConstant_pos : 0 < occupationConstant d :=
  div_pos two_pos (ENNReal.toReal_pos (measure_ball_pos _ _ one_pos).ne' measure_ball_lt_top.ne)

/-- **Subgoal** (Remark 4.4): `𝓛^{n,i}` for a degenerate increment vanishes. -/
theorem piece_self (a : Rd d) : piece a a = 0 := by
  funext x; simp [piece]

/-- **Subgoal** (Remark 4.4): for `a ≠ b`, `𝓛^{n,i}` is the indicator of the increment ball. -/
theorem piece_eq_indicator {a b : Rd d} (hab : a ≠ b) :
    piece a b = (incrementBall a b).indicator
      (fun x => occupationConstant d * (‖x - a‖ ^ (2 - (d : ℝ)) + ‖x - b‖ ^ (2 - (d : ℝ)))) := by
  funext x; simp only [piece, hab, ite_false]

/-- **Subgoal** (Remark 4.4): increment balls are measurable. -/
theorem measurableSet_incrementBall (a b : Rd d) : MeasurableSet (incrementBall a b) :=
  isClosed_closedBall.measurableSet

/-- **Subgoal** (Remark 4.4): the increment ball lies in a ball about the origin. -/
theorem incrementBall_subset_ball (a b : Rd d) :
    incrementBall a b ⊆ ball 0 (‖midpoint ℝ a b‖ + dist a b / 2 + 1) := fun x hx => by
  rw [incrementBall, mem_closedBall, dist_eq_norm] at hx
  rw [mem_ball_zero_iff]
  calc ‖x‖ = ‖(x - midpoint ℝ a b) + midpoint ℝ a b‖ := by rw [sub_add_cancel]
    _ ≤ ‖x - midpoint ℝ a b‖ + ‖midpoint ℝ a b‖ := norm_add_le _ _
    _ < _ := by linarith

/-- **Subgoal** (Remark 4.4): the radius of the increment ball. -/
theorem dist_midpoint_half (a b : Rd d) : dist (midpoint ℝ a b) a = dist a b / 2 := by
  rw [dist_midpoint_left, Real.norm_two]; ring

/-- **Subgoal** (Remark 4.4): on the increment ball, `|x - a| ≤ |b - a|`. -/
theorem norm_sub_left_le {a b x : Rd d} (hx : x ∈ incrementBall a b) : ‖x - a‖ ≤ dist a b := by
  rw [incrementBall, mem_closedBall] at hx
  calc ‖x - a‖ = dist x a := (dist_eq_norm _ _).symm
    _ ≤ dist x (midpoint ℝ a b) + dist (midpoint ℝ a b) a := dist_triangle _ _ _
    _ ≤ dist a b / 2 + dist a b / 2 := by rw [dist_midpoint_half]; linarith
    _ = dist a b := by ring

/-- **Subgoal** (Remark 4.4): on the increment ball, `|x - b| ≤ |b - a|`. -/
theorem norm_sub_right_le {a b x : Rd d} (hx : x ∈ incrementBall a b) : ‖x - b‖ ≤ dist a b := by
  have hx' : x ∈ incrementBall b a := by
    rw [incrementBall, midpoint_comm, dist_comm]; exact hx
  rw [dist_comm]; exact norm_sub_left_le hx'

/-- **Subgoal** (Remark 4.4, `d ≤ 2`): a single-increment density is bounded. -/
theorem piece_le (hd : d ≤ 2) (a b x : Rd d) :
    piece a b x ≤ occupationConstant d * (2 * dist a b ^ (2 - (d : ℝ))) := by
  have hc : 0 ≤ occupationConstant d := occupationConstant_pos.le
  have he : 0 ≤ 2 - (d : ℝ) := by
    have : (d : ℝ) ≤ 2 := by exact_mod_cast hd
    linarith
  have hR : 0 ≤ occupationConstant d * (2 * dist a b ^ (2 - (d : ℝ))) :=
    mul_nonneg hc (mul_nonneg zero_le_two (Real.rpow_nonneg dist_nonneg _))
  by_cases hab : a = b
  · rw [hab] at hR ⊢; rw [piece_self, Pi.zero_apply]; exact hR
  · rw [piece_eq_indicator hab]
    by_cases hx : x ∈ incrementBall a b
    · rw [indicator_of_mem hx]
      refine mul_le_mul_of_nonneg_left ?_ hc
      have h1 := Real.rpow_le_rpow (norm_nonneg _) (norm_sub_left_le hx) he
      have h2 := Real.rpow_le_rpow (norm_nonneg _) (norm_sub_right_le hx) he
      linarith
    · rw [indicator_of_notMem hx]; exact hR

/-- **Remark 4.4** (`d = 1, 2`): each discrete density `𝓛^{π_n}_ω` is bounded and has compact
support. -/
theorem remark_4_4_bounded_hasCompactSupport (hd : d ≤ 2) {T : ℝ} (π : Partition T)
    (ω : ℝ → Rd d) :
    (∃ C, ∀ x, |discreteOccupationDensity π ω x| ≤ C) ∧
      HasCompactSupport (discreteOccupationDensity π ω) := by
  refine ⟨⟨∑ i : Fin π.m, occupationConstant d *
      (2 * dist (ω (π.left i)) (ω (π.right i)) ^ (2 - (d : ℝ))), fun x => ?_⟩, ?_⟩
  · unfold discreteOccupationDensity
    rw [abs_of_nonneg (Finset.sum_nonneg fun i _ => piece_nonneg _ _ _)]
    exact Finset.sum_le_sum fun i _ => piece_le hd _ _ _
  · refine HasCompactSupport.intro (K := ⋃ i : Fin π.m, incrementBall (ω (π.left i)) (ω (π.right i)))
      (isCompact_iUnion fun i => isCompact_closedBall _ _) fun x hx => ?_
    unfold discreteOccupationDensity
    refine Finset.sum_eq_zero fun i _ => ?_
    have hxi : x ∉ incrementBall (ω (π.left i)) (ω (π.right i)) := fun h =>
      hx (mem_iUnion.2 ⟨i, h⟩)
    by_cases hab : ω (π.left i) = ω (π.right i)
    · rw [hab, piece_self]; rfl
    · rw [piece_eq_indicator hab, indicator_of_notMem hxi]

/-- **Subgoal** (Remark 4.4, `d ≥ 3`, polar coordinates): for `s < d`, `x ↦ |x - y|^{-s}` is
integrable on balls. -/
theorem integrableOn_norm_sub_rpow_neg (hd : 1 ≤ d) (y : Rd d) (R : ℝ) {s : ℝ} (hs : s < d) :
    IntegrableOn (fun x : Rd d => ‖x - y‖ ^ (-s)) (ball 0 R) := by
  have hfin : Module.finrank ℝ (Rd d) = d := finrank_euclideanSpace_fin
  have hg : IntegrableOn (fun z : Rd d => ‖z‖ ^ (-s)) (ball 0 (R + ‖y‖)) := by
    refine integrableOn_ball_of_norm_le_rpow (C := 1) (α := s) (by rw [hfin]; exact hd)
      (by rw [hfin]; exact hs) (Eventually.of_forall fun z => ?_)
      (measurable_norm.pow_const _).aestronglyMeasurable
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), one_mul]
  have hm := measurePreserving_sub_right (volume : Measure (Rd d)) y
  have h := (hm.integrableOn_comp_preimage (measurableEmbedding_subRight y)).2 hg
  refine h.mono_set fun x hx => ?_
  simp only [mem_ball, dist_zero_right, mem_preimage] at hx ⊢
  calc ‖x - y‖ ≤ ‖x‖ + ‖y‖ := norm_sub_le _ _
    _ < R + ‖y‖ := by linarith

/-- **Subgoal** (Remark 4.4, `d ≥ 3`, sufficiency): for `1 ≤ r < d/(d-2)`, a single-increment
density is in `L^r`. -/
theorem memLp_piece (hd : 3 ≤ d) (a b : Rd d) {r : ℝ≥0∞} (hr1 : 1 ≤ r)
    (hr : r < ENNReal.ofReal (d / (d - 2))) : MemLp (piece a b) r := by
  have hrtop : r ≠ ⊤ := ne_top_of_lt hr
  have hr0 : r ≠ 0 := (lt_of_lt_of_le zero_lt_one hr1).ne'
  have hd2 : (0 : ℝ) < d - 2 := by
    have : (3 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hplt : r.toReal < d / (d - 2) := (ENNReal.lt_ofReal_iff_toReal_lt hrtop).1 hr
  have hs : (d - 2) * r.toReal < d := by
    rw [lt_div_iff₀ hd2] at hplt; linarith
  have hterm : ∀ y : Rd d, MemLp (fun x : Rd d => ‖x - y‖ ^ (2 - (d : ℝ))) r
      (volume.restrict (incrementBall a b)) := by
    intro y
    have hmeas : AEStronglyMeasurable (fun x : Rd d => ‖x - y‖ ^ (2 - (d : ℝ)))
        (volume.restrict (incrementBall a b)) :=
      ((measurable_id.sub_const y).norm.pow_const _).aestronglyMeasurable
    refine (integrable_norm_rpow_iff hmeas hr0 hrtop).1 ?_
    have hI := (integrableOn_norm_sub_rpow_neg (by omega) y _ hs).mono_set
      (incrementBall_subset_ball a b)
    refine hI.congr_fun (fun x _ => ?_) (measurableSet_incrementBall a b)
    simp only
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), ← Real.rpow_mul (norm_nonneg _)]
    congr 1; ring
  by_cases hab : a = b
  · rw [hab, piece_self]; exact MemLp.zero
  · rw [piece_eq_indicator hab,
      memLp_indicator_iff_restrict (measurableSet_incrementBall a b).nullMeasurableSet]
    exact ((hterm a).add (hterm b)).const_mul _

/-- **Subgoal** (Remark 4.4, `d ≥ 3`, necessity, homothety): for `s ≥ d` and `m ≠ 0`,
`z ↦ |z|^{-s}` is not integrable on `B̄(m, |m|)`, a ball with `0` on its boundary (it contains
its own image under `z ↦ z/2`, which multiplies the integral by `2^{s-d} ≥ 1`). -/
theorem not_integrableOn_rpow_closedBall (hd : 1 ≤ d) {m : Rd d} (hm : m ≠ 0) {s : ℝ}
    (hs : (d : ℝ) ≤ s) : ¬ IntegrableOn (fun z : Rd d => ‖z‖ ^ (-s)) (closedBall m ‖m‖) := by
  intro hI
  have hρ0 : 0 < ‖m‖ := norm_pos_iff.2 hm
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  set f : Rd d → ℝ := fun z => ‖z‖ ^ (-s) with hf
  set K := closedBall m ‖m‖ with hK
  set K2 := closedBall ((1 / 2 : ℝ) • m) (‖m‖ / 2) with hK2
  have hhalf : ‖(1 / 2 : ℝ) • m‖ = ‖m‖ / 2 := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num)]; ring
  have hsub : K2 ⊆ K := fun z hz => by
    rw [hK2, mem_closedBall, dist_eq_norm] at hz
    rw [hK, mem_closedBall, dist_eq_norm]
    calc ‖z - m‖ = ‖(z - (1 / 2 : ℝ) • m) - (1 / 2 : ℝ) • m‖ := by congr 1; module
      _ ≤ ‖z - (1 / 2 : ℝ) • m‖ + ‖(1 / 2 : ℝ) • m‖ := norm_sub_le _ _
      _ ≤ ‖m‖ := by rw [hhalf]; linarith
  have hfin : Module.finrank ℝ (Rd d) = d := finrank_euclideanSpace_fin
  have hscale : ∫ z in K2, f z = (2 : ℝ) ^ (s - d) * ∫ z in K, f z := by
    rw [← integral_indicator isClosed_closedBall.measurableSet,
      ← integral_indicator isClosed_closedBall.measurableSet]
    have h := Measure.integral_comp_smul (volume : Measure (Rd d)) (K2.indicator f) (1 / 2 : ℝ)
    rw [hfin] at h
    have hcongr : (fun x => K2.indicator f ((1 / 2 : ℝ) • x)) =
        fun x => (2 : ℝ) ^ s * K.indicator f x := by
      funext x
      have hmem : (1 / 2 : ℝ) • x ∈ K2 ↔ x ∈ K := by
        rw [hK2, hK, mem_closedBall, mem_closedBall, dist_eq_norm, dist_eq_norm, ← smul_sub,
          norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
        constructor <;> intro h <;> linarith
      by_cases hx : x ∈ K
      · rw [indicator_of_mem (hmem.2 hx), indicator_of_mem hx, hf]
        simp only
        rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
          Real.mul_rpow (by norm_num) (norm_nonneg _)]
        congr 1
        rw [one_div, Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num), inv_inv]
      · rw [indicator_of_notMem (fun h => hx (hmem.1 h)), indicator_of_notMem hx, mul_zero]
    rw [hcongr, integral_const_mul] at h
    have h2 : |((1 / 2 : ℝ) ^ d)⁻¹| = (2 : ℝ) ^ d := by
      rw [one_div, inv_pow, inv_inv, abs_of_pos (by positivity)]
    rw [h2, smul_eq_mul] at h
    rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 2), Real.rpow_natCast, div_mul_eq_mul_div,
      eq_div_iff (by positivity), h]
    ring
  set B := ball ((3 / 2 : ℝ) • m) (‖m‖ / 4) with hB
  have hBsub : B ⊆ K \ K2 := fun z hz => by
    rw [hB, mem_ball, dist_eq_norm] at hz
    have h3 : ‖z - m‖ ≤ ‖z - (3 / 2 : ℝ) • m‖ + ‖m‖ / 2 := by
      calc ‖z - m‖ = ‖(z - (3 / 2 : ℝ) • m) + (1 / 2 : ℝ) • m‖ := by congr 1; module
        _ ≤ _ := by rw [← hhalf]; exact norm_add_le _ _
    have h4 : ‖m‖ ≤ ‖z - (1 / 2 : ℝ) • m‖ + ‖z - (3 / 2 : ℝ) • m‖ := by
      calc ‖m‖ = ‖(z - (1 / 2 : ℝ) • m) - (z - (3 / 2 : ℝ) • m)‖ := by congr 1; module
        _ ≤ _ := norm_sub_le _ _
    refine ⟨?_, ?_⟩
    · rw [hK, mem_closedBall, dist_eq_norm]; linarith
    · rw [hK2, mem_closedBall, dist_eq_norm]; intro h; linarith
  have hlow : ∀ z ∈ B, (2 * ‖m‖) ^ (-s) ≤ f z := fun z hz => by
    rw [hB, mem_ball, dist_eq_norm] at hz
    have h32 : ‖(3 / 2 : ℝ) • m‖ = 3 / 2 * ‖m‖ := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
    have hz1 : ‖(3 / 2 : ℝ) • m‖ ≤ ‖z‖ + ‖z - (3 / 2 : ℝ) • m‖ := by
      calc ‖(3 / 2 : ℝ) • m‖ = ‖z - (z - (3 / 2 : ℝ) • m)‖ := by congr 1; abel
        _ ≤ _ := norm_sub_le _ _
    have hz2 : ‖z‖ ≤ ‖z - (3 / 2 : ℝ) • m‖ + ‖(3 / 2 : ℝ) • m‖ := by
      calc ‖z‖ = ‖(z - (3 / 2 : ℝ) • m) + (3 / 2 : ℝ) • m‖ := by rw [sub_add_cancel]
        _ ≤ _ := norm_add_le _ _
    exact Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by linarith)
  have hBpos : 0 < volume.real B := ENNReal.toReal_pos (measure_ball_pos _ _ (by positivity)).ne'
    measure_ball_lt_top.ne
  have hcpos : 0 < (2 * ‖m‖) ^ (-s) := Real.rpow_pos_of_pos (by positivity) _
  have hfnn : ∀ z, 0 ≤ f z := fun z => Real.rpow_nonneg (norm_nonneg _) _
  have hBK : B ⊆ K := hBsub.trans sdiff_subset
  have hDiff : 0 < ∫ z in K \ K2, f z := by
    have h1 : ∫ z in B, (2 * ‖m‖) ^ (-s) ≤ ∫ z in B, f z :=
      setIntegral_mono_on (integrableOn_const measure_ball_lt_top.ne) (hI.mono_set hBK)
        measurableSet_ball hlow
    have h2 : ∫ z in B, f z ≤ ∫ z in K \ K2, f z :=
      setIntegral_mono_set (hI.mono_set sdiff_subset) (Eventually.of_forall fun z => hfnn z)
        (Eventually.of_forall hBsub)
    rw [setIntegral_const, smul_eq_mul] at h1
    nlinarith
  rw [setIntegral_sdiff isClosed_closedBall.measurableSet hI hsub, hscale] at hDiff
  have hKnn : 0 ≤ ∫ z in K, f z := setIntegral_nonneg isClosed_closedBall.measurableSet
    fun z _ => hfnn z
  have hge : 1 ≤ (2 : ℝ) ^ (s - d) := Real.one_le_rpow (by norm_num) (by linarith)
  nlinarith

/-- **Subgoal** (Remark 4.4, `d ≥ 3`, necessity): for `a ≠ b` and finite `r ≥ d/(d-2)`, the
single-increment density is not in `L^r` (its `|x - a|^{2-d}` singularity at the endpoint `a` of
the increment ball). -/
theorem not_memLp_piece_of_le (hd : 3 ≤ d) {a b : Rd d} (hab : a ≠ b) {r : ℝ≥0∞} (hrtop : r ≠ ⊤)
    (hr : ENNReal.ofReal (d / (d - 2)) ≤ r) : ¬ MemLp (piece a b) r := by
  intro hL
  have hd2 : (0 : ℝ) < d - 2 := by
    have : (3 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hd0 : (0 : ℝ) < d / (d - 2) := div_pos (by linarith) hd2
  have hr0 : r ≠ 0 := by
    intro h; rw [h, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at hr; linarith
  have hpge : d / (d - 2) ≤ r.toReal := (ENNReal.ofReal_le_iff_le_toReal hrtop).1 hr
  have hp0 : 0 < r.toReal := by linarith
  have hs : (d : ℝ) ≤ (d - 2) * r.toReal := by
    rw [div_le_iff₀ hd2] at hpge; linarith
  have hI := (integrable_norm_rpow_iff (integrable_piece a b).aestronglyMeasurable hr0 hrtop).2 hL
  have hc := occupationConstant_pos (d := d)
  have hJ : IntegrableOn (fun x : Rd d => ‖x - a‖ ^ (-((d - 2) * r.toReal)))
      (incrementBall a b) := by
    refine Integrable.mono' ((hI.const_mul (occupationConstant d ^ r.toReal)⁻¹).integrableOn)
      (((measurable_id.sub_const a).norm.pow_const _).aestronglyMeasurable)
      (ae_restrict_of_forall_mem (measurableSet_incrementBall a b) fun x hx => ?_)
    have hu := Real.rpow_nonneg (norm_nonneg (x - a)) (2 - (d : ℝ))
    have hv := Real.rpow_nonneg (norm_nonneg (x - b)) (2 - (d : ℝ))
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), piece_eq_indicator hab,
      indicator_of_mem hx, Real.norm_of_nonneg (mul_nonneg hc.le (add_nonneg hu hv))]
    have hcp : 0 < occupationConstant d ^ r.toReal := Real.rpow_pos_of_pos hc _
    calc ‖x - a‖ ^ (-((d - 2) * r.toReal))
        = (occupationConstant d ^ r.toReal)⁻¹ *
            (occupationConstant d * ‖x - a‖ ^ (2 - (d : ℝ))) ^ r.toReal := by
          rw [Real.mul_rpow hc.le hu, ← Real.rpow_mul (norm_nonneg _), inv_mul_cancel_left₀ hcp.ne']
          congr 1; ring
      _ ≤ (occupationConstant d ^ r.toReal)⁻¹ * (occupationConstant d *
            (‖x - a‖ ^ (2 - (d : ℝ)) + ‖x - b‖ ^ (2 - (d : ℝ)))) ^ r.toReal :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (mul_nonneg hc.le hu)
            (mul_le_mul_of_nonneg_left (by linarith) hc.le) hp0.le) (inv_nonneg.2 hcp.le)
  have hn : ‖midpoint ℝ a b - a‖ = dist a b / 2 := by
    rw [← dist_eq_norm, dist_midpoint_half]
  have hm0 : midpoint ℝ a b - a ≠ 0 := by
    rw [← norm_pos_iff, hn]; exact half_pos (dist_pos.2 hab)
  have hmp := measurePreserving_add_right (volume : Measure (Rd d)) a
  have h2 := (hmp.integrableOn_comp_preimage (measurableEmbedding_addRight a)).2 hJ
  have hpre : (fun z => z + a) ⁻¹' incrementBall a b =
      closedBall (midpoint ℝ a b - a) ‖midpoint ℝ a b - a‖ := by
    ext z
    simp only [mem_preimage, incrementBall, mem_closedBall, dist_eq_norm, hn]
    rw [show z + a - midpoint ℝ a b = z - (midpoint ℝ a b - a) by abel]
  rw [hpre] at h2
  refine not_integrableOn_rpow_closedBall (by omega) hm0 hs
    (h2.congr_fun (fun z _ => ?_) measurableSet_closedBall)
  simp

/-- **Remark 4.4** (`d ≥ 3`, single increment): a nonzero single-increment density
`𝓛^{n,i}_ω` (an increment from `a` to `b ≠ a`) belongs to `L^r`, `1 ≤ r ≤ ∞`, iff
`r < d/(d-2)`. -/
theorem remark_4_4_memLp_piece_iff (hd : 3 ≤ d) {a b : Rd d} (hab : a ≠ b) {r : ℝ≥0∞}
    (hr1 : 1 ≤ r) : MemLp (piece a b) r ↔ r < ENNReal.ofReal (d / (d - 2)) := by
  refine ⟨fun hL => ?_, memLp_piece hd a b hr1⟩
  by_contra hlt
  push Not at hlt
  by_cases hrtop : r = ⊤
  · subst hrtop
    have hL' : MemLp (piece a b) (ENNReal.ofReal (d / (d - 2))) :=
      hL.mono_exponent_of_measure_support_ne_top (s := incrementBall a b)
        (fun x hx => by rw [piece_eq_indicator hab, indicator_of_notMem hx])
        measure_closedBall_lt_top.ne le_top
    exact not_memLp_piece_of_le hd hab ENNReal.ofReal_ne_top le_rfl hL'
  · exact not_memLp_piece_of_le hd hab hrtop hlt hL

/-- **Remark 4.4** (`d ≥ 3`): since the densities are nonnegative, every nonzero
`𝓛^{π_n}_ω` belongs to `L^r`, `1 ≤ r ≤ ∞`, iff `r < d/(d-2)`. -/
theorem remark_4_4_memLp_iff (hd : 3 ≤ d) {T : ℝ} (π : Partition T) (ω : ℝ → Rd d)
    (hne : discreteOccupationDensity π ω ≠ 0) {r : ℝ≥0∞} (hr1 : 1 ≤ r) :
    MemLp (discreteOccupationDensity π ω) r ↔ r < ENNReal.ofReal (d / (d - 2)) := by
  constructor
  · intro hL
    obtain ⟨i, hi⟩ : ∃ i : Fin π.m, ω (π.left i) ≠ ω (π.right i) := by
      by_contra h
      push Not at h
      apply hne
      funext x
      unfold discreteOccupationDensity
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [h i, piece_self]; rfl
    refine (remark_4_4_memLp_piece_iff hd hi hr1).1
      (hL.mono (integrable_piece _ _).aestronglyMeasurable (Eventually.of_forall fun x => ?_))
    change ‖piece (ω (π.left i)) (ω (π.right i)) x‖ ≤
      ‖∑ j : Fin π.m, piece (ω (π.left j)) (ω (π.right j)) x‖
    rw [Real.norm_of_nonneg (piece_nonneg _ _ _),
      Real.norm_of_nonneg (Finset.sum_nonneg fun j _ => piece_nonneg _ _ _)]
    exact Finset.single_le_sum (f := fun j => piece (ω (π.left j)) (ω (π.right j)) x)
      (fun j _ => piece_nonneg _ _ _) (Finset.mem_univ i)
  · intro hr
    exact memLp_finsetSum Finset.univ fun i _ => memLp_piece hd _ _ hr1 hr

/-- **Remark 4.4** (failure of the weak-`L^r` hypothesis): if the range `ω([0,T])` is
Lebesgue-null and `tr[ω]_π` charges `[0,T]`, then `𝓛^{π_n}_ω` has no weak `L^r` limit
`ℓ ≥ 0` (`1 < r ≤ ∞`): the weighted occupation measure is singular. -/
theorem remark_4_4_not_weakLpTendsto {T : ℝ} {π : ℕ → Partition T} {ω : ℝ → Rd d}
    (hω : ContinuousOn ω (Icc 0 T)) (hQV : HasQuadraticVariation π ω)
    (hosc : pathOscillation.Vanishes ω π) (hnull : volume (ω '' Icc 0 T) = 0)
    (htr : hQV.traceMeasure (Icc 0 T) ≠ 0) {r : ℝ≥0∞} (hr : 1 < r) {ℓ : Rd d → ℝ}
    (hℓ0 : 0 ≤ ℓ) : ¬ WeakLpTendsto r (fun n => discreteOccupationDensity (π n) ω) ℓ := by
  intro hw
  set K := ω '' Icc 0 T with hK
  have hKc : IsCompact K := isCompact_Icc.image_of_continuousOn hω
  have hT : 0 ≤ T := by
    by_contra h
    push Not at h
    apply htr
    rw [Icc_eq_empty (by linarith)]
    exact measure_empty
  have hKne : K.Nonempty := (nonempty_Icc.2 hT).image ω
  set φ : ℕ → Rd d → ℝ := fun k x => max 0 (1 - (k + 1) * infDist x K) with hφ
  have hφc : ∀ k, Continuous (φ k) := fun k =>
    continuous_const.max (continuous_const.sub (continuous_const.mul (continuous_infDist_pt K)))
  have hφs : ∀ k, ∀ x ∉ cthickening 1 K, φ k x = 0 := by
    intro k x hx
    have h1 := (mem_cthickening_iff).not.1 hx
    rw [not_le, ENNReal.ofReal_lt_iff_lt_toReal zero_le_one (infEDist_ne_top hKne)] at h1
    have h1' : 1 < infDist x K := h1
    have hk : (1 : ℝ) ≤ k + 1 := by have := k.cast_nonneg (α := ℝ); linarith
    simp only [hφ]
    refine max_eq_left ?_
    nlinarith
  have hφ1 : ∀ k, ∀ x ∈ K, φ k x = 1 := by
    intro k x hx
    simp only [hφ, infDist_zero_of_mem hx, mul_zero, sub_zero]
    norm_num
  have hφle : ∀ k x, φ k x ≤ 1 := fun k x => by
    simp only [hφ]
    refine max_le zero_le_one ?_
    have := infDist_nonneg (x := x) (s := K)
    have hk : (0 : ℝ) ≤ k + 1 := by positivity
    nlinarith
  have hφnn : ∀ k x, 0 ≤ φ k x := fun k x => le_max_left _ _
  have htrfin : hQV.traceMeasure (Icc 0 T) ≠ ⊤ := by
    rw [HasQuadraticVariation.traceMeasure, StieltjesFunction.measure_Icc]
    exact ENNReal.ofReal_ne_top
  have hdens : ∀ k, ∫ x, φ k x * ℓ x = hQV.traceMeasure.real (Icc 0 T) := by
    intro k
    rw [remark_4_4_density hω hQV hosc hr hℓ0 hw (hφc k)
      (HasCompactSupport.intro hKc.cthickening (hφs k))]
    rw [setIntegral_congr_fun measurableSet_Icc (g := fun _ => (1 : ℝ))
      (fun t ht => hφ1 k _ (mem_image_of_mem ω ht)), setIntegral_const, smul_eq_mul, mul_one]
  have hCm : MeasurableSet (cthickening 1 K) := isClosed_cthickening.measurableSet
  have : IsFiniteMeasure (volume.restrict (cthickening 1 K)) :=
    isFiniteMeasure_restrict.2 hKc.cthickening.measure_lt_top.ne
  have hℓint : IntegrableOn ℓ (cthickening 1 K) := (hw.2.1.restrict _).integrable hr.le
  have hlim : Tendsto (fun k => ∫ x, φ k x * ℓ x) atTop (𝓝 (∫ x, K.indicator ℓ x)) := by
    refine tendsto_integral_of_dominated_convergence ((cthickening 1 K).indicator ℓ)
      (fun k => (hφc k).aestronglyMeasurable.mul hw.2.1.aestronglyMeasurable)
      ((integrable_indicator_iff hCm).2 hℓint) (fun k => Eventually.of_forall fun x => ?_)
      (Eventually.of_forall fun x => ?_)
    · by_cases hx : x ∈ cthickening 1 K
      · rw [indicator_of_mem hx, norm_mul, Real.norm_of_nonneg (hφnn k x),
          Real.norm_of_nonneg (hℓ0 x)]
        exact mul_le_of_le_one_left (hℓ0 x) (hφle k x)
      · rw [indicator_of_notMem hx, hφs k x hx, zero_mul, norm_zero]
    · by_cases hx : x ∈ K
      · rw [indicator_of_mem hx]
        simp only [hφ1 _ x hx, one_mul]
        exact tendsto_const_nhds
      · rw [indicator_of_notMem hx]
        have hδ : 0 < infDist x K := (hKc.isClosed.notMem_iff_infDist_pos hKne).1 hx
        obtain ⟨N, hN⟩ := exists_nat_gt (1 / infDist x K)
        refine tendsto_const_nhds.congr' (eventually_atTop.2 ⟨N, fun k hk => ?_⟩)
        have hN' : 1 < N * infDist x K := by rwa [div_lt_iff₀ hδ] at hN
        have hkN : (N : ℝ) ≤ k := by exact_mod_cast hk
        have : φ k x = 0 := by
          simp only [hφ]
          refine max_eq_left ?_
          nlinarith
        show (0 : ℝ) = φ k x * ℓ x
        rw [this, zero_mul]
  rw [integral_indicator hKc.isClosed.measurableSet, setIntegral_measure_zero _ hnull] at hlim
  simp only [hdens] at hlim
  have h0 : hQV.traceMeasure.real (Icc 0 T) = 0 := tendsto_nhds_unique tendsto_const_nhds hlim
  rw [measureReal_def, ENNReal.toReal_eq_zero_iff] at h0
  exact h0.elim htr htrfin

end remark_4_4

end WeakPathwiseIto
