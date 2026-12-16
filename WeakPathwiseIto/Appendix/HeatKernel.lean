/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache-2.0 license as described in file LICENSE.
-/
module

public import Mathlib
public import WeakPathwiseIto.Basic.Rd
public import WeakPathwiseIto.Basic.Partition
public import WeakPathwiseIto.Appendix.PotentialProfile
public import WeakPathwiseIto.Main.BalancedPartitions

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal RealInnerProductSpace

namespace WeakPathwiseIto

/-- The Gaussian heat kernel `p_s(x) := (2πs)^{-d/2} e^{-|x|²/(2s)}` (Appendix A). -/
def heatKernel (d : ℕ) (s : ℝ) (x : Rd d) : ℝ :=
  (2 * Real.pi * s) ^ (-(d : ℝ) / 2) * Real.exp (-‖x‖ ^ 2 / (2 * s))

namespace heatKernel

variable {d : ℕ}

/-- **Subgoal** (Appendix A, eq. (31) (v2 eq. (32), Lemma B.2 proof), scaling `s = |x|² u`):
`p_{|x|² u}(x) = |x|^{-d} · (2πu)^{-d/2} e^{-1/(2u)}`. -/
theorem scaling (x : Rd d) (hx : x ≠ 0) {u : ℝ} (hu : 0 < u) :
    heatKernel d (‖x‖ ^ 2 * u) x =
      ‖x‖ ^ (-(d : ℝ)) * ((2 * Real.pi * u) ^ (-(d : ℝ) / 2) * Real.exp (-1 / (2 * u))) := by
  have hr : 0 < ‖x‖ := norm_pos_iff.2 hx
  unfold heatKernel
  have h1 : 2 * Real.pi * (‖x‖ ^ 2 * u) = ‖x‖ ^ 2 * (2 * Real.pi * u) := by ring
  have h2 : (‖x‖ ^ 2) ^ (-(d : ℝ) / 2) = ‖x‖ ^ (-(d : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hr.le]
    congr 1
    push_cast
    ring
  have h3 : -‖x‖ ^ 2 / (2 * (‖x‖ ^ 2 * u)) = -1 / (2 * u) := by
    field_simp
  rw [h1, Real.mul_rpow (by positivity) (by positivity), h2, h3]
  ring

/-- **Subgoal** (Appendix A, eq. (31) (v2 eq. (32), Lemma B.2 proof), unit kernel): for `d ≥ 3`,
`u ↦ (2πu)^{-d/2} e^{-1/(2u)}` is integrable on `(0, ∞)` (substitute `v = 1/u`). -/
theorem integrableOn_unitKernel (hd : 2 < d) :
    IntegrableOn (fun u : ℝ => (2 * Real.pi * u) ^ (-(d : ℝ) / 2) * Real.exp (-1 / (2 * u)))
      (Ioi 0) := by
  rw [← integrableOn_Ioi_comp_rpow_iff' _ (p := -1) (by norm_num)]
  have hs : (-1 : ℝ) < (d : ℝ) / 2 - 2 := by
    have : (3 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  refine IntegrableOn.congr_fun
    ((integrableOn_rpow_mul_exp_neg_mul_rpow hs one_pos (by norm_num : (0 : ℝ) < 1 / 2)).const_mul
      ((2 * Real.pi) ^ (-(d : ℝ) / 2))) (fun v hv => ?_) measurableSet_Ioi
  have hv : 0 < v := hv
  simp only [smul_eq_mul, Real.rpow_neg_one, Real.rpow_one]
  rw [show (-1 : ℝ) - 1 = -2 by norm_num, Real.rpow_neg hv.le]
  have hp : (2 * Real.pi * v⁻¹) ^ (-(d : ℝ) / 2) =
      (2 * Real.pi) ^ (-(d : ℝ) / 2) * v ^ ((d : ℝ) / 2) := by
    rw [Real.mul_rpow (by positivity) (by positivity), Real.inv_rpow hv.le, neg_div,
      Real.rpow_neg hv.le, inv_inv]
  have he : Real.exp (-1 / (2 * v⁻¹)) = Real.exp (-(1 / 2) * v) := by
    congr 1
    field_simp
  rw [hp, he, Real.rpow_sub hv, Real.rpow_two]
  field_simp

/-- **Subgoal** (Appendix A, eq. (31) (v2 eq. (32), Lemma B.2 proof), case `d ≥ 3`):
`∫_0^T p_s(x) ds ≤ C |x|^{2-d}` (scaling `s = |x|² u` on `(0, ∞)`). -/
theorem integral_le_potentialProfile_of_two_lt (hd : 2 < d) (T : ℝ) : ∃ C : ℝ, ∀ x : Rd d,
    x ≠ 0 → ∫ s in Ioc 0 T, heatKernel d s x ≤ C * potentialProfile d ‖x‖ := by
  refine ⟨∫ u in Ioi 0, (2 * Real.pi * u) ^ (-(d : ℝ) / 2) * Real.exp (-1 / (2 * u)),
    fun x hx => ?_⟩
  have hr : 0 < ‖x‖ := norm_pos_iff.2 hx
  have hb : 0 < ‖x‖ ^ 2 := by positivity
  set f : ℝ → ℝ := fun s => heatKernel d s x with hf
  have hscale : EqOn (fun u => f (‖x‖ ^ 2 * u)) (fun u => ‖x‖ ^ (-(d : ℝ)) *
      ((2 * Real.pi * u) ^ (-(d : ℝ) / 2) * Real.exp (-1 / (2 * u)))) (Ioi 0) :=
    fun u hu => scaling x hx hu
  have hfi : IntegrableOn f (Ioi 0) := by
    have := (integrableOn_Ioi_comp_mul_left_iff f 0 hb).1
      (IntegrableOn.congr_fun ((integrableOn_unitKernel hd).const_mul _) hscale.symm
        measurableSet_Ioi)
    simpa using this
  have hnn : ∀ s ∈ Ioi (0 : ℝ), 0 ≤ f s := fun s hs => by
    have hs : (0 : ℝ) < s := hs
    simp only [hf, heatKernel]
    positivity
  have hν : potentialProfile d ‖x‖ = ‖x‖ ^ (2 - (d : ℝ)) := by
    simp [potentialProfile, show d ≠ 1 by omega, show d ≠ 2 by omega]
  calc ∫ s in Ioc 0 T, f s ≤ ∫ s in Ioi 0, f s :=
        setIntegral_mono_set hfi (ae_restrict_of_forall_mem measurableSet_Ioi hnn)
          Ioc_subset_Ioi_self.eventuallyLE
    _ = ‖x‖ ^ 2 * ∫ u in Ioi 0, f (‖x‖ ^ 2 * u) := by
        rw [integral_comp_mul_left_Ioi f 0 hb, mul_zero, smul_eq_mul, ← mul_assoc,
          mul_inv_cancel₀ hb.ne', one_mul]
    _ = _ := by
        rw [setIntegral_congr_fun measurableSet_Ioi hscale, integral_const_mul, hν,
          Real.rpow_sub hr, Real.rpow_neg hr.le, Real.rpow_two]
        field_simp

/-- **Subgoal** (Appendix A, eq. (31) (v2 eq. (32), Lemma B.2 proof), case `d = 1`): `∫_0^T p_s(x) ds ≤ C`, since
`p_s(x) ≤ (2πs)^{-1/2}` and `s^{-1/2}` is integrable on `(0, T]`. -/
theorem integral_le_potentialProfile_one (T : ℝ) : ∃ C : ℝ, ∀ x : Rd 1,
    x ≠ 0 → ∫ s in Ioc 0 T, heatKernel 1 s x ≤ C * potentialProfile 1 ‖x‖ := by
  rcases le_or_gt T 0 with hT | hT
  · exact ⟨0, fun x _ => by simp [Ioc_eq_empty_of_le hT]⟩
  refine ⟨∫ s in Ioc 0 T, (2 * Real.pi * s) ^ (-(1 : ℝ) / 2), fun x _ => ?_⟩
  have hg : IntegrableOn (fun s : ℝ => (2 * Real.pi * s) ^ (-(1 : ℝ) / 2)) (Ioc 0 T) := by
    have hi := (intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).1
      (intervalIntegral.intervalIntegrable_rpow' (r := -(1 : ℝ) / 2) (by norm_num))
    refine IntegrableOn.congr_fun (hi.const_mul ((2 * Real.pi) ^ (-(1 : ℝ) / 2)))
      (fun s hs => ?_) measurableSet_Ioc
    exact (Real.mul_rpow (by positivity) hs.1.le).symm
  simp only [potentialProfile, ite_true, mul_one]
  refine integral_mono_of_nonneg (ae_restrict_of_forall_mem measurableSet_Ioc fun s hs => ?_) hg
    (ae_restrict_of_forall_mem measurableSet_Ioc fun s hs => ?_)
  · have : (0 : ℝ) < s := hs.1
    simp only [heatKernel]
    positivity
  · have hs0 : (0 : ℝ) < s := hs.1
    simp only [heatKernel, Nat.cast_one]
    refine mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.2 ?_)
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (by positivity)) (by positivity)

/-- **Subgoal** (Appendix A, eq. (31) (v2 eq. (32), Lemma B.2 proof), case `d = 2`, pointwise step): since
`e^{-y} ≤ 1/(1+y)`, `p_s(x) ≤ π^{-1} / (2s + |x|²)` for `s > 0`. -/
theorem le_inv_two_mul_add (x : Rd 2) {s : ℝ} (hs : 0 < s) :
    heatKernel 2 s x ≤ 1 / Real.pi / (2 * s + ‖x‖ ^ 2) := by
  unfold heatKernel
  have ha : 0 ≤ ‖x‖ ^ 2 / (2 * s) := by positivity
  rw [show (-((2 : ℕ) : ℝ)) / 2 = -1 by norm_num, Real.rpow_neg_one, neg_div, Real.exp_neg]
  calc (2 * Real.pi * s)⁻¹ * (Real.exp (‖x‖ ^ 2 / (2 * s)))⁻¹
      ≤ (2 * Real.pi * s)⁻¹ * (‖x‖ ^ 2 / (2 * s) + 1)⁻¹ := by
        gcongr
        exact Real.add_one_le_exp _
    _ = 1 / Real.pi / (2 * s + ‖x‖ ^ 2) := by
        field_simp
        ring

/-- **Subgoal** (Appendix A, eq. (31) (v2 eq. (32), Lemma B.2 proof), case `d = 2`):
`∫_0^T p_s(x) ds ≤ (2π)^{-1} log(1 + 2T/|x|²) ≤ C (1 + log⁺(1/|x|))`. -/
theorem integral_le_potentialProfile_two (T : ℝ) : ∃ C : ℝ, ∀ x : Rd 2,
    x ≠ 0 → ∫ s in Ioc 0 T, heatKernel 2 s x ≤ C * potentialProfile 2 ‖x‖ := by
  rcases le_or_gt T 0 with hT | hT
  · exact ⟨0, fun x _ => by simp [Ioc_eq_empty_of_le hT]⟩
  refine ⟨1 / (2 * Real.pi) * (Real.log (1 + 2 * T) + 2), fun x hx => ?_⟩
  have hr : 0 < ‖x‖ := norm_pos_iff.2 hx
  have hb : 0 < ‖x‖ ^ 2 := by positivity
  set g : ℝ → ℝ := fun s => 1 / Real.pi / (2 * s + ‖x‖ ^ 2) with hgdef
  have hgc : ContinuousOn g (Icc 0 T) := continuousOn_const.div (by fun_prop)
    (fun s hs => by have : (0 : ℝ) ≤ s := hs.1; positivity)
  have hg : IntegrableOn g (Ioc 0 T) := (hgc.integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have h1 : ∫ s in Ioc 0 T, heatKernel 2 s x ≤ ∫ s in Ioc 0 T, g s :=
    integral_mono_of_nonneg (ae_restrict_of_forall_mem measurableSet_Ioc fun s hs => by
      have : (0 : ℝ) < s := hs.1
      simp only [heatKernel]
      positivity) hg
      (ae_restrict_of_forall_mem measurableSet_Ioc fun s hs => le_inv_two_mul_add x hs.1)
  have hF : ∀ s ∈ uIcc 0 T, HasDerivAt (fun s => 1 / (2 * Real.pi) * Real.log (2 * s + ‖x‖ ^ 2))
      (g s) s := by
    intro s hs
    rw [uIcc_of_le hT.le] at hs
    have hpos : 0 < 2 * s + ‖x‖ ^ 2 := by have : (0 : ℝ) ≤ s := hs.1; positivity
    have := (((hasDerivAt_id s).const_mul 2).add_const (‖x‖ ^ 2)).log hpos.ne' |>.const_mul
      (1 / (2 * Real.pi))
    convert this using 1
    · rfl
    · show 1 / Real.pi / (2 * s + ‖x‖ ^ 2) = _
      simp only [id]
      field_simp
  have h2 : ∫ s in Ioc 0 T, g s =
      1 / (2 * Real.pi) * (Real.log (2 * T + ‖x‖ ^ 2) - Real.log (‖x‖ ^ 2)) := by
    rw [← intervalIntegral.integral_of_le hT.le,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hF
        (hgc.intervalIntegrable_of_Icc hT.le)]
    simp only [mul_zero, zero_add]
    ring
  have hL0 : 0 ≤ Real.log (1 + 2 * T) := Real.log_nonneg (by linarith)
  set m := max 0 (Real.log (1 / ‖x‖)) with hm
  have hm0 : 0 ≤ m := le_max_left _ _
  have hlog : Real.log (2 * T + ‖x‖ ^ 2) - Real.log (‖x‖ ^ 2) ≤ Real.log (1 + 2 * T) + 2 * m := by
    rw [← Real.log_div (by positivity) hb.ne']
    rcases le_or_gt 1 ‖x‖ with h1r | h1r
    · have : (2 * T + ‖x‖ ^ 2) / ‖x‖ ^ 2 ≤ 1 + 2 * T := by
        have : 1 ≤ ‖x‖ ^ 2 := one_le_pow₀ h1r
        rw [div_le_iff₀ hb]; nlinarith
      linarith [Real.log_le_log (by positivity) this]
    · have : (2 * T + ‖x‖ ^ 2) / ‖x‖ ^ 2 ≤ (1 + 2 * T) * (1 / ‖x‖) ^ 2 := by
        rw [div_le_iff₀ hb, one_div, inv_pow, mul_assoc, inv_mul_cancel₀ hb.ne', mul_one]
        nlinarith
      have hl := Real.log_le_log (by positivity) this
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow] at hl
      have : Real.log (1 / ‖x‖) ≤ m := le_max_right _ _
      push_cast at hl
      linarith
  have hν : potentialProfile 2 ‖x‖ = 1 + m := by simp [potentialProfile, hm]
  rw [hν]
  calc ∫ s in Ioc 0 T, heatKernel 2 s x ≤ _ := h1
    _ = _ := h2
    _ ≤ 1 / (2 * Real.pi) * (Real.log (1 + 2 * T) + 2 * m) := by gcongr
    _ ≤ 1 / (2 * Real.pi) * (Real.log (1 + 2 * T) + 2) * (1 + m) := by
        rw [mul_assoc]
        gcongr
        nlinarith

/-- **Subgoal** (Appendix A, eq. (31) and Lemma A.1, integrability; v2 Lemma B.2 proof): for `d ≥ 1` and `x ≠ 0`,
`s ↦ p_s(x)` is integrable on `(0, T]` (dominations from the proof of eq. (31)). -/
theorem integrableOn_Ioc (hd : 0 < d) {x : Rd d} (hx : x ≠ 0) (T : ℝ) :
    IntegrableOn (fun s => heatKernel d s x) (Ioc 0 T) := by
  rcases le_or_gt T 0 with hT | hT
  · simp [Ioc_eq_empty_of_le hT]
  have hr : 0 < ‖x‖ := norm_pos_iff.2 hx
  have hmeas : AEStronglyMeasurable (fun s => heatKernel d s x) (volume.restrict (Ioc 0 T)) :=
    (by unfold heatKernel; fun_prop : Measurable fun s => heatKernel d s x).aestronglyMeasurable
  have hnn : ∀ s ∈ Ioc (0 : ℝ) T, ‖heatKernel d s x‖ = heatKernel d s x := fun s hs => by
    have : (0 : ℝ) < s := hs.1
    exact Real.norm_of_nonneg (by unfold heatKernel; positivity)
  rcases Nat.lt_or_ge 2 d with h3 | h3
  · have hb : 0 < ‖x‖ ^ 2 := by positivity
    have hscale : EqOn (fun u => heatKernel d (‖x‖ ^ 2 * u) x) (fun u => ‖x‖ ^ (-(d : ℝ)) *
        ((2 * Real.pi * u) ^ (-(d : ℝ) / 2) * Real.exp (-1 / (2 * u)))) (Ioi 0) :=
      fun u hu => scaling x hx hu
    have := (integrableOn_Ioi_comp_mul_left_iff (fun s => heatKernel d s x) 0 hb).1
      (IntegrableOn.congr_fun ((integrableOn_unitKernel h3).const_mul _) hscale.symm
        measurableSet_Ioi)
    rw [mul_zero] at this
    exact this.mono_set Ioc_subset_Ioi_self
  interval_cases d
  · have hi := (intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).1
      (intervalIntegral.intervalIntegrable_rpow' (r := -(1 : ℝ) / 2) (by norm_num))
    have hg : IntegrableOn (fun s : ℝ => (2 * Real.pi * s) ^ (-(1 : ℝ) / 2)) (Ioc 0 T) :=
      IntegrableOn.congr_fun (hi.const_mul ((2 * Real.pi) ^ (-(1 : ℝ) / 2)))
        (fun s hs => (Real.mul_rpow (by positivity) hs.1.le).symm) measurableSet_Ioc
    refine Integrable.mono' hg hmeas (ae_restrict_of_forall_mem measurableSet_Ioc fun s hs => ?_)
    rw [hnn s hs]
    have hs0 : (0 : ℝ) < s := hs.1
    simp only [heatKernel, Nat.cast_one]
    refine mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.2 ?_)
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (by positivity)) (by positivity)
  · have hgc : ContinuousOn (fun s : ℝ => 1 / Real.pi / (2 * s + ‖x‖ ^ 2)) (Icc 0 T) :=
      continuousOn_const.div (by fun_prop)
        (fun s hs => by have : (0 : ℝ) ≤ s := hs.1; positivity)
    refine Integrable.mono' ((hgc.integrableOn_Icc).mono_set Ioc_subset_Icc_self) hmeas
      (ae_restrict_of_forall_mem measurableSet_Ioc fun s hs => ?_)
    rw [hnn s hs]
    exact le_inv_two_mul_add x hs.1

end heatKernel

end WeakPathwiseIto
