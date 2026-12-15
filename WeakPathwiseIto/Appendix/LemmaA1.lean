/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache-2.0 license as described in file LICENSE.
-/
module

public import Mathlib
public import WeakPathwiseIto.Bessel.IsBrownianPolar
public import WeakPathwiseIto.Bessel.HittingSteps
public import WeakPathwiseIto.Appendix.PotentialProfile
public import WeakPathwiseIto.Appendix.HeatKernel
public import WeakPathwiseIto.Appendix.LemmaB1Steps

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal RealInnerProductSpace

namespace WeakPathwiseIto

namespace lemma_A_1

/-- **Subgoal** (Appendix A, eq. (31)): for every `U` there is `C_{d,U}` with
`∫_0^U p_s(z) ds ≤ C_{d,U} ν(|z|)` for `z ≠ 0`. -/
theorem integral_heatKernel_le (d : ℕ) (U : ℝ) : ∃ C : ℝ, ∀ z : Rd d, z ≠ 0 →
    ∫ s in Ioc 0 U, heatKernel d s z ≤ C * potentialProfile d ‖z‖ := by
  rcases Nat.lt_or_ge 2 d with hd | hd
  · exact heatKernel.integral_le_potentialProfile_of_two_lt hd U
  · interval_cases d
    · exact ⟨0, fun z hz => (hz (Subsingleton.elim _ _)).elim⟩
    · exact heatKernel.integral_le_potentialProfile_one U
    · exact heatKernel.integral_le_potentialProfile_two U

/-- **Subgoal** (Appendix A, eq. (32)): `ν ≥ 0` on `[0, ∞)`. -/
theorem potentialProfile_nonneg (d : ℕ) {r : ℝ} (hr : 0 ≤ r) : 0 ≤ potentialProfile d r := by
  unfold potentialProfile
  split_ifs
  · norm_num
  · have := le_max_left 0 (Real.log (1 / r)); linarith
  · exact Real.rpow_nonneg hr _

/-- **Subgoal** (Lemma A.1, eq. (33) from eq. (31) by Tonelli): for `d ≥ 1`,
`∫_0^U P_s|h|(x) ds ≤ C ∫ |h(z)| ν(|z - x|) dz`. -/
theorem lintegral_brownianHitting.heatSemigroup_le {d : ℕ} (hd : 0 < d) {h : Rd d → ℝ}
    (hh : AEStronglyMeasurable h) {U C : ℝ}
    (hC : ∀ z : Rd d, z ≠ 0 → ∫ s in Ioc 0 U, heatKernel d s z ≤ C * potentialProfile d ‖z‖)
    (x₀ : Rd d) :
    ∫⁻ s in Ioc 0 U, brownianHitting.heatSemigroup d s (fun z => ‖h z‖ₑ) x₀ ≤
      ENNReal.ofReal (max C 0) * ∫⁻ z, ‖h z‖ₑ * ENNReal.ofReal (potentialProfile d ‖z - x₀‖) := by
  have : Nontrivial (Rd d) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; exact hd)
  unfold brownianHitting.heatSemigroup
  have hmeas : AEMeasurable (Function.uncurry fun (s : ℝ) (z : Rd d) =>
      ENNReal.ofReal (heatKernel d s (z - x₀)) * ‖h z‖ₑ)
      ((volume.restrict (Ioc 0 U)).prod volume) := by
    have h1 : Measurable (fun p : ℝ × Rd d => heatKernel d p.1 (p.2 - x₀)) := by
      unfold heatKernel; fun_prop
    exact h1.ennreal_ofReal.aemeasurable.mul hh.comp_snd.enorm
  rw [lintegral_lintegral_swap hmeas, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hae : ∀ᵐ z ∂(volume : Measure (Rd d)), z ≠ x₀ := by
    have h0 : volume ({x₀} : Set (Rd d)) = 0 := measure_singleton x₀
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with z hz
    exact hz
  refine lintegral_mono_ae (hae.mono fun z hz => ?_)
  have hz' : z - x₀ ≠ 0 := sub_ne_zero.2 hz
  rw [lintegral_mul_const' _ _ enorm_ne_top, ← ofReal_integral_eq_lintegral_ofReal
    (heatKernel.integrableOn_Ioc hd hz' U)
    (ae_restrict_of_forall_mem measurableSet_Ioc fun s hs => ?_)]
  · have hν := potentialProfile_nonneg d (norm_nonneg (z - x₀))
    calc ENNReal.ofReal (∫ s in Ioc 0 U, heatKernel d s (z - x₀)) * ‖h z‖ₑ
        ≤ ENNReal.ofReal (max C 0 * potentialProfile d ‖z - x₀‖) * ‖h z‖ₑ := by
          gcongr
          exact (hC _ hz').trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hν)
      _ = ENNReal.ofReal (max C 0) * (‖h z‖ₑ * ENNReal.ofReal (potentialProfile d ‖z - x₀‖)) := by
          rw [ENNReal.ofReal_mul (le_max_right _ _)]; ring
  · unfold heatKernel
    exact mul_nonneg (Real.rpow_nonneg (by have := hs.1; positivity) _) (Real.exp_pos _).le

end lemma_A_1

/-- **Lemma A.1.** For every `h ∈ L^1(ℝ^d)` there exists a polar set `E ⊂ ℝ^d` such that
`∫ |h(z)| ν(|z - x|) dz < ∞` for `x ∉ E`. Consequently, for each `U > 0`,
`∫_0^U P_s|h|(x) ds < ∞` for `x ∉ E` (eq. (33)). -/
theorem lemma_A_1 {d : ℕ} (T : ℝ) {h : Rd d → ℝ} (hh : Integrable h) :
    ∃ E : Set (Rd d), IsBrownianPolar d T E ∧
      (∀ x₀ ∉ E, ∫⁻ x, ‖h x‖ₑ * ENNReal.ofReal (potentialProfile d ‖x - x₀‖) < ⊤) ∧
      ∀ U : ℝ, 0 < U → ∀ x₀ ∉ E,
        ∫⁻ s in Ioc 0 U, brownianHitting.heatSemigroup d s (fun z => ‖h z‖ₑ) x₀ < ⊤ := by
  obtain ⟨E, hE, hfin⟩ := lemma_B_1.proof T hh
  refine ⟨E, hE, hfin, fun U _ x₀ hx₀ => ?_⟩
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have h1 : ∀ s (z : Rd 0), heatKernel 0 s (z - x₀) = 1 := by
      intro s z
      simp [heatKernel, Subsingleton.elim (z - x₀) 0]
    simp only [brownianHitting.heatSemigroup, h1, ENNReal.ofReal_one, one_mul, setLIntegral_const]
    exact ENNReal.mul_lt_top hh.2 (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top)
  · obtain ⟨C, hC⟩ := lemma_A_1.integral_heatKernel_le d U
    exact (lemma_A_1.lintegral_brownianHitting.heatSemigroup_le hd hh.1 hC x₀).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hfin x₀ hx₀))

end WeakPathwiseIto
