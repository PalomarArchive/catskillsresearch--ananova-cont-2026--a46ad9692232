/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache-2.0 license as described in file LICENSE.
-/
module

public import Mathlib
public import WeakPathwiseIto.Appendix.AppendixBMoments

/-!
# Theorem 5.2 (v3), Appendix B: summed moment bounds, eqs. (37)-(38)

Summing the one-step bounds of eq. (36) over a partition: the Markov property in expectation
(`lintegral_B_heatTime`), the kernel comparison `p_σ ≤ K^{d/2} p_ρ` (`σ ≤ ρ ≤ Kσ`) and disjointness of
the intervals `(16 t_i, 16 t_{i+1}]` give
`∑_i E_x Φ_{Δt_i}(b_i, Δ_i B) ≤ C |π|^{a-1} ∫_0^{16T} P_s g(x) ds` (eq. (38), with `c = 16`).
The paper substitutes `s = cu` and compares `p_{t_i + cu}` with `p_{c(t_i+u)}`; here `p_{t_i+s}` is
compared with `p_{16 t_i + s}` directly, which avoids the change of variables.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Set ProbabilityTheory
open scoped ENNReal NNReal

namespace WeakPathwiseIto

namespace appendix_B

variable {d : ℕ}

variable {T : ℝ}

/-- **Subgoal** (Theorem 5.2, Appendix B, eq. (37)): `(s, y) ↦ P_s g(y)` is jointly Borel. -/
theorem measurable_heatSemigroup_uncurry {g : Rd d → ℝ≥0∞} (hg : Measurable g) :
    Measurable fun q : ℝ × Rd d => brownianHitting.heatSemigroup d q.1 g q.2 := by
  unfold brownianHitting.heatSemigroup
  refine Measurable.lintegral_prod_right' (f := fun x : (ℝ × Rd d) × Rd d =>
    ENNReal.ofReal (heatKernel d x.1.1 (x.2 - x.1.2)) * g x.2) ?_
  exact (measurable_heatKernel_uncurry.comp ((measurable_fst.comp measurable_fst).prodMk
    (measurable_snd.sub (measurable_snd.comp measurable_fst)))).mul (hg.comp measurable_snd)

/-- **Subgoal** (Theorem 5.2, Appendix B, eq. (37)): Markov property in expectation, for
`0 ≤ t ≤ T`: `E_x ∫_{(0,c]} P_s g(B(t)) ds = ∫_{(0,c]} P_{t+s} g(x) ds`. -/
theorem lintegral_B_heatTime {g : Rd d → ℝ≥0∞} (hg : Measurable g) (x : Rd d) {t : ℝ}
    (ht : t ∈ Icc 0 T) (c : ℝ) :
    ∫⁻ ω, (∫⁻ s in Ioc 0 c, brownianHitting.heatSemigroup d s g (CanonicalWienerSpace.B t ω))
        ∂CanonicalWienerSpace.P (T := T) x =
      ∫⁻ s in Ioc 0 c, brownianHitting.heatSemigroup d (t + s) g x := by
  have hP := CanonicalWienerSpace.isProbabilityMeasure_P (T := T) x
  have hm := measurable_heatSemigroup_uncurry hg
  have hj : Measurable (Function.uncurry fun (ω : CanonicalWienerSpace d T) (s : ℝ) =>
      brownianHitting.heatSemigroup d s g (CanonicalWienerSpace.B t ω)) :=
    hm.comp (measurable_snd.prodMk ((proposition_5_3.measurable_B t).comp measurable_fst))
  rw [lintegral_lintegral_swap hj.aemeasurable]
  refine setLIntegral_congr_fun measurableSet_Ioc fun s hs => ?_
  have hsm : Measurable fun y => brownianHitting.heatSemigroup d s g y :=
    measurable_heatSemigroup_uncurry hg |>.comp (f := fun y : Rd d => (s, y))
      (measurable_const.prodMk measurable_id)
  rcases ht.1.eq_or_lt with h0 | h0
  · have hae : ∀ᵐ ω ∂CanonicalWienerSpace.P (T := T) x,
        brownianHitting.heatSemigroup d s g (CanonicalWienerSpace.B t ω) =
          brownianHitting.heatSemigroup d s g x :=
      (brownianHitting.ae_B_zero (ht.1.trans ht.2) x).mono fun ω hω => by rw [← h0, hω]
    rw [lintegral_congr_ae hae, lintegral_const, measure_univ, mul_one, ← h0, zero_add]
  · rw [brownianHitting.lintegral_B_eq_heatSemigroup h0 ht.2 hsm x,
      brownianHitting.heatSemigroup_add h0 hs.1 hg]

/-- **Subgoal** (Theorem 5.2, Appendix B, eq. (38), kernel comparison): for
`0 < σ ≤ ρ ≤ K σ`, `p_σ ≤ K^{d/2} p_ρ`. -/
theorem heatKernel_le_of_le {σ ρ K : ℝ} (hσ : 0 < σ) (hσρ : σ ≤ ρ) (hρK : ρ ≤ K * σ) (w : Rd d) :
    heatKernel d σ w ≤ K ^ ((d : ℝ) / 2) * heatKernel d ρ w := by
  have hρ : 0 < ρ := hσ.trans_le hσρ
  have hK : 0 < K := by
    by_contra h
    exact absurd (hρ.trans_le hρK) (not_lt.2 (mul_nonpos_of_nonpos_of_nonneg (not_lt.1 h) hσ.le))
  unfold heatKernel
  have e1 : (2 * Real.pi * σ) ^ (-(d : ℝ) / 2) ≤ K ^ ((d : ℝ) / 2) * (2 * Real.pi * ρ) ^ (-(d : ℝ) / 2) := by
    have h2 : (2 * Real.pi * ρ) ^ (-(d : ℝ) / 2) ≥ (2 * Real.pi * (K * σ)) ^ (-(d : ℝ) / 2) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) (by nlinarith [Real.pi_pos])
        (by have : (0 : ℝ) ≤ d := Nat.cast_nonneg d; linarith)
    have h3 : (2 * Real.pi * (K * σ)) ^ (-(d : ℝ) / 2) =
        K ^ (-(d : ℝ) / 2) * (2 * Real.pi * σ) ^ (-(d : ℝ) / 2) := by
      rw [show 2 * Real.pi * (K * σ) = K * (2 * Real.pi * σ) by ring,
        Real.mul_rpow hK.le (by positivity)]
    have h4 : K ^ ((d : ℝ) / 2) * K ^ (-(d : ℝ) / 2) = 1 := by
      rw [← Real.rpow_add hK, show (d : ℝ) / 2 + -(d : ℝ) / 2 = 0 by ring, Real.rpow_zero]
    calc (2 * Real.pi * σ) ^ (-(d : ℝ) / 2)
        = K ^ ((d : ℝ) / 2) * (K ^ (-(d : ℝ) / 2) * (2 * Real.pi * σ) ^ (-(d : ℝ) / 2)) := by
          rw [← mul_assoc, h4, one_mul]
      _ ≤ _ := by rw [← h3]; exact mul_le_mul_of_nonneg_left h2 (by positivity)
  have e2 : Real.exp (-‖w‖ ^ 2 / (2 * σ)) ≤ Real.exp (-‖w‖ ^ 2 / (2 * ρ)) := by
    refine Real.exp_le_exp.2 ?_
    rw [neg_div, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
  calc (2 * Real.pi * σ) ^ (-(d : ℝ) / 2) * Real.exp (-‖w‖ ^ 2 / (2 * σ))
      ≤ (K ^ ((d : ℝ) / 2) * (2 * Real.pi * ρ) ^ (-(d : ℝ) / 2)) * Real.exp (-‖w‖ ^ 2 / (2 * ρ)) :=
        mul_le_mul e1 e2 (Real.exp_pos _).le (by positivity)
    _ = _ := by ring

/-- **Subgoal** (Theorem 5.2, Appendix B, eq. (38), semigroup comparison): for
`0 < σ ≤ ρ ≤ K σ`, `P_σ g ≤ K^{d/2} P_ρ g`. -/
theorem heatSemigroup_le_of_le {σ ρ K : ℝ} (hσ : 0 < σ) (hσρ : σ ≤ ρ) (hρK : ρ ≤ K * σ)
    (g : Rd d → ℝ≥0∞) (y : Rd d) :
    brownianHitting.heatSemigroup d σ g y ≤
      ENNReal.ofReal (K ^ ((d : ℝ) / 2)) * brownianHitting.heatSemigroup d ρ g y := by
  unfold brownianHitting.heatSemigroup
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun z => ?_
  have hρ : 0 < ρ := hσ.trans_le hσρ
  have hK : 0 < K := by
    by_contra h
    exact absurd (hρ.trans_le hρK) (not_lt.2 (mul_nonpos_of_nonpos_of_nonneg (not_lt.1 h) hσ.le))
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  exact mul_le_mul' (ENNReal.ofReal_le_ofReal (heatKernel_le_of_le hσ hσρ hρK _)) le_rfl

/-- **Subgoal** (Theorem 5.2, Appendix B, eq. (38), translation of time integrals). -/
theorem setLIntegral_Ioc_add (f : ℝ → ℝ≥0∞) (a L : ℝ) :
    ∫⁻ s in Ioc 0 L, f (a + s) = ∫⁻ r in Ioc a (a + L), f r := by
  rw [← lintegral_indicator measurableSet_Ioc, ← lintegral_indicator measurableSet_Ioc,
    ← lintegral_add_left_eq_self ((Ioc a (a + L)).indicator f) a]
  refine lintegral_congr fun s => ?_
  by_cases hs : s ∈ Ioc 0 L
  · rw [indicator_of_mem hs, indicator_of_mem (by constructor <;> linarith [hs.1, hs.2])]
  · rw [indicator_of_notMem hs, indicator_of_notMem]
    intro h; exact hs ⟨by linarith [h.1], by linarith [h.2]⟩

/-- **Subgoal** (Theorem 5.2, Appendix B, eq. (38), summation over the partition): for a partition
`π` of `[0, T]`, `∑_i ∫_0^{16Δt_i} P_{t_i + s} g(x) ds ≤ 16^{d/2} ∫_0^{16T} P_s g(x) ds`. -/
theorem sum_setLIntegral_heat_le (π : Partition T) (g : Rd d → ℝ≥0∞) (x : Rd d) :
    ∑ i : Fin π.m, ∫⁻ s in Ioc 0 (16 * (π.right i - π.left i)),
        brownianHitting.heatSemigroup d (π.left i + s) g x ≤
      ENNReal.ofReal (16 ^ ((d : ℝ) / 2)) *
        ∫⁻ r in Ioc 0 (16 * T), brownianHitting.heatSemigroup d r g x := by
  set f : ℝ → ℝ≥0∞ := fun r => brownianHitting.heatSemigroup d r g x
  have step : ∀ i : Fin π.m, ∫⁻ s in Ioc 0 (16 * (π.right i - π.left i)),
      brownianHitting.heatSemigroup d (π.left i + s) g x ≤
        ENNReal.ofReal (16 ^ ((d : ℝ) / 2)) *
          ∫⁻ r in Ioc (16 * π.left i) (16 * π.right i), f r := by
    intro i
    have h0 : 0 ≤ π.left i := (π.t_mem _).1
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      show 16 * π.right i = 16 * π.left i + 16 * (π.right i - π.left i) by ring,
      ← setLIntegral_Ioc_add]
    refine setLIntegral_mono' measurableSet_Ioc fun s hs => ?_
    exact heatSemigroup_le_of_le (by linarith [hs.1]) (by linarith) (by linarith [hs.1]) g x
  refine (Finset.sum_le_sum fun i _ => step i).trans ?_
  rw [← Finset.mul_sum]
  refine mul_le_mul' le_rfl ?_
  have hmono : Monotone fun j : Fin (π.m + 1) => 16 * π.t j :=
    fun a b hab => by simpa using π.strictMono.monotone hab
  show ∑ i : Fin π.m, ∫⁻ r in Ioc (16 * π.t i.castSucc) (16 * π.t i.succ), f r ≤ _
  rw [← lintegral_biUnion_finset (fun i _ j _ hij => proposition_5_3.disjoint_Ioc_grid hmono hij)
    (fun _ _ => measurableSet_Ioc)]
  refine lintegral_mono_set (iUnion₂_subset fun i _ => Ioc_subset_Ioc ?_ ?_)
  · have := (π.t_mem i.castSucc).1; linarith
  · have := (π.t_mem i.succ).2; linarith

/-- **Subgoal** (Theorem 5.2, Appendix B, eqs. (37)-(38)): if a one-step reward `Φ_τ(y, u)` obeys
the eq.-(36)-shaped bound `∫ p_τ(u) Φ_τ(y, u) du ≤ C τ^{a-1} ∫_0^{16τ} P_s g(y) ds` (`a ≥ 1`), then
`∑_i E_x Φ_{Δt_i}(b_i, Δ_i B) ≤ 16^{d/2} C |π|^{a-1} ∫_0^{16T} P_s g(x) ds`. With `Φ = Y^a`, `g = h^a`
this is eq. (37) summed, i.e. eq. (38). -/
theorem sum_lintegral_reward_le (x : Rd d) (π : Partition T) {a C : ℝ} (ha : 1 ≤ a) (hC : 0 ≤ C)
    {g : Rd d → ℝ≥0∞} (hg : Measurable g) {Φ : ℝ → Rd d × Rd d → ℝ≥0∞}
    (hΦ : ∀ τ, Measurable (Φ τ))
    (hbound : ∀ τ : ℝ, 0 < τ → ∀ y : Rd d,
      ∫⁻ u, ENNReal.ofReal (heatKernel d τ u) * Φ τ (y, u) ≤
        ENNReal.ofReal (C * τ ^ (a - 1)) *
          ∫⁻ s in Ioc 0 (16 * τ), brownianHitting.heatSemigroup d s g y) :
    ∑ i : Fin π.m, ∫⁻ ω, Φ (π.right i - π.left i)
        (CanonicalWienerSpace.B (π.left i) ω,
          CanonicalWienerSpace.B (π.right i) ω - CanonicalWienerSpace.B (π.left i) ω)
        ∂CanonicalWienerSpace.P (T := T) x ≤
      ENNReal.ofReal (C * π.mesh ^ (a - 1)) * (ENNReal.ofReal (16 ^ ((d : ℝ) / 2)) *
        ∫⁻ r in Ioc 0 (16 * T), brownianHitting.heatSemigroup d r g x) := by
  have hgs := measurable_heatSemigroup_uncurry hg
  refine le_trans (Finset.sum_le_sum fun i _ => ?_)
    ((Finset.mul_sum _ _ _).symm.le.trans (mul_le_mul' le_rfl (sum_setLIntegral_heat_le π g x)))
  have hl : π.left i ∈ Icc 0 T := π.t_mem _
  have hr : π.right i ∈ Icc 0 T := π.t_mem _
  have hlt := π.left_lt_right i
  have hτ : 0 < π.right i - π.left i := sub_pos.2 hlt
  rw [appendix_B.lintegral_past_increment x hl.1 hlt hr.2
    (itoL2.measurable_B_naturalSigma hl le_rfl) (hΦ _)]
  calc ∫⁻ ω, (∫⁻ u : Rd d, ENNReal.ofReal (heatKernel d (π.right i - π.left i) u) *
          Φ (π.right i - π.left i) (CanonicalWienerSpace.B (π.left i) ω, u))
          ∂CanonicalWienerSpace.P (T := T) x
      ≤ ∫⁻ ω, ENNReal.ofReal (C * (π.right i - π.left i) ^ (a - 1)) *
          (∫⁻ s in Ioc 0 (16 * (π.right i - π.left i)), brownianHitting.heatSemigroup d s g
            (CanonicalWienerSpace.B (π.left i) ω)) ∂CanonicalWienerSpace.P (T := T) x :=
        lintegral_mono fun ω => hbound _ hτ _
    _ = ENNReal.ofReal (C * (π.right i - π.left i) ^ (a - 1)) *
          ∫⁻ s in Ioc 0 (16 * (π.right i - π.left i)),
            brownianHitting.heatSemigroup d (π.left i + s) g x := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_B_heatTime hg x hl]
    _ ≤ _ := by
        refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hτ.le (π.gap_le_mesh i)
          (by linarith)) hC

end appendix_B

end WeakPathwiseIto
