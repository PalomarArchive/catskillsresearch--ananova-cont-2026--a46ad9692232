/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache-2.0 license as described in file LICENSE.
-/
module

public import Mathlib

/-!
# Weak derivatives on the line (Remark 4.5, `d = 1`)

Remark 4.5 (v3) uses that, for `F ∈ W^{2,1}(ℝ)`, the derivative `F'` is absolutely continuous with
`F'(b) - F'(a) = ∫_a^b F''`. This file proves the underlying fact on `ℝ`: a locally integrable
`f` with locally integrable weak derivative `g` agrees a.e. with `c + ∫_0^x g`
(du Bois-Reymond lemma plus integration by parts for absolutely continuous functions).
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Set
open scoped ContDiff

namespace WeakPathwiseIto

namespace weakDerivReal

/-- **Subgoal** (Remark 4.5, `d = 1`): a compactly supported function on `ℝ` vanishes for
`|x| ≥ R`, some `R > 0`. -/
theorem exists_eq_zero_of_le_abs {E : Type*} [Zero E] {φ : ℝ → E} (hφ : HasCompactSupport φ) :
    ∃ R : ℝ, 0 < R ∧ ∀ x, R ≤ |x| → φ x = 0 := by
  obtain ⟨R, hR0, hR⟩ := hφ.isCompact.isBounded.exists_pos_norm_le
  refine ⟨R + 1, by linarith, fun x hx => image_eq_zero_of_notMem_tsupport fun hm => ?_⟩
  have := hR x hm
  rw [Real.norm_eq_abs] at this
  linarith

/-- **Subgoal** (Remark 4.5, `d = 1`): a function vanishing for `|x| ≥ R` has
`∫ h = ∫_{-R}^{R} h`. -/
theorem integral_eq_intervalIntegral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {h : ℝ → E} {R : ℝ} (hR : 0 < R) (h0 : ∀ x, R ≤ |x| → h x = 0) :
    ∫ x, h x = ∫ x in (-R)..R, h x := by
  rw [intervalIntegral.integral_of_le (by linarith)]
  refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => h0 x ?_).symm
  simp only [mem_Ioc, not_and_or, not_lt, not_le] at hx
  rcases hx with hx | hx
  · rw [abs_of_nonpos (by linarith)]; linarith
  · rw [abs_of_pos (by linarith)]; linarith

/-- **Subgoal** (Remark 4.5, `d = 1`): integration by parts against the primitive,
`∫ (∫_0^x g) φ'(x) dx = -∫ g φ` for `g ∈ L^1_loc` and smooth compactly supported `φ`. -/
theorem integral_primitive_mul_deriv {g : ℝ → ℝ} (hg : LocallyIntegrable g) {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) :
    ∫ x, (∫ t in (0 : ℝ)..x, g t) * deriv φ x = -∫ x, g x * φ x := by
  obtain ⟨R, hR0, hR⟩ := exists_eq_zero_of_le_abs hφc
  obtain ⟨R', hR'0, hR'⟩ := exists_eq_zero_of_le_abs hφc.deriv
  set S := max R R' + 1 with hS
  have hSR : R < S := by have := le_max_left R R'; linarith
  have hSR' : R' < S := by have := le_max_right R R'; linarith
  have hS0 : 0 < S := by linarith
  have hgi : ∀ a b : ℝ, IntervalIntegrable g volume a b := fun a b =>
    intervalIntegrable_iff.2 ((hg.integrableOn_isCompact isCompact_uIcc).mono_set uIoc_subset_uIcc)
  rw [integral_eq_intervalIntegral hS0 (fun x hx => by rw [hR' x (by linarith), mul_zero]),
    integral_eq_intervalIntegral hS0 (fun x hx => by rw [hR x (by linarith), mul_zero])]
  have hG : AbsolutelyContinuousOnInterval (fun x => ∫ t in (0 : ℝ)..x, g t) (-S) S :=
    (hgi (-S) S).absolutelyContinuousOnInterval_intervalIntegral
      (by rw [uIcc_of_le (by linarith)]; exact ⟨by linarith, by linarith⟩)
  have hΦ : AbsolutelyContinuousOnInterval φ (-S) S :=
    (hφ.of_le (by simp)).contDiffOn.absolutelyContinuousOnInterval
  rw [hG.integral_mul_deriv_eq_deriv_mul hΦ, hR S (by rw [abs_of_pos hS0]; linarith),
    hR (-S) (by rw [abs_neg, abs_of_pos hS0]; linarith), mul_zero, mul_zero, sub_zero, zero_sub]
  congr 1
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [LocallyIntegrable.ae_hasDerivAt_integral hg] with x hx _
  rw [(hx 0).deriv]

/-- **Subgoal** (Remark 4.5, `d = 1`, du Bois-Reymond lemma): if `k ∈ L^1_loc(ℝ)` and
`∫ k θ' = 0` for all smooth compactly supported `θ`, then `k` is a.e. constant. -/
theorem exists_ae_eq_const {k : ℝ → ℝ} (hk : LocallyIntegrable k)
    (h : ∀ θ : ℝ → ℝ, ContDiff ℝ ∞ θ → HasCompactSupport θ → ∫ x, k x * deriv θ x = 0) :
    ∃ c : ℝ, ∀ᵐ x, k x = c := by
  let χb : ContDiffBump (0 : ℝ) := ⟨1, 2, by norm_num, by norm_num⟩
  set χ : ℝ → ℝ := χb.normed volume with hχ
  have hχs : ContDiff ℝ ∞ χ := χb.contDiff_normed
  have hχc : HasCompactSupport χ := χb.hasCompactSupport_normed
  have hχ1 : ∫ x, χ x = 1 := χb.integral_normed
  refine ⟨∫ x, k x * χ x, ?_⟩
  refine ae_eq_of_integral_contDiff_smul_eq hk (locallyIntegrable_const _) fun ψ hψ hψc => ?_
  set ρ : ℝ → ℝ := fun x => ψ x - (∫ y, ψ y) * χ x with hρ
  have hρc : Continuous ρ := hψ.continuous.sub (continuous_const.mul hχs.continuous)
  have hρs : ContDiff ℝ ∞ ρ := hψ.sub (contDiff_const.mul hχs)
  obtain ⟨R1, hR10, hR1⟩ := exists_eq_zero_of_le_abs hψc
  obtain ⟨R2, hR20, hR2⟩ := exists_eq_zero_of_le_abs hχc
  set R := max R1 R2 with hR
  have hR0 : 0 < R := lt_max_of_lt_left hR10
  have hρ0 : ∀ x, R ≤ |x| → ρ x = 0 := fun x hx => by
    simp only [hρ, hR1 x ((le_max_left _ _).trans hx), hR2 x ((le_max_right _ _).trans hx),
      mul_zero, sub_zero]
  have hψi : Integrable ψ := hψ.continuous.integrable_of_hasCompactSupport hψc
  have hχi : Integrable χ := hχs.continuous.integrable_of_hasCompactSupport hχc
  have hρint : ∫ x, ρ x = 0 := by
    simp only [hρ]
    rw [integral_sub hψi (hχi.const_mul _), integral_const_mul, hχ1, mul_one, sub_self]
  set θ : ℝ → ℝ := fun x => ∫ t in (-R)..x, ρ t with hθ
  have hθd : ∀ x, HasDerivAt θ (ρ x) x := fun x =>
    (hρc.integral_hasStrictDerivAt (-R) x).hasDerivAt
  have hθderiv : deriv θ = ρ := funext fun x => (hθd x).deriv
  have hθs : ContDiff ℝ ∞ θ :=
    contDiff_infty_iff_deriv.2 ⟨fun x => (hθd x).differentiableAt, by rw [hθderiv]; exact hρs⟩
  have hθc : HasCompactSupport θ := by
    refine HasCompactSupport.intro (isCompact_Icc (a := -R) (b := R)) fun x hx => ?_
    simp only [mem_Icc, not_and_or, not_le] at hx
    rcases hx with hx | hx
    · simp only [hθ]
      refine intervalIntegral.integral_zero_ae (Eventually.of_forall fun t ht => hρ0 t ?_)
      rw [uIoc_of_ge hx.le] at ht
      rw [abs_of_neg (by linarith [ht.2])]; linarith [ht.2]
    · simp only [hθ]
      have : ∫ t in (-R)..x, ρ t = (∫ t in (-R)..R, ρ t) + ∫ t in R..x, ρ t :=
        (intervalIntegral.integral_add_adjacent_intervals (hρc.intervalIntegrable (μ := volume) (-R) R)
          (hρc.intervalIntegrable (μ := volume) R x)).symm
      rw [this, ← integral_eq_intervalIntegral hR0 hρ0, hρint, zero_add]
      refine intervalIntegral.integral_zero_ae (Eventually.of_forall fun t ht => hρ0 t ?_)
      rw [uIoc_of_le hx.le] at ht
      rw [abs_of_pos (by linarith [ht.1])]; exact ht.1.le
  have h0 := h θ hθs hθc
  rw [hθderiv] at h0
  have hkψ : Integrable (fun x => ψ x • k x) := hk.integrable_smul_left_of_hasCompactSupport
    hψ.continuous hψc
  have hkχ : Integrable (fun x => χ x • k x) := hk.integrable_smul_left_of_hasCompactSupport
    hχs.continuous hχc
  have hsplit : ∫ x, k x * ρ x = (∫ x, ψ x • k x) - (∫ y, ψ y) * ∫ x, k x * χ x := by
    have : (fun x => k x * ρ x) = fun x => ψ x • k x - (∫ y, ψ y) * (χ x • k x) := by
      funext x; simp only [hρ, smul_eq_mul]; ring
    rw [this, integral_sub hkψ (hkχ.const_mul _), integral_const_mul]
    simp_rw [smul_eq_mul, mul_comm (χ _) (k _)]
  rw [hsplit, sub_eq_zero] at h0
  rw [h0]
  simp only [smul_eq_mul]
  rw [integral_mul_const]

/-- **Subgoal** (Remark 4.5, `d = 1`): if `f, g ∈ L^1_loc(ℝ)` and `g` is the weak derivative of
`f` (`∫ f φ' = -∫ g φ`), then `f(x) = c + ∫_0^x g` for a.e. `x`; in particular `f` has an
absolutely continuous representative. -/
theorem ae_eq_const_add_primitive {f g : ℝ → ℝ} (hf : LocallyIntegrable f)
    (hg : LocallyIntegrable g)
    (h : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      ∫ x, f x * deriv φ x = -∫ x, g x * φ x) :
    ∃ c : ℝ, ∀ᵐ x, f x = c + ∫ t in (0 : ℝ)..x, g t := by
  have hGc : Continuous fun x => ∫ t in (0 : ℝ)..x, g t :=
    intervalIntegral.continuous_primitive (fun a b => intervalIntegrable_iff.2
      ((hg.integrableOn_isCompact isCompact_uIcc).mono_set uIoc_subset_uIcc)) 0
  obtain ⟨c, hc⟩ := exists_ae_eq_const (k := fun x => f x - ∫ t in (0 : ℝ)..x, g t)
    (hf.sub hGc.locallyIntegrable) fun θ hθ hθc => by
      have hd : Continuous (deriv θ) := hθ.continuous_deriv (by simp)
      have h1 : Integrable fun x => deriv θ x • f x :=
        hf.integrable_smul_left_of_hasCompactSupport hd hθc.deriv
      have h2 : Integrable fun x => deriv θ x • ∫ t in (0 : ℝ)..x, g t :=
        hGc.locallyIntegrable.integrable_smul_left_of_hasCompactSupport hd hθc.deriv
      simp only [smul_eq_mul] at h1 h2
      have : (fun x => (f x - ∫ t in (0 : ℝ)..x, g t) * deriv θ x) =
          fun x => f x * deriv θ x - (∫ t in (0 : ℝ)..x, g t) * deriv θ x := by
        funext x; ring
      rw [this, integral_sub (h1.congr (Eventually.of_forall fun x => mul_comm _ _))
        (h2.congr (Eventually.of_forall fun x => mul_comm _ _)), h θ hθ hθc,
        integral_primitive_mul_deriv hg hθ hθc, sub_self]
  exact ⟨c, hc.mono fun x hx => by linarith⟩

end weakDerivReal

end WeakPathwiseIto
