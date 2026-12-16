/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache-2.0 license as described in file LICENSE.
-/
module

public import Mathlib
public import WeakPathwiseIto.Sobolev.StandardMollification
public import WeakPathwiseIto.Sobolev.LocalMaximalFunction
public import WeakPathwiseIto.Main.Theorem52
public import WeakPathwiseIto.Occupation.WeightedOccupationMeasure
public import WeakPathwiseIto.Occupation.PathwiseSobolevSpace
public import WeakPathwiseIto.Occupation.Lemma42
public import WeakPathwiseIto.Appendix.BrownianQuadraticVariation
public import WeakPathwiseIto.Bessel.IsBrownianPolar
public import WeakPathwiseIto.Bessel.Theorem29
public import WeakPathwiseIto.Sobolev.PreciseRepresentative
public import WeakPathwiseIto.Sobolev.IsLebesguePoint
public import WeakPathwiseIto.Sobolev.HardyLittlewood
public import Carleson.ToMathlib.RealInterpolation.Minkowski
public import WeakPathwiseIto.Basic.ContDiffBounded
public import WeakPathwiseIto.Basic.SmoothHessian
public import WeakPathwiseIto.Sobolev.Theorem21Second
public import WeakPathwiseIto.Bessel.WienerLawExists
public import WeakPathwiseIto.Main.Theorem51Steps
public import WeakPathwiseIto.Main.Corollary53Mollify

/-!
# Corollary 5.3: steps

Helper lemmas for Corollary 5.3 of arXiv:2608.07365v3 (Sobolev trace along Brownian paths for
the full sequence of standard mollifications `F_m = η_m * F`):
the rescaled kernels `η_m`, the domination `|η_m * H - H| ≤ C M|H| + |H|` by the
(global) maximal function, and the a.e. convergence `η_m * H → H` (Lebesgue differentiation).
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal RealInnerProductSpace

namespace WeakPathwiseIto

namespace corollary_5_3

variable {d : ℕ} {η : Rd d → ℝ}

/-- **Subgoal** (Corollary 5.3, standard mollifier): `η` has compact support. -/
theorem hasCompactSupport_of (hη : IsStandardMollifier η) : HasCompactSupport η :=
  HasCompactSupport.intro' (isCompact_closedBall (0 : Rd d) 1) Metric.isClosed_closedBall
    fun x hx => by
      by_contra h
      exact hx (Metric.ball_subset_closedBall (hη.support_subset h))

/-- **Subgoal** (Corollary 5.3, standard mollifier): `η` is bounded above. -/
theorem exists_bound (hη : IsStandardMollifier η) : ∃ C : ℝ, ∀ x, η x ≤ C := by
  obtain ⟨C, hC⟩ := hη.smooth.continuous.bounded_above_of_compact_support (hasCompactSupport_of hη)
  exact ⟨C, fun x => (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hC x)⟩

/-- **Subgoal** (Corollary 5.3): `η_m` is smooth. -/
theorem contDiff_scale (hη : IsStandardMollifier η) (m : ℕ) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (mollifierScale η m) :=
  contDiff_const.mul (hη.smooth.comp (contDiff_const_smul _))

/-- **Subgoal** (Corollary 5.3): `η_m` has compact support (`m ≥ 1`). -/
theorem hasCompactSupport_scale (hη : IsStandardMollifier η) {m : ℕ} (hm : 1 ≤ m) :
    HasCompactSupport (mollifierScale η m) := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have h := (hasCompactSupport_of hη).comp_smul hm0
  exact h.mul_left (f := fun _ => (m : ℝ) ^ d)

/-- **Subgoal** (Corollary 5.3): `η_m ≥ 0`. -/
theorem nonneg_scale (hη : IsStandardMollifier η) (m : ℕ) (x : Rd d) :
    0 ≤ mollifierScale η m x :=
  mul_nonneg (by positivity) (hη.nonneg _)

/-- **Subgoal** (Corollary 5.3): `supp η_m ⊆ B(0, 1/m)`. -/
theorem support_scale (hη : IsStandardMollifier η) {m : ℕ} (hm : 1 ≤ m) :
    Function.support (mollifierScale η m) ⊆ Metric.ball 0 (1 / (m : ℝ)) := by
  intro x hx
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have h1 : η ((m : ℝ) • x) ≠ 0 := right_ne_zero_of_mul hx
  have h2 := hη.support_subset h1
  rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_natCast] at h2
  rw [Metric.mem_ball, dist_zero_right, lt_div_iff₀ hm0]
  linarith [mul_comm (m : ℝ) ‖x‖]

/-- **Subgoal** (Corollary 5.3): `∫ η_m = 1` (`m ≥ 1`). -/
theorem integral_scale (hη : IsStandardMollifier η) {m : ℕ} (hm : 1 ≤ m) :
    ∫ x, mollifierScale η m x = 1 := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  simp only [mollifierScale]
  rw [integral_const_mul, Measure.integral_comp_smul volume η (m : ℝ), finrank_euclideanSpace_fin,
    hη.integral_eq_one, smul_eq_mul, mul_one, abs_of_pos (inv_pos.2 (pow_pos hm0 d)),
    mul_inv_cancel₀ (pow_pos hm0 d).ne']

/-- **Subgoal** (Corollary 5.3): `η_m ≤ C m^d`. -/
theorem scale_le {C : ℝ} (hC : ∀ x, η x ≤ C) (m : ℕ) (x : Rd d) :
    mollifierScale η m x ≤ C * (m : ℝ) ^ d := by
  rw [mollifierScale, mul_comm C]
  exact mul_le_mul_of_nonneg_left (hC _) (by positivity)

/-- **Subgoal** (Corollary 5.3): a kernel supported in `B(0, δ)` and bounded by `K` integrates
against `g ≥ 0` to at most `K ∫_{B(x, δ)} g`. -/
theorem lintegral_kernel_le {ψ : Rd d → ℝ} {δ K : ℝ} (hψs : Function.support ψ ⊆ Metric.ball 0 δ)
    (hψK : ∀ z, ψ z ≤ K) (x : Rd d) (g : Rd d → ℝ≥0∞) :
    ∫⁻ y, ENNReal.ofReal (ψ (x - y)) * g y ≤ ENNReal.ofReal K * ∫⁻ y in Metric.ball x δ, g y := by
  rw [← lintegral_indicator measurableSet_ball, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun y => ?_
  by_cases hy : y ∈ Metric.ball x δ
  · rw [indicator_of_mem hy]
    gcongr
    exact hψK _
  · rw [indicator_of_notMem hy, mul_zero]
    have h0 : ψ (x - y) = 0 := by
      by_contra h
      have h' := hψs h
      rw [Metric.mem_ball, dist_zero_right, ← dist_eq_norm, dist_comm] at h'
      exact hy h'
    simp [h0]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Subgoal** (Corollary 5.3, `‖η_m * H‖ ≤ ∫ η_m(x - y) |H(y)| dy`). -/
theorem enorm_conv_le (hη : IsStandardMollifier η) (m : ℕ) (H : Rd d → E) (x : Rd d) :
    ‖∫ y, mollifierScale η m (x - y) • H y‖ₑ ≤
      ∫⁻ y, ENNReal.ofReal (mollifierScale η m (x - y)) * ‖H y‖ₑ := by
  refine (enorm_integral_le_lintegral_enorm _).trans (le_of_eq (lintegral_congr fun y => ?_))
  rw [enorm_smul, Real.enorm_eq_ofReal (nonneg_scale hη _ _)]

/-- **Subgoal** (Corollary 5.3, domination `u_m ≤ C M|H| + |H|` for `m ≥ 1`, everywhere, with
`M` the maximal function over all radii and `C = (sup η) |B(0,1)|`). -/
theorem enorm_conv_sub_le (hη : IsStandardMollifier η) {C : ℝ} (hC : ∀ x, η x ≤ C) {m : ℕ}
    (hm : 1 ≤ m) (H : Rd d → E) (x : Rd d) :
    ‖(∫ y, mollifierScale η m (x - y) • H y) - H x‖ₑ ≤
      ENNReal.ofReal C * volume (Metric.ball (0 : Rd d) 1) * localMaximalFunction.full H x +
        ‖H x‖ₑ := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hr : (0 : ℝ) < 1 / (m : ℝ) := by positivity
  refine (enorm_sub_le).trans (add_le_add ?_ le_rfl)
  refine (enorm_conv_le hη m H x).trans ?_
  refine (lintegral_kernel_le (support_scale hη hm) (scale_le hC m) x _).trans ?_
  set s := Metric.ball x (1 / (m : ℝ)) with hs
  have hvol : volume s = ENNReal.ofReal ((1 / (m : ℝ)) ^ d) * volume (Metric.ball (0 : Rd d) 1) := by
    rw [hs, Measure.addHaar_ball_of_pos volume x hr, finrank_euclideanSpace_fin]
  have hs0 : volume s ≠ 0 := (Metric.measure_ball_pos volume x hr).ne'
  have hst : volume s ≠ ∞ := measure_ball_lt_top.ne
  have havg : ∫⁻ y in s, ‖H y‖ₑ = volume s * ⨍⁻ y in s, ‖H y‖ₑ := by
    rw [setLAverage_eq, ENNReal.mul_div_cancel hs0 hst]
  have hM : ⨍⁻ y in s, ‖H y‖ₑ ≤ localMaximalFunction.full H x := by
    unfold localMaximalFunction.full localMaximalFunction
    exact le_iSup₂_of_le (1 / (m : ℝ)) hr (le_iSup_of_le ENNReal.ofReal_lt_top le_rfl)
  rw [havg, hvol]
  have hC0 : 0 ≤ C := (hη.nonneg 0).trans (hC 0)
  have hkey : ENNReal.ofReal (C * (m : ℝ) ^ d) * ENNReal.ofReal ((1 / (m : ℝ)) ^ d) =
      ENNReal.ofReal C := by
    rw [← ENNReal.ofReal_mul (by positivity), mul_assoc, ← mul_pow, mul_one_div_cancel hm0.ne',
      one_pow, mul_one]
  calc ENNReal.ofReal (C * (m : ℝ) ^ d) *
        (ENNReal.ofReal ((1 / (m : ℝ)) ^ d) * volume (Metric.ball (0 : Rd d) 1) *
          ⨍⁻ y in s, ‖H y‖ₑ)
      = ENNReal.ofReal (C * (m : ℝ) ^ d) * ENNReal.ofReal ((1 / (m : ℝ)) ^ d) *
          volume (Metric.ball (0 : Rd d) 1) * ⨍⁻ y in s, ‖H y‖ₑ := by ring
    _ ≤ _ := by rw [hkey]; gcongr

/-- **Subgoal** (Corollary 5.3): `1/m → 0+`. -/
theorem tendsto_one_div_nhdsGT : Tendsto (fun m : ℕ => 1 / (m : ℝ)) atTop (𝓝[>] 0) :=
  tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_atTop_nhds_zero_nat,
    (eventually_ge_atTop 1).mono fun m hm => by
      have : (0 : ℝ) < m := by exact_mod_cast hm
      exact Set.mem_Ioi.2 (by positivity)⟩

/-- **Subgoal** (Corollary 5.3, Lebesgue differentiation): for locally integrable `H`,
`η_m * H → H` almost everywhere, along the full sequence `m → ∞`. -/
theorem ae_tendsto_conv_sub [CompleteSpace E] (hη : IsStandardMollifier η) {H : Rd d → E}
    (hH : LocallyIntegrable H) :
    ∀ᵐ x, Tendsto (fun m : ℕ => ‖(∫ y, mollifierScale η m (x - y) • H y) - H x‖ₑ) atTop
      (𝓝 0) := by
  obtain ⟨C, hC⟩ := exists_bound hη
  have hC0 : 0 ≤ C := (hη.nonneg 0).trans (hC 0)
  filter_upwards [(IsUnifLocDoublingMeasure.vitaliFamily (volume : Measure (Rd d)) 1).ae_tendsto_lintegral_enorm_sub_div
    hH] with x hx
  have hlim := hx.comp (IsUnifLocDoublingMeasure.tendsto_closedBall_filterAt
    (volume : Measure (Rd d)) (K := 1) (x := x) (fun _ : ℕ => x) (fun m => 1 / (m : ℝ))
    tendsto_one_div_nhdsGT (Eventually.of_forall fun m => Metric.mem_closedBall_self (by positivity)))
  set V := volume (Metric.closedBall (0 : Rd d) 1) with hV
  have hB : Tendsto (fun m : ℕ => ENNReal.ofReal C * V *
      ((∫⁻ y in Metric.closedBall x (1 / (m : ℝ)), ‖H y - H x‖ₑ) /
        volume (Metric.closedBall x (1 / (m : ℝ))))) atTop (𝓝 0) := by
    have h := ENNReal.Tendsto.const_mul hlim
      (Or.inr (ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_closedBall_lt_top.ne) :
        (0 : ℝ≥0∞) ≠ 0 ∨ ENNReal.ofReal C * V ≠ ⊤)
    rw [mul_zero] at h
    exact h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hB
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [eventually_ge_atTop 1] with m hm
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hr : (0 : ℝ) < 1 / (m : ℝ) := by positivity
  set ψ := mollifierScale η m with hψ
  have hψcont : Continuous fun y => ψ (x - y) :=
    (contDiff_scale hη m).continuous.comp (continuous_const.sub continuous_id)
  have hψc : HasCompactSupport fun y => ψ (x - y) :=
    (hasCompactSupport_scale hη hm).comp_homeomorph (Homeomorph.subLeft x)
  have hint : Integrable (fun y => ψ (x - y) • H y) :=
    hH.integrable_smul_left_of_hasCompactSupport hψcont hψc
  have hint2 : Integrable (fun y => ψ (x - y) • H x) :=
    (hψcont.integrable_of_hasCompactSupport hψc).smul_const (H x)
  have hψ1 : ∫ y, ψ (x - y) = 1 := by
    rw [integral_sub_left_eq_self ψ volume x]
    exact integral_scale hη hm
  have heq : (∫ y, ψ (x - y) • H y) - H x = ∫ y, ψ (x - y) • (H y - H x) := by
    simp_rw [smul_sub]
    rw [integral_sub hint hint2, integral_smul_const, hψ1, one_smul]
  rw [heq]
  refine (enorm_conv_le hη m (fun y => H y - H x) x).trans ?_
  refine (lintegral_kernel_le (support_scale hη hm) (scale_le hC m) x
    (fun y => ‖H y - H x‖ₑ)).trans ?_
  have hsub : ∫⁻ y in Metric.ball x (1 / (m : ℝ)), ‖H y - H x‖ₑ ≤
      ∫⁻ y in Metric.closedBall x (1 / (m : ℝ)), ‖H y - H x‖ₑ :=
    lintegral_mono_set Metric.ball_subset_closedBall
  refine (mul_le_mul_of_nonneg_left hsub (zero_le)).trans (le_of_eq ?_)
  set s := Metric.closedBall x (1 / (m : ℝ)) with hs
  have hvol : volume s = ENNReal.ofReal ((1 / (m : ℝ)) ^ d) * V := by
    rw [hs, Measure.addHaar_closedBall' volume x hr.le, finrank_euclideanSpace_fin]
  have hs0 : volume s ≠ 0 := (Metric.measure_closedBall_pos volume x hr).ne'
  have hst : volume s ≠ ∞ := measure_closedBall_lt_top.ne
  have hkey : ENNReal.ofReal (C * (m : ℝ) ^ d) * ENNReal.ofReal ((1 / (m : ℝ)) ^ d) =
      ENNReal.ofReal C := by
    rw [← ENNReal.ofReal_mul (by positivity), mul_assoc, ← mul_pow, mul_one_div_cancel hm0.ne',
      one_pow, mul_one]
  calc ENNReal.ofReal (C * (m : ℝ) ^ d) * ∫⁻ y in s, ‖H y - H x‖ₑ
      = ENNReal.ofReal (C * (m : ℝ) ^ d) * (volume s * ((∫⁻ y in s, ‖H y - H x‖ₑ) / volume s)) := by
        rw [ENNReal.mul_div_cancel hs0 hst]
    _ = ENNReal.ofReal (C * (m : ℝ) ^ d) * ENNReal.ofReal ((1 / (m : ℝ)) ^ d) * V *
          ((∫⁻ y in s, ‖H y - H x‖ₑ) / volume s) := by rw [hvol]; ring
    _ = _ := by rw [hkey]

section Brownian

variable {T : ℝ}

/-- **Subgoal** (Corollary 5.3, the event `A_x`): an almost-sure property holds on a measurable
set of full probability. -/
theorem exists_measurableSet_of_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Q : Ω → Prop} (hQ : ∀ᵐ ω ∂P, Q ω) :
    ∃ A : Set Ω, MeasurableSet A ∧ P A = 1 ∧ ∀ ω ∈ A, Q ω := by
  set S := toMeasurable P {ω | ¬ Q ω} with hS
  have hS0 : P S = 0 := by rw [hS, measure_toMeasurable]; exact ae_iff.1 hQ
  refine ⟨Sᶜ, (measurableSet_toMeasurable _ _).compl,
    (prob_compl_eq_zero_iff (measurableSet_toMeasurable _ _).compl).1 (by rw [compl_compl]; exact hS0),
    fun ω hω => ?_⟩
  by_contra h
  exact hω (subset_toMeasurable _ _ h)

/-- **Subgoal** (Corollary 5.3, "Brownian motion spends zero Lebesgue time in each fixed
Lebesgue-null set"): for every starting point, almost surely `B(s) ∉ N` for a.e. `s ∈ (0, T]`. -/
theorem ae_ae_notMem_of_null (hT : 0 ≤ T) {N : Set (Rd d)} (hN : volume N = 0) (x : Rd d) :
    ∀ᵐ ω ∂CanonicalWienerSpace.P (T := T) x, ∀ᵐ s ∂(volume.restrict (Ioc 0 T)),
      CanonicalWienerSpace.B s ω ∉ N := by
  set N' := toMeasurable volume N with hN'
  have hN'm : MeasurableSet N' := measurableSet_toMeasurable _ _
  have hN'0 : volume N' = 0 := by rw [hN', measure_toMeasurable]; exact hN
  set g : Rd d → ℝ≥0∞ := N'.indicator 1 with hg
  have hgm : Measurable g := measurable_one.indicator hN'm
  have hBu := brownianHitting.measurable_B_uncurry (d := d) hT
  have hm : Measurable fun ω : CanonicalWienerSpace d T =>
      ∫⁻ s in Ioc 0 T, g (CanonicalWienerSpace.B s ω) := by
    have : Measurable fun q : CanonicalWienerSpace d T × ℝ => g (CanonicalWienerSpace.B q.2 q.1) :=
      hgm.comp (hBu.comp (measurable_snd.prodMk measurable_fst))
    exact this.lintegral_prod_right'
  have hheat : ∀ r, brownianHitting.heatSemigroup d r g x = 0 := fun r => by
    unfold brownianHitting.heatSemigroup
    have hae : ∀ᵐ z ∂(volume : Measure (Rd d)), z ∉ N' := measure_eq_zero_iff_ae_notMem.1 hN'0
    rw [lintegral_congr_ae (hae.mono fun z hz => show
      ENNReal.ofReal (heatKernel d r (z - x)) * g z = 0 by simp [hg, hz])]
    exact lintegral_zero
  have hE : ∫⁻ ω, (∫⁻ s in Ioc 0 T, g (CanonicalWienerSpace.B s ω))
      ∂CanonicalWienerSpace.P (T := T) x = 0 := by
    rw [appendix_B.lintegral_timeIntegral_eq x hT hgm]
    simp [hheat]
  have hae := (lintegral_eq_zero_iff hm).1 hE
  filter_upwards [hae] with ω hω
  have hsm : Measurable fun s => g (CanonicalWienerSpace.B s ω) :=
    hgm.comp (hBu.comp (measurable_id.prodMk measurable_const))
  have h2 := (lintegral_eq_zero_iff hsm).1 hω
  filter_upwards [h2] with s hs hsN
  have h1 : g (CanonicalWienerSpace.B s ω) = 1 := by
    have hmem : CanonicalWienerSpace.B s ω ∈ N' := subset_toMeasurable _ _ hsN
    simp [hg, hmem]
  have h3 : g (CanonicalWienerSpace.B s ω) = 0 := hs
  rw [h1] at h3
  exact one_ne_zero h3

/-- **Subgoal** (Corollary 5.3, dominated convergence along one path). -/
theorem tendsto_setLIntegral_of_dominated (hT : 0 ≤ T) {u : ℕ → Rd d → ℝ≥0∞} {G : Rd d → ℝ≥0∞}
    (hu : ∀ m, 1 ≤ m → Measurable (u m)) (hle : ∀ m, 1 ≤ m → ∀ z, u m z ≤ G z)
    (ω : CanonicalWienerSpace d T) (hfin : ∫⁻ s in Ioc 0 T, G (CanonicalWienerSpace.B s ω) ≠ ∞)
    (hlim : ∀ᵐ s ∂(volume.restrict (Ioc 0 T)),
      Tendsto (fun m => u m (CanonicalWienerSpace.B s ω)) atTop (𝓝 0)) :
    Tendsto (fun m => ∫⁻ s in Ioc 0 T, u m (CanonicalWienerSpace.B s ω)) atTop (𝓝 0) := by
  have hsm : Measurable fun s => CanonicalWienerSpace.B s ω :=
    (brownianHitting.measurable_B_uncurry (d := d) hT).comp (measurable_id.prodMk measurable_const)
  rw [← tendsto_add_atTop_iff_nat 1]
  have h := tendsto_lintegral_of_dominated_convergence (μ := volume.restrict (Ioc 0 T))
    (fun s => G (CanonicalWienerSpace.B s ω)) (F := fun m s => u (m + 1) (CanonicalWienerSpace.B s ω))
    (f := fun _ => 0) (fun m => (hu _ (by omega)).comp hsm)
    (fun m => Eventually.of_forall fun s => hle _ (by omega) _) hfin
    (hlim.mono fun s hs => (tendsto_add_atTop_iff_nat 1).2 hs)
  simpa using h

variable {π : ℕ → Partition T}

/-- **Subgoal** (Corollary 5.3, `[B]_π = t I_d` on the coordinates): any quadratic-variation
structure along a Brownian path with `[⟨B, e_i⟩]_π(t) = t` has `[B^i]_π(t) = t` on `[0, T]`. -/
theorem qv_eq {ω : CanonicalWienerSpace d T}
    (hQV : HasQuadraticVariation π (CanonicalWienerSpace.path ω))
    (hq : ∀ i : Fin d, ∀ t ∈ Icc 0 T, Tendsto (fun n => discreteQuadraticVariation (π n)
        (fun s => ⟪CanonicalWienerSpace.path ω s, Rd.basisVec i⟫) t) atTop
        (𝓝 (‖Rd.basisVec (d := d) i‖ ^ 2 * t)))
    (i : Fin d) {t : ℝ} (ht : t ∈ Icc 0 T) : (hQV.coord i).qv t = t := by
  have h1 := (hQV.coord i).tendsto t ht
  have h2 := hq i t ht
  have hn : ‖Rd.basisVec (d := d) i‖ = 1 := by simp [Rd.basisVec]
  rw [hn, one_pow, one_mul] at h2
  exact tendsto_nhds_unique h1 h2

/-- **Subgoal** (Corollary 5.3): along a Brownian path, `tr[B]_π(t) = d t` on `[0, T]`. -/
theorem trace_eq {ω : CanonicalWienerSpace d T}
    (hQV : HasQuadraticVariation π (CanonicalWienerSpace.path ω))
    (hq : ∀ i : Fin d, ∀ t ∈ Icc 0 T, Tendsto (fun n => discreteQuadraticVariation (π n)
        (fun s => ⟪CanonicalWienerSpace.path ω s, Rd.basisVec i⟫) t) atTop
        (𝓝 (‖Rd.basisVec (d := d) i‖ ^ 2 * t)))
    {t : ℝ} (ht : t ∈ Icc 0 T) : hQV.trace t = d * t := by
  unfold HasQuadraticVariation.trace
  rw [Finset.sum_congr rfl fun i _ => qv_eq hQV hq i ht]
  simp

/-- **Subgoal** (Corollary 5.3, `μ_B^T = d ∫_0^T δ_{B(s)} ds`): along a Brownian path with
`[B]_π = t I_d`, `d tr[B]_π` restricted to `[0, T]` is `d` times Lebesgue measure on `(0, T]`. -/
theorem traceMeasure_restrict (hT : 0 ≤ T) {ω : CanonicalWienerSpace d T}
    (hQV : HasQuadraticVariation π (CanonicalWienerSpace.path ω))
    (hq : ∀ i : Fin d, ∀ t ∈ Icc 0 T, Tendsto (fun n => discreteQuadraticVariation (π n)
        (fun s => ⟪CanonicalWienerSpace.path ω s, Rd.basisVec i⟫) t) atTop
        (𝓝 (‖Rd.basisVec (d := d) i‖ ^ 2 * t))) :
    hQV.traceMeasure.restrict (Icc 0 T) = ENNReal.ofReal d • volume.restrict (Ioc 0 T) := by
  have h0 : hQV.traceMeasure {0} = 0 := (lemma_4_2.traceMeasure_Ioc hQV le_rfl le_rfl hT).2
  have hIcc : hQV.traceMeasure.restrict (Icc 0 T) = hQV.traceMeasure.restrict (Ioc 0 T) := by
    rw [← Icc_sdiff_left]
    exact (Measure.restrict_congr_set (sdiff_null_ae_eq_self h0)).symm
  rw [hIcc]
  have hfin : ∀ a b : ℝ, hQV.traceMeasure (Ioc a b) ≠ ∞ := fun a b => by
    unfold HasQuadraticVariation.traceMeasure
    rw [StieltjesFunction.measure_Ioc]
    exact ENNReal.ofReal_ne_top
  refine Measure.ext_of_Ioc' _ _ (fun a b _ => ?_) (fun a b _ => ?_)
  · rw [Measure.restrict_apply measurableSet_Ioc]
    exact ne_top_of_le_ne_top (hfin a b) (measure_mono inter_subset_left)
  · rw [Measure.restrict_apply measurableSet_Ioc, Measure.smul_apply,
      Measure.restrict_apply measurableSet_Ioc, Ioc_inter_Ioc, smul_eq_mul]
    set a' := a ⊔ 0
    set b' := b ⊓ T
    rcases le_or_gt a' b' with hab | hab
    · have ha0 : 0 ≤ a' := le_max_right _ _
      have hbT : b' ≤ T := min_le_right _ _
      have hr := (lemma_4_2.traceMeasure_Ioc hQV ha0 hab hbT).1
      rw [trace_eq hQV hq ⟨ha0.trans hab, hbT⟩, trace_eq hQV hq ⟨ha0, hab.trans hbT⟩] at hr
      rw [← ofReal_measureReal (hfin a' b'), hr, Real.volume_Ioc, ← mul_sub,
        ENNReal.ofReal_mul (Nat.cast_nonneg d)]
    · rw [Ioc_eq_empty (not_lt.2 hab.le), measure_empty, measure_empty, mul_zero]

/-- **Subgoal** (Corollary 5.3): `∫ f dμ_B^T = d ∫_0^T f(B(s)) ds` for measurable `f ≥ 0`. -/
theorem lintegral_weightedOccupationMeasure (hT : 0 ≤ T) {ω : CanonicalWienerSpace d T}
    (hQV : HasQuadraticVariation π (CanonicalWienerSpace.path ω))
    (hq : ∀ i : Fin d, ∀ t ∈ Icc 0 T, Tendsto (fun n => discreteQuadraticVariation (π n)
        (fun s => ⟪CanonicalWienerSpace.path ω s, Rd.basisVec i⟫) t) atTop
        (𝓝 (‖Rd.basisVec (d := d) i‖ ^ 2 * t)))
    {f : Rd d → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ z, f z ∂weightedOccupationMeasure hQV =
      ENNReal.ofReal d * ∫⁻ s in Ioc 0 T, f (CanonicalWienerSpace.B s ω) := by
  have hsm : Measurable (CanonicalWienerSpace.path ω) :=
    (brownianHitting.measurable_B_uncurry (d := d) hT).comp (measurable_id.prodMk measurable_const)
  unfold weightedOccupationMeasure
  rw [lintegral_map hf hsm, traceMeasure_restrict hT hQV hq, lintegral_smul_measure]
  rfl

end Brownian

end corollary_5_3

end WeakPathwiseIto


-- ======================================================================
-- Merged from Main/Theorem52Steps.lean (v3 dead-code step: only declarations used by v3 results kept)
-- ======================================================================

/-! ### Lebesgue points of mollifications and polar sets avoided by paths (formerly v2 Theorem 5.2 steps; used by Corollary 5.3)

Appendix C: mollify `F_m := η_m ⋆ F`; the non-Lebesgue points `E₁` of `F` are polar
(Theorem 2.9, [AM71], [Fuk93]); `u_m := ‖∇²F_m - ∇²F‖ → 0` in `L^p` and `W^{s,p}`; the truncated
maximal operator `M_1` is bounded on `L^p` and `W^{s,p}`; `h_m := (M_1 u_m)^p` satisfies the
hypotheses of Lemma B.2; Brownian motion avoids Lebesgue-null sets at the (countably many)
positive partition times; the first partition interval is treated with Lemma B.1; then (10),
Hölder and Lemma A.1 give `‖u_m‖_{W⁰_{B,π}} ≤ C limsup_n ‖h_m‖_{n,1,B}^{1/p}`. Only the first
steps are stubbed here; the path-side steps are stubbed after the plan is approved. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal RealInnerProductSpace Convolution

namespace WeakPathwiseIto

namespace corollary_5_3

variable {d : ℕ} {T : ℝ}

/-- **Subgoal** (Appendix C, mollification at Lebesgue points: `|⨍_s f - c| ≤ ⨍_s |f - c|`). -/
theorem abs_setAverage_sub_le {f : Rd d → ℝ} {s : Set (Rd d)} (hf : IntegrableOn f s)
    (hs0 : volume s ≠ 0) (hst : volume s ≠ ∞) (c : ℝ) :
    |(⨍ y in s, f y) - c| ≤ ⨍ y in s, |f y - c| := by
  have hm : 0 < volume.real s := ENNReal.toReal_pos hs0 hst
  rw [setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul]
  have h : (volume.real s)⁻¹ * (∫ y in s, f y) - c =
      (volume.real s)⁻¹ * ∫ y in s, (f y - c) := by
    rw [integral_sub hf (integrableOn_const hst), setIntegral_const, smul_eq_mul, mul_sub,
      ← mul_assoc, inv_mul_cancel₀ hm.ne', one_mul]
  rw [h, abs_mul, abs_of_pos (inv_pos.2 hm)]
  gcongr
  exact abs_integral_le_integral_abs

/-- **Subgoal** (Appendix C, mollification at Lebesgue points: at a Lebesgue point with value `c`, `F̃(x) = c`). -/
theorem preciseRepresentative_eq_of_tendsto {F : Rd d → ℝ} (hF : LocallyIntegrable F)
    {x : Rd d} {c : ℝ}
    (hc : Tendsto (fun r : ℝ => ⨍ y in Metric.ball x r, |F y - c|) (𝓝[>] 0) (𝓝 0)) :
    preciseRepresentative F x = c := by
  unfold preciseRepresentative
  apply Tendsto.limsup_eq
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hc
  filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
  rw [Real.norm_eq_abs]
  exact abs_setAverage_sub_le ((hF.integrableOn_isCompact (isCompact_closedBall x r)).mono_set
    Metric.ball_subset_closedBall) (Metric.measure_ball_pos _ _ hr).ne' measure_ball_lt_top.ne c

/-- **Subgoal** (Appendix C, mollification at Lebesgue points: `|F * ψ(x) - c| ≤ K ∫_{B(x,r)} |F - c|` for a mollifier `0 ≤ ψ ≤ K`, `∫ ψ = 1`, `supp ψ ⊆ B(0,r)`). -/
theorem abs_mollify_sub_le {F : Rd d → ℝ} (hF : LocallyIntegrable F) {ψ : Rd d → ℝ}
    (hψ0 : ∀ x, 0 ≤ ψ x) (hψ1 : ∫ x, ψ x = 1) {r K : ℝ}
    (hψs : Function.support ψ ⊆ Metric.ball 0 r) (hψb : ∀ x, ψ x ≤ K) (x : Rd d) (c : ℝ) :
    |(∫ y, F y * ψ (x - y)) - c| ≤ K * ∫ y in Metric.ball x r, |F y - c| := by
  have hψi : Integrable ψ := Integrable.of_integral_ne_zero (by rw [hψ1]; norm_num)
  have hψx : Integrable (fun y => ψ (x - y)) := hψi.comp_sub_left x
  have hψx1 : ∫ y, ψ (x - y) = 1 := by rw [integral_sub_left_eq_self]; exact hψ1
  have hK : 0 ≤ K := (hψ0 0).trans (hψb 0)
  have hsupp : ∀ y, y ∉ Metric.ball x r → ψ (x - y) = 0 := fun y hy => by
    by_contra h
    apply hy
    have := hψs h
    rw [mem_ball_zero_iff] at this
    rw [Metric.mem_ball, dist_eq_norm, norm_sub_rev]
    exact this
  have hFb : IntegrableOn F (Metric.ball x r) :=
    (hF.integrableOn_isCompact (isCompact_closedBall x r)).mono_set Metric.ball_subset_closedBall
  have hG : ∀ c' : ℝ, Integrable ((Metric.ball x r).indicator fun y => |F y - c'|) := fun c' =>
    (show IntegrableOn (fun y => |F y - c'|) (Metric.ball x r) volume from
      (hFb.sub (integrableOn_const (C := c') measure_ball_lt_top.ne (by simp))).abs).integrable_indicator
      measurableSet_ball
  have hpt : ∀ c' y, ‖(F y - c') * ψ (x - y)‖ ≤
      K * (Metric.ball x r).indicator (fun y => |F y - c'|) y := fun c' y => by
    by_cases hy : y ∈ Metric.ball x r
    · rw [indicator_of_mem hy, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hψ0 _), mul_comm K]
      exact mul_le_mul_of_nonneg_left (hψb _) (abs_nonneg _)
    · rw [indicator_of_notMem hy, hsupp y hy]; simp
  have hFψ : Integrable (fun y => F y * ψ (x - y)) := by
    refine Integrable.mono' ((hG 0).const_mul K)
      (hF.aestronglyMeasurable.mul hψx.aestronglyMeasurable) (ae_of_all _ fun y => ?_)
    simpa using hpt 0 y
  have heq : (∫ y, F y * ψ (x - y)) - c = ∫ y, (F y - c) * ψ (x - y) := by
    have : (∫ y, F y * ψ (x - y)) - c = (∫ y, F y * ψ (x - y)) - ∫ y, c * ψ (x - y) := by
      rw [integral_const_mul, hψx1, mul_one]
    rw [this, ← integral_sub hFψ (hψx.const_mul c)]
    simp_rw [sub_mul]
  rw [heq, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le ((hG c).const_mul K) (ae_of_all _ (hpt c))).trans
    (le_of_eq ?_)
  rw [integral_const_mul, integral_indicator measurableSet_ball]

/-- **Subgoal** (Appendix C, mollification: `F_m(x) → F̃(x)` at every Lebesgue point). -/
theorem tendsto_mollify_of_isLebesguePoint {F : Rd d → ℝ} (hF : LocallyIntegrable F)
    {ψ : ℕ → Rd d → ℝ} (hψ0 : ∀ n x, 0 ≤ ψ n x) (hψ1 : ∀ n, ∫ x, ψ n x = 1)
    (hψs : ∀ n, Function.support (ψ n) ⊆ Metric.ball 0 (1 / ((n : ℝ) + 1)))
    (hψb : ∃ C : ℝ, ∀ n x, ψ n x ≤ C * ((n : ℝ) + 1) ^ d) {x : Rd d}
    (hx : IsLebesguePoint F x) :
    Tendsto (fun n => ∫ y, F y * ψ n (x - y)) atTop (𝓝 (preciseRepresentative F x)) := by
  obtain ⟨c, hc⟩ := hx
  rw [preciseRepresentative_eq_of_tendsto hF hc]
  obtain ⟨C, hC⟩ := hψb
  set V : ℝ := volume.real (Metric.ball (0 : Rd d) 1)
  have hr : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      Eventually.of_forall fun n => by simp only [mem_Ioi]; positivity⟩
  have hlim := (hc.comp hr).const_mul (C * V)
  rw [mul_zero] at hlim
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) hlim
  have hrn : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  have hvol : volume.real (Metric.ball x (1 / ((n : ℝ) + 1))) =
      (1 / ((n : ℝ) + 1)) ^ d * V := by
    rw [measureReal_def, Measure.addHaar_ball_of_pos _ _ hrn, finrank_euclideanSpace_fin,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
    rfl
  have hint : ∫ y in Metric.ball x (1 / ((n : ℝ) + 1)), |F y - c| =
      volume.real (Metric.ball x (1 / ((n : ℝ) + 1))) *
        ⨍ y in Metric.ball x (1 / ((n : ℝ) + 1)), |F y - c| := by
    rw [setAverage_eq, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀, one_mul]
    exact (ENNReal.toReal_pos (Metric.measure_ball_pos _ _ hrn).ne' measure_ball_lt_top.ne).ne'
  rw [Real.norm_eq_abs]
  refine (abs_mollify_sub_le hF (hψ0 n) (hψ1 n) (hψs n) (hC n) x c).trans (le_of_eq ?_)
  rw [hint, hvol, Function.comp_apply]
  have h1 : ((n : ℝ) + 1) ^ d * (1 / ((n : ℝ) + 1)) ^ d = 1 := by
    rw [← mul_pow, mul_one_div_cancel (by positivity), one_pow]
  calc C * ((n : ℝ) + 1) ^ d * ((1 / ((n : ℝ) + 1)) ^ d * V *
        ⨍ y in Metric.ball x (1 / ((n : ℝ) + 1)), |F y - c|)
      = C * (((n : ℝ) + 1) ^ d * (1 / ((n : ℝ) + 1)) ^ d) * V *
        ⨍ y in Metric.ball x (1 / ((n : ℝ) + 1)), |F y - c| := by ring
    _ = _ := by rw [h1, mul_one]

/-- **Subgoal** (Appendix C, Brownian motion does not enter a polar set at positive times). -/
theorem ae_forall_path_not_mem {E : Set (Rd d)} (hE : IsBrownianPolar d T E) (x₀ : Rd d) :
    ∀ᵐ ω ∂(CanonicalWienerSpace.P (T := T) x₀), ∀ t ∈ Ioc 0 T,
      CanonicalWienerSpace.path ω t ∉ E := by
  refine measure_eq_zero_iff_ae_notMem.1 (hE x₀) |>.mono fun ω hω t ht hmem => hω ?_
  refine ⟨⟨t, ht.1.le, ht.2⟩, ht.1, ?_⟩
  simpa [CanonicalWienerSpace.path, CanonicalWienerSpace.B, ht.1.le, ht.2] using hmem

end corollary_5_3

end WeakPathwiseIto
