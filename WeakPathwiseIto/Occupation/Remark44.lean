/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache-2.0 license as described in file LICENSE.
-/
module

public import Mathlib
public import WeakPathwiseIto.Occupation.PathwiseSobolevSpace
public import WeakPathwiseIto.Smooth.HasQuadraticVariation
public import WeakPathwiseIto.Smooth.PathOscillation
public import WeakPathwiseIto.Basic.WeakLpTendsto
public import WeakPathwiseIto.Occupation.Lemma42
public import WeakPathwiseIto.Main.Corollary53Mollify
public import WeakPathwiseIto.Sobolev.Theorem21First
public import WeakPathwiseIto.Occupation.DiscreteOccupationDensity
public import WeakPathwiseIto.Bessel.IsBrownianPolar
public import WeakPathwiseIto.Bessel.WienerLawExists
public import WeakPathwiseIto.Appendix.BrownianQuadraticVariation

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal RealInnerProductSpace Convolution

namespace WeakPathwiseIto

variable {T : ℝ} {d : ℕ} {π : ℕ → Partition T} {ω : ℝ → Rd d}

/-- **Remark 4.4** (density of the occupation measure). Let `ω ∈ C([0,T]; ℝ^d) ∩ Q_π` with (6)
and `𝓛^{π_n}_ω ⇀ ℓ^{ω,π}_T` in `L^r(ℝ^d)`, `r ∈ (1, ∞]` (weak-* for `r = ∞`), `ℓ ≥ 0`. Then
`ℓ` is the density of the quadratic-variation occupation measure:
`∫ φ ℓ dx = ∫_0^T φ(ω(t)) d tr[ω]_π(t)` for `φ ∈ C_c(ℝ^d)`. -/
theorem remark_4_4_density (hω : ContinuousOn ω (Icc 0 T)) (hQV : HasQuadraticVariation π ω)
    (hosc : pathOscillation.Vanishes ω π) {r : ℝ≥0∞} (_hr : 1 < r) {ℓ : Rd d → ℝ} (_hℓ0 : 0 ≤ ℓ)
    (hweak : WeakLpTendsto r (fun n => discreteOccupationDensity (π n) ω) ℓ)
    {φ : Rd d → ℝ} (hφ : Continuous φ) (hφc : HasCompactSupport φ) :
    ∫ x, φ x * ℓ x = ∫ t in Icc 0 T, φ (ω t) ∂hQV.traceMeasure := by
  have h1 := hweak.2.2 φ (hφ.memLp_of_hasCompactSupport hφc)
  have h2 := lemma_4_2 hω hQV hosc hφ hφc
  rw [weightedOccupationMeasure.integral_eq hω hQV hφ] at h2
  exact tendsto_nhds_unique h1 h2

/-- **Subgoal** (Remark 4.4, Hölder): for `1 < r`, `g ∈ L^{r'}` and `f ∈ L^r`, `g f` is
integrable. -/
theorem remark_4_4.integrable_mul_conj {r : ℝ≥0∞} (hr : 1 < r) {f g : Rd d → ℝ} (hf : MemLp f r)
    (hg : MemLp g r.conjExponent) : Integrable (fun x => g x * f x) := by
  have := ENNReal.HolderConjugate.conjExponent hr.le
  exact hg.integrable_mul hf

/-- **Subgoal** (Remark 4.4, lower vs. Bochner integral): for nonnegative `f, g` with `g f`
integrable, `∫⁻ g f = ∫ g f`. -/
theorem remark_4_4.lintegral_ofReal_mul_eq {f g : Rd d → ℝ} (hf : 0 ≤ f) (hg : 0 ≤ g)
    (hi : Integrable (fun x => g x * f x)) :
    ∫⁻ x, ENNReal.ofReal (g x) * ENNReal.ofReal (f x) = ENNReal.ofReal (∫ x, g x * f x) := by
  rw [ofReal_integral_eq_lintegral_ofReal hi
    (Eventually.of_forall fun x => mul_nonneg (hg x) (hf x))]
  exact lintegral_congr fun x => (ENNReal.ofReal_mul (hg x)).symm

/-- **Remark 4.4** (explicit seminorm). Under the hypotheses of `remark_4_4_density`, for every
`h ∈ L^{r'}(ℝ^d)`, `‖h‖_{W^0_{ω,π}} = ∫ |h(x)| ℓ^{ω,π}_T(x) dx = ‖h‖_{L^1(μ^π_{ω,T})}`. -/
theorem remark_4_4_seminorm (_hω : ContinuousOn ω (Icc 0 T)) (_hQV : HasQuadraticVariation π ω)
    (_hosc : pathOscillation.Vanishes ω π) {r : ℝ≥0∞} (hr : 1 < r) {ℓ : Rd d → ℝ} (hℓ0 : 0 ≤ ℓ)
    (hweak : WeakLpTendsto r (fun n => discreteOccupationDensity (π n) ω) ℓ)
    {E : Type*} [NormedAddCommGroup E] {h : Rd d → E} (hh : MemLp h r.conjExponent) :
    occupationSeminorm π ω h = ∫⁻ x, ‖h x‖ₑ * ENNReal.ofReal (ℓ x) := by
  have hn : MemLp (fun x => ‖h x‖) r.conjExponent := hh.norm
  have hL0 : ∀ n, 0 ≤ discreteOccupationDensity (π n) ω := fun n x =>
    Finset.sum_nonneg fun i _ => discreteOccupationDensity.piece_nonneg _ _ _
  have henorm : ∀ x, ‖h x‖ₑ = ENNReal.ofReal ‖h x‖ := fun x => (ofReal_norm _).symm
  have hseq : ∀ n, ∫⁻ x, ‖h x‖ₑ * ENNReal.ofReal (discreteOccupationDensity (π n) ω x) =
      ENNReal.ofReal (∫ x, ‖h x‖ * discreteOccupationDensity (π n) ω x) := fun n => by
    simp_rw [henorm]
    exact remark_4_4.lintegral_ofReal_mul_eq (hL0 n) (fun x => norm_nonneg _)
      (remark_4_4.integrable_mul_conj hr (hweak.1 n) hn)
  have hlim : ∫⁻ x, ‖h x‖ₑ * ENNReal.ofReal (ℓ x) = ENNReal.ofReal (∫ x, ‖h x‖ * ℓ x) := by
    simp_rw [henorm]
    exact remark_4_4.lintegral_ofReal_mul_eq hℓ0 (fun x => norm_nonneg _)
      (remark_4_4.integrable_mul_conj hr hweak.2.1 hn)
  unfold occupationSeminorm
  simp_rw [hseq, hlim]
  exact ((ENNReal.continuous_ofReal.tendsto _).comp (hweak.2.2 _ hn)).limsup_eq

/-- **Subgoal** (Remark 4.4 inclusion, path convergence): mollifications `F ⋆ ψ_n` of a locally
integrable `F` converge to `F(x)` at every point of continuity `x`. -/
theorem remark_4_4.tendsto_mollify_of_continuousAt {F : Rd d → ℝ} (hF : LocallyIntegrable F)
    {ψ : ℕ → Rd d → ℝ} (hψc : ∀ n, Continuous (ψ n)) (hψk : ∀ n, HasCompactSupport (ψ n))
    (hψ0 : ∀ n x, 0 ≤ ψ n x) (hψ1 : ∀ n, ∫ x, ψ n x = 1)
    (hψs : ∀ n, Function.support (ψ n) ⊆ Metric.ball 0 (1 / ((n : ℝ) + 1))) {x : Rd d}
    (hx : ContinuousAt F x) :
    Tendsto (fun n => ∫ y, F y * ψ n (x - y)) atTop (𝓝 (F x)) := by
  have hcs : ∀ n, Continuous fun y => ψ n (x - y) := fun n => (hψc n).comp (continuous_sub_left x)
  have hks : ∀ n, HasCompactSupport fun y => ψ n (x - y) := fun n =>
    (hψk n).comp_homeomorph (Homeomorph.subLeft x)
  have hint : ∀ n, Integrable fun y => F y * ψ n (x - y) := fun n =>
    hF.integrable_smul_right_of_hasCompactSupport (hcs n) (hks n)
  have hψi : ∀ n, Integrable fun y => ψ n (x - y) := fun n =>
    (hcs n).integrable_of_hasCompactSupport (hks n)
  have hone : ∀ n, ∫ y, ψ n (x - y) = 1 := fun n => by
    rw [integral_sub_left_eq_self (fun z => ψ n z) volume x, hψ1 n]
  refine Metric.tendsto_atTop.2 fun ε hε => ?_
  obtain ⟨δ, hδ, hδF⟩ := Metric.continuousAt_iff.1 hx (ε / 2) (by positivity)
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
  refine ⟨N, fun n hn => ?_⟩
  have hsub : (∫ y, F y * ψ n (x - y)) - F x = ∫ y, (F y - F x) * ψ n (x - y) := by
    simp_rw [sub_mul]
    rw [integral_sub (hint n) ((hψi n).const_mul _), integral_const_mul, hone n, mul_one]
  rw [Real.dist_eq, hsub]
  have hbound : ∀ y, ‖(F y - F x) * ψ n (x - y)‖ ≤ ε / 2 * ψ n (x - y) := fun y => by
    rw [norm_mul, Real.norm_of_nonneg (hψ0 n _)]
    by_cases hy : ψ n (x - y) = 0
    · rw [hy]; simp
    · refine mul_le_mul_of_nonneg_right ?_ (hψ0 n _)
      have hm := hψs n (Function.mem_support.2 hy)
      rw [Metric.mem_ball, dist_zero_right, norm_sub_rev] at hm
      have hn' : 1 / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 1)
      exact (le_of_lt (hδF (by rw [dist_eq_norm]; linarith)))
  calc |∫ y, (F y - F x) * ψ n (x - y)|
      ≤ ∫ y, ε / 2 * ψ n (x - y) :=
        norm_integral_le_of_norm_le ((hψi n).const_mul _) (Eventually.of_forall hbound)
    _ = ε / 2 := by rw [integral_const_mul, hone n, mul_one]
    _ < ε := by linarith

/-- **Subgoal** (Remark 4.4 inclusion, Hölder): for `ℓ ≥ 0`,
`∫ |g| ℓ ≤ ‖g‖_{L^{r'}} ‖ℓ‖_{L^r}`. -/
theorem remark_4_4.lintegral_le_eLpNorm_mul {r : ℝ≥0∞} (hr : 1 < r) {ℓ : Rd d → ℝ} (hℓ0 : 0 ≤ ℓ)
    (hℓm : AEStronglyMeasurable ℓ) {E : Type*} [NormedAddCommGroup E] {g : Rd d → E}
    (hg : AEStronglyMeasurable g) :
    ∫⁻ x, ‖g x‖ₑ * ENNReal.ofReal (ℓ x) ≤ eLpNorm g r.conjExponent volume * eLpNorm ℓ r volume := by
  have := (ENNReal.HolderConjugate.conjExponent hr.le).symm
  have h := eLpNorm_smul_le_mul_eLpNorm_of_pos (μ := volume) (φ := fun x => ‖g x‖) (f := ℓ)
    (p := r.conjExponent) (q := r) (r := 1) one_pos
  have hn : eLpNorm (fun x => ‖g x‖) r.conjExponent volume = eLpNorm g r.conjExponent volume :=
    eLpNorm_norm g hg
  rw [hn] at h
  refine le_trans (le_of_eq ?_) h
  rw [eLpNorm_one_eq_lintegral_enorm (hg.norm.smul hℓm)]
  refine lintegral_congr fun x => ?_
  change _ = ‖‖g x‖ * ℓ x‖ₑ
  rw [enorm_mul, enorm_norm, Real.enorm_of_nonneg (hℓ0 x)]

/-- **Subgoal** (Remark 4.4 inclusion, conjugate exponent): for `1 < r`, `r' = r/(r-1)` is finite,
`r' = ofReal r'.toReal` and `1 ≤ r'.toReal`. -/
theorem remark_4_4.conjExponent_facts {r : ℝ≥0∞} (hr : 1 < r) :
    r.conjExponent ≠ ∞ ∧ ENNReal.ofReal r.conjExponent.toReal = r.conjExponent ∧
      1 ≤ r.conjExponent.toReal := by
  have hne : r.conjExponent ≠ ∞ := by
    unfold ENNReal.conjExponent
    refine ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, ENNReal.inv_ne_top.2 ?_⟩
    exact (tsub_pos_of_lt hr).ne'
  refine ⟨hne, ENNReal.ofReal_toReal hne, ?_⟩
  have h1 : (1 : ℝ≥0∞) ≤ r.conjExponent := by unfold ENNReal.conjExponent; exact le_self_add
  simpa using ENNReal.toReal_mono hne h1

/-- **Subgoal** (Remark 4.4 inclusion, measurability): `ψ ⋆ H - H` is a.e. strongly measurable for
a continuous compactly supported `ψ` and a locally integrable `H`. -/
theorem remark_4_4.aestronglyMeasurable_mollify_sub {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {f : Rd d → E} (hf : LocallyIntegrable f)
    (hfm : AEStronglyMeasurable f) {ψ : Rd d → ℝ} (hψc : Continuous ψ)
    (hψk : HasCompactSupport ψ) :
    AEStronglyMeasurable (fun x => (∫ y, ψ (x - y) • f y) - f x) := by
  have hconv : (fun x => ∫ y, ψ (x - y) • f y) =
      (ψ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) := by
    funext x; rw [convolution_lsmul_swap]
  have hc : Continuous fun x => ∫ y, ψ (x - y) • f y := by
    rw [hconv]; exact hψk.continuous_convolution_left _ hψc hf
  exact hc.aestronglyMeasurable.sub hfm

/-- **Subgoal** (Remark 4.4 inclusion, Hessian convergence): for `H ∈ L^{r'}` and a mollifier
`ψ_n`, `‖ψ_n ⋆ H - H‖_{W^0_{ω,π}} → 0`. -/
theorem remark_4_4.tendsto_seminorm_mollify_sub (hω : ContinuousOn ω (Icc 0 T))
    (hQV : HasQuadraticVariation π ω) (hosc : pathOscillation.Vanishes ω π) {r : ℝ≥0∞}
    (hr : 1 < r) {ℓ : Rd d → ℝ} (hℓ0 : 0 ≤ ℓ)
    (hweak : WeakLpTendsto r (fun n => discreteOccupationDensity (π n) ω) ℓ)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {H : Rd d → E}
    (hHr : MemLp H r.conjExponent) {ψ : ℕ → Rd d → ℝ} (hψc : ∀ n, Continuous (ψ n))
    (hψk : ∀ n, HasCompactSupport (ψ n)) (hψ0 : ∀ n x, 0 ≤ ψ n x) (hψ1 : ∀ n, ∫ x, ψ n x = 1)
    (hψs : ∀ n, Function.support (ψ n) ⊆ Metric.ball 0 (1 / ((n : ℝ) + 1))) :
    Tendsto (fun n => occupationSeminorm π ω (fun x => (∫ y, ψ n (x - y) • H y) - H x)) atTop
      (𝓝 0) := by
  obtain ⟨hne, hof, h1⟩ := remark_4_4.conjExponent_facts hr
  have hHp : MemLp H (ENNReal.ofReal r.conjExponent.toReal) := by rw [hof]; exact hHr
  have hlim := corollary_5_3.tendsto_eLpNorm_mollify_sub h1 hHp hψc hψ0 hψ1 hψs
  rw [hof] at hlim
  have h1' : (1 : ℝ≥0∞) ≤ r.conjExponent := by
    rw [← hof, ← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal h1
  have hHl : LocallyIntegrable H := hHr.locallyIntegrable h1'
  have hm : ∀ n, AEStronglyMeasurable (fun x => (∫ y, ψ n (x - y) • H y) - H x) := fun n =>
    remark_4_4.aestronglyMeasurable_mollify_sub hHl hHr.aestronglyMeasurable (hψc n) (hψk n)
  have hℓ : eLpNorm ℓ r volume ≠ ∞ := hweak.2.1.eLpNorm_ne_top
  have hprod : Tendsto (fun n => eLpNorm (fun x => (∫ y, ψ n (x - y) • H y) - H x)
      r.conjExponent volume * eLpNorm ℓ r volume) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.mul_const hlim (Or.inr hℓ)
  have hev : ∀ᶠ n in atTop,
      eLpNorm (fun x => (∫ y, ψ n (x - y) • H y) - H x) r.conjExponent volume < ∞ :=
    (ENNReal.tendsto_nhds_zero.1 hlim) 1 one_pos |>.mono fun n hn => lt_of_le_of_lt hn ENNReal.one_lt_top
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hprod
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [hev] with n hn
  have hM : MemLp (fun x => (∫ y, ψ n (x - y) • H y) - H x) r.conjExponent volume := hn
  rw [remark_4_4_seminorm hω hQV hosc hr hℓ0 hweak hM]
  exact remark_4_4.lintegral_le_eLpNorm_mul hr hℓ0 hweak.2.1.aestronglyMeasurable (hm n)

/-- **Remark 4.4** (inclusion). Under the hypotheses of `remark_4_4_density`,
`{F ∈ W^{2,1}(ℝ^d) ∩ C(ℝ^d) : ∇²F ∈ L^{r'}(ℝ^d)} ⊆ 𝓦^2_{ω,π}`, `r' = r/(r-1)`. -/
theorem remark_4_4 (hω : ContinuousOn ω (Icc 0 T)) (hQV : HasQuadraticVariation π ω)
    (hosc : pathOscillation.Vanishes ω π) {r : ℝ≥0∞} (hr : 1 < r) {ℓ : Rd d → ℝ} (hℓ0 : 0 ≤ ℓ)
    (hweak : WeakLpTendsto r (fun n => discreteOccupationDensity (π n) ω) ℓ)
    {F : Rd d → ℝ} (hF : MemW 2 1 F) (hFc : Continuous F) {H : Rd d → (Rd d →L[ℝ] Rd d)}
    (hH : IsWeakHessian F H) (hHr : MemLp H r.conjExponent) :
    F ∈ PathwiseSobolevSpace π ω := by
  obtain ⟨ψ, hψs, hψk, hψ0, hψ1, hψb⟩ := theorem_2_1_first.exists_mollifier (d := d)
  obtain ⟨G, hG⟩ := corollary_5_3.exists_isWeakGradient_of_memW (by norm_num) hF
  have hψc : ∀ n, Continuous (ψ n) := fun n => (hψs n).continuous
  have hFl : LocallyIntegrable F := hF.1.locallyIntegrable le_rfl
  refine ⟨hF, fun t _ => preciseRepresentative.Exists.of_continuous hFc (ω t), H, hH, ⟨{
    seq := fun m x => ∫ y, F y * ψ m (x - y)
    smooth := fun m _ => (corollary_5_3.mollify_mem hF (hψs m) (hψk m)).1
    sobolev := fun m _ => (corollary_5_3.mollify_mem hF (hψs m) (hψk m)).2
    tendsto_path := fun t _ => by
      rw [preciseRepresentative.eq_of_continuous hFc]
      exact remark_4_4.tendsto_mollify_of_continuousAt hFl hψc hψk hψ0 hψ1 hψb hFc.continuousAt
    tendsto_hessian := ?_ }⟩⟩
  have heq : ∀ m, (fun x => smoothHessian (fun z => ∫ y, F y * ψ m (z - y)) x - H x) =
      fun x => (∫ y, ψ m (x - y) • H y) - H x := fun m => by
    funext x; rw [corollary_5_3.smoothHessian_convolution hG hH (hψs m) (hψk m) x]
  simp_rw [heq]
  have : CompleteSpace (Rd d →L[ℝ] Rd d) := FiniteDimensional.complete ℝ _
  exact remark_4_4.tendsto_seminorm_mollify_sub hω hQV hosc hr hℓ0 hweak hHr hψc hψk hψ0 hψ1 hψb

end WeakPathwiseIto


-- ======================================================================
-- Merged from Occupation/Remark44Integrability.lean (v3 renumbering: one file per numbered result)
-- ======================================================================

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


-- ======================================================================
-- Merged from Occupation/Remark44PolarPoints.lean (v3 renumbering: one file per numbered result)
-- ======================================================================

/-!
# Remark 4.4 (v3, last paragraph): the Brownian range is Lebesgue-null for d ≥ 2

For Brownian motion in dimension `d ≥ 2` this holds almost surely: in these dimensions every
singleton is polar, and Fubini's theorem then shows that the range of the Brownian path is a
Lebesgue-null set.

* singletons are (1,2)-polar for d ≥ 2 (test functions h = min(g_1, n)·1_ball / a_n, with
  a_n = ‖min(g_1,n)·1_ball‖₂² → ∞ because g_1(z) ≍ |z|^{1-d} and |z|^{2-2d} is not
  integrable near 0 for d ≥ 2), hence Brownian-polar (Definition 2.8, cited by v3 to [Fuk93]);
* Fubini over (ω, y) gives Leb(B([0,T])) = 0, ℙ_x-a.s.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal

namespace WeakPathwiseIto

namespace remark_4_4

variable {d : ℕ}

/-- **Subgoal** (Remark 4.4, singletons polar for d ≥ 2): `∫_{B̄(0,δ)} g_1² = ∞` for every `δ > 0`
when `d ≥ 2`. -/
theorem lintegral_besselKernel_sq_eq_top (hd : 2 ≤ d) {δ : ℝ} (hδ : 0 < δ) :
    ∫⁻ z in closedBall (0 : Rd d) δ, ENNReal.ofReal (besselKernel d 1 z) ^ 2 = ⊤ := by
  have hd1 : (1 : ℝ) < d := by exact_mod_cast hd
  obtain ⟨γ, hγ, hlim⟩ := besselKernel.asymptotic_origin (d := d) one_pos hd1
  have hev : ∀ᶠ z in 𝓝[≠] (0 : Rd d), γ⁻¹ / 2 < ‖z‖ ^ ((d : ℝ) - 1) * besselKernel d 1 z :=
    hlim.eventually (lt_mem_nhds (by have := inv_pos.2 hγ; linarith))
  obtain ⟨ε, hε, hεb'⟩ := Metric.mem_nhdsWithin_iff.1 hev
  have hεb : ∀ {z : Rd d}, dist z 0 < ε → z ≠ 0 → γ⁻¹ / 2 < ‖z‖ ^ ((d : ℝ) - 1) * besselKernel d 1 z :=
    fun hz hz0 => hεb' ⟨hz, hz0⟩
  set ρ := min δ (ε / 2) with hρ
  have hρ0 : 0 < ρ := lt_min hδ (by linarith)
  set c : ℝ := γ⁻¹ / 2 with hc
  have hc0 : 0 < c := by positivity
  -- pointwise lower bound on the punctured ball
  have hlow : ∀ z : Rd d, z ≠ 0 → ‖z‖ ≤ ρ →
      ENNReal.ofReal ((c ^ 2) * ‖z‖ ^ (-(2 * (d : ℝ) - 2))) ≤
        ENNReal.ofReal (besselKernel d 1 z) ^ 2 := by
    intro z hz hzρ
    have hz0 : 0 < ‖z‖ := norm_pos_iff.2 hz
    have hzε : dist z 0 < ε := by
      rw [dist_zero_right]; have := min_le_right δ (ε / 2); linarith
    have hb := hεb hzε hz
    have hpow : 0 < ‖z‖ ^ ((d : ℝ) - 1) := Real.rpow_pos_of_pos hz0 _
    have hg : c * ‖z‖ ^ (-((d : ℝ) - 1)) ≤ besselKernel d 1 z := by
      rw [Real.rpow_neg hz0.le, ← div_eq_mul_inv, div_le_iff₀ hpow]
      linarith [mul_comm (‖z‖ ^ ((d : ℝ) - 1)) (besselKernel d 1 z)]
    have hcz : 0 ≤ c * ‖z‖ ^ (-((d : ℝ) - 1)) := by positivity
    rw [← ENNReal.ofReal_pow (hcz.trans hg)]
    refine ENNReal.ofReal_le_ofReal ?_
    calc c ^ 2 * ‖z‖ ^ (-(2 * (d : ℝ) - 2)) = (c * ‖z‖ ^ (-((d : ℝ) - 1))) ^ 2 := by
          rw [mul_pow, ← Real.rpow_natCast (‖z‖ ^ _) 2, ← Real.rpow_mul hz0.le]
          congr 2; push_cast; ring
      _ ≤ besselKernel d 1 z ^ 2 := pow_le_pow_left₀ hcz hg 2
  -- the ball B̄(m, |m|) with |m| = ρ/2 sits in B̄(0, ρ) ⊆ B̄(0, δ)
  obtain ⟨m, hm⟩ : ∃ m : Rd d, ‖m‖ = ρ / 2 := by
    have : 0 < d := by omega
    refine ⟨(ρ / 2) • EuclideanSpace.single ⟨0, this⟩ 1, ?_⟩
    rw [norm_smul, EuclideanSpace.single, PiLp.norm_single, norm_one, mul_one,
      Real.norm_of_nonneg (by positivity)]
  have hm0 : m ≠ 0 := by intro h; rw [h, norm_zero] at hm; linarith
  have hsub : closedBall m ‖m‖ ⊆ closedBall (0 : Rd d) ρ := fun z hz => by
    rw [mem_closedBall, dist_zero_right]
    rw [mem_closedBall, dist_eq_norm] at hz
    calc ‖z‖ = ‖(z - m) + m‖ := by congr 1; abel
      _ ≤ ‖z - m‖ + ‖m‖ := norm_add_le _ _
      _ ≤ ρ := by linarith
  have hsub' : closedBall (0 : Rd d) ρ ⊆ closedBall 0 δ := closedBall_subset_closedBall (min_le_left _ _)
  have : Nontrivial (Rd d) := nontrivial_of_ne m 0 hm0
  have hs : (d : ℝ) ≤ 2 * (d : ℝ) - 2 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hni := not_integrableOn_rpow_closedBall (d := d) (by omega) hm0 hs
  have htop : ∫⁻ z in closedBall m ‖m‖, ENNReal.ofReal (‖z‖ ^ (-(2 * (d : ℝ) - 2))) = ⊤ := by
    by_contra hne
    refine hni ⟨((measurable_norm.pow_const _).aestronglyMeasurable), ?_⟩
    rw [HasFiniteIntegral]
    refine lt_of_le_of_lt (le_of_eq (lintegral_congr fun z => ?_)) (lt_top_iff_ne_top.2 hne)
    rw [Real.enorm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  have htop' : ∫⁻ z in closedBall m ‖m‖,
      ENNReal.ofReal ((c ^ 2) * ‖z‖ ^ (-(2 * (d : ℝ) - 2))) = ⊤ := by
    simp_rw [ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ c ^ 2)]
    rw [lintegral_const_mul _ (measurable_norm.pow_const _).ennreal_ofReal, htop,
      ENNReal.mul_top (by simp [hc0.ne'])]
  refine eq_top_iff.2 (htop'.symm.le.trans ?_)
  calc ∫⁻ z in closedBall m ‖m‖, ENNReal.ofReal ((c ^ 2) * ‖z‖ ^ (-(2 * (d : ℝ) - 2)))
      ≤ ∫⁻ z in closedBall m ‖m‖, ENNReal.ofReal (besselKernel d 1 z) ^ 2 := by
        refine setLIntegral_mono_ae ?_ ?_
        · exact ((besselCapacity.lowerSemicontinuous_besselKernel (d := d) one_pos).measurable.pow_const 2).aemeasurable
        · refine (measure_eq_zero_iff_ae_notMem.1 (measure_singleton (0 : Rd d))).mono
            fun z hz hzK => ?_
          exact hlow z hz (by simpa [dist_zero_right] using hsub hzK)
    _ ≤ ∫⁻ z in closedBall 0 δ, ENNReal.ofReal (besselKernel d 1 z) ^ 2 :=
        lintegral_mono_set (hsub.trans hsub')


/-- **Subgoal** (Remark 4.4, singletons polar for d ≥ 2): every admissible test function bounds the
capacity (Definition 2.7). -/
theorem besselCapacity_le_of_admissible {α : ℝ} {p : ℝ≥0∞} {S : Set (Rd d)} {h : Rd d → ℝ}
    (hm : Measurable h) (h0 : 0 ≤ h) (hS : ∀ x ∈ S, 1 ≤ BesselSpace.nonnegPotential d α h x) :
    besselCapacity d α p S ≤ eLpNorm h p volume ^ p.toReal :=
  iInf_le_of_le h (iInf_le_of_le hm (iInf_le_of_le h0 (iInf_le _ hS)))

/-- **Subgoal** (Remark 4.4, singletons polar for d ≥ 2): `g_1` is measurable. -/
theorem measurable_besselKernel_one : Measurable (besselKernel d 1) := by
  have h := (besselCapacity.lowerSemicontinuous_besselKernel (d := d) one_pos).measurable
  have : besselKernel d 1 = fun z => (ENNReal.ofReal (besselKernel d 1 z)).toReal := by
    funext z; rw [ENNReal.toReal_ofReal (besselKernel.nonneg one_pos z)]
  rw [this]; exact h.ennreal_toReal

/-- **Subgoal** (Remark 4.4, singletons polar for d ≥ 2): the truncated kernel
`v_n = min(g_1, n) 1_{B̄(0,1)}`. -/
def truncKernel (d : ℕ) (n : ℕ) : Rd d → ℝ :=
  (closedBall (0 : Rd d) 1).indicator fun z => min (besselKernel d 1 z) n

namespace truncKernel

/-- **Subgoal** (Remark 4.4, singletons polar for d ≥ 2). -/
theorem measurable (n : ℕ) : Measurable (truncKernel d n) :=
  (measurable_besselKernel_one.min measurable_const).indicator isClosed_closedBall.measurableSet

/-- **Subgoal** (Remark 4.4, singletons polar for d ≥ 2). -/
theorem nonneg (n : ℕ) (z : Rd d) : 0 ≤ truncKernel d n z := by
  unfold truncKernel
  by_cases hz : z ∈ closedBall (0 : Rd d) 1
  · rw [indicator_of_mem hz]; exact le_min (besselKernel.nonneg one_pos z) n.cast_nonneg
  · rw [indicator_of_notMem hz]

/-- **Subgoal** (Remark 4.4, singletons polar for d ≥ 2). -/
theorem le_kernel (n : ℕ) (z : Rd d) : truncKernel d n z ≤ besselKernel d 1 z := by
  unfold truncKernel
  by_cases hz : z ∈ closedBall (0 : Rd d) 1
  · rw [indicator_of_mem hz]; exact min_le_left _ _
  · rw [indicator_of_notMem hz]; exact besselKernel.nonneg one_pos z

/-- **Subgoal** (Remark 4.4, singletons polar for d ≥ 2): `a_n = ‖v_n‖₂² < ∞`. -/
theorem lintegral_sq_lt_top (n : ℕ) :
    ∫⁻ z, ENNReal.ofReal (truncKernel d n z) ^ 2 < ⊤ := by
  refine lt_of_le_of_lt (lintegral_mono fun z => ?_ : _ ≤ ∫⁻ z,
    (closedBall (0 : Rd d) 1).indicator (fun _ => ENNReal.ofReal n ^ 2) z) ?_
  · unfold truncKernel
    by_cases hz : z ∈ closedBall (0 : Rd d) 1
    · rw [indicator_of_mem hz, indicator_of_mem hz]
      exact pow_le_pow_left₀ bot_le (ENNReal.ofReal_le_ofReal (min_le_right _ _)) 2
    · rw [indicator_of_notMem hz, indicator_of_notMem hz]; simp
  · rw [lintegral_indicator_const isClosed_closedBall.measurableSet]
    exact ENNReal.mul_lt_top (by simp) measure_closedBall_lt_top

/-- **Subgoal** (Remark 4.4, singletons polar for d ≥ 2): `a_n → ∞` (monotone convergence and
`∫_{B̄(0,1)} g_1² = ∞`). -/
theorem tendsto_lintegral_sq (hd : 2 ≤ d) :
    Tendsto (fun n : ℕ => ∫⁻ z, ENNReal.ofReal (truncKernel d n z) ^ 2) atTop (𝓝 ⊤) := by
  have hlim := lintegral_tendsto_of_tendsto_of_monotone (μ := (volume : Measure (Rd d)))
    (f := fun (n : ℕ) z => ENNReal.ofReal (truncKernel d n z) ^ 2)
    (F := fun z => (closedBall (0 : Rd d) 1).indicator
      (fun z => ENNReal.ofReal (besselKernel d 1 z) ^ 2) z)
    (fun n => ((measurable n).ennreal_ofReal.pow_const 2).aemeasurable)
    (Eventually.of_forall fun z n m hnm => by
      refine pow_le_pow_left₀ bot_le (ENNReal.ofReal_le_ofReal ?_) 2
      unfold truncKernel
      by_cases hz : z ∈ closedBall (0 : Rd d) 1
      · rw [indicator_of_mem hz, indicator_of_mem hz]
        exact min_le_min_left _ (by exact_mod_cast hnm)
      · rw [indicator_of_notMem hz, indicator_of_notMem hz])
    (Eventually.of_forall fun z => by
      unfold truncKernel
      by_cases hz : z ∈ closedBall (0 : Rd d) 1
      · simp only [indicator_of_mem hz]
        obtain ⟨N, hN⟩ := exists_nat_ge (besselKernel d 1 z)
        refine tendsto_const_nhds.congr' (eventually_atTop.2 ⟨N, fun n hn => ?_⟩)
        have : besselKernel d 1 z ≤ n := hN.trans (by exact_mod_cast hn)
        simp only [min_eq_left this]
      · simp only [indicator_of_notMem hz]
        simp)
  rwa [lintegral_indicator isClosed_closedBall.measurableSet,
    lintegral_besselKernel_sq_eq_top hd one_pos] at hlim

end truncKernel

/-- **Subgoal** (Remark 4.4, singletons polar for d ≥ 2): for `d ≥ 2` every singleton is
`(1,2)`-polar, `B_{1,2}({x}) = 0`. Test functions `h_n(y) = a_n⁻¹ v_n(x - y)`:
`g_1 ⋆ h_n(x) ≥ 1` and `‖h_n‖₂² = a_n⁻¹ → 0`. -/
theorem isNull_singleton (hd : 2 ≤ d) (x : Rd d) : besselCapacity.IsNull d 1 2 {x} := by
  set a : ℕ → ℝ≥0∞ := fun n => ∫⁻ z, ENNReal.ofReal (truncKernel d n z) ^ 2 with ha
  have hbound : ∀ n, 1 < a n → besselCapacity d 1 2 {x} ≤ (a n)⁻¹ := by
    intro n han
    have hfin : a n ≠ ⊤ := (truncKernel.lintegral_sq_lt_top n).ne
    have ha0 : a n ≠ 0 := (zero_lt_one.trans han).ne'
    set c : ℝ := (a n).toReal⁻¹ with hc
    have hc0 : 0 ≤ c := inv_nonneg.2 ENNReal.toReal_nonneg
    have hcE : ENNReal.ofReal c = (a n)⁻¹ := by
      rw [hc, ENNReal.ofReal_inv_of_pos (ENNReal.toReal_pos ha0 hfin), ENNReal.ofReal_toReal hfin]
    set u : Rd d → ℝ := fun y => truncKernel d n (x - y) with hu
    have hum : Measurable u := (truncKernel.measurable n).comp (measurable_const.sub measurable_id)
    have hpot : a n ≤ BesselSpace.nonnegPotential d 1 u x := by
      simp only [BesselSpace.nonnegPotential, one_ne_zero, ite_false]
      calc a n = ∫⁻ y, ENNReal.ofReal (truncKernel d n (x - y)) ^ 2 :=
            (lintegral_sub_left_eq_self (fun z => ENNReal.ofReal (truncKernel d n z) ^ 2) x).symm
        _ ≤ _ := lintegral_mono fun y => by
            rw [sq]
            exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (truncKernel.le_kernel n _)) _
    refine (besselCapacity_le_of_admissible (h := fun y => c * u y) (measurable_const.mul hum)
      (fun y => mul_nonneg hc0 (truncKernel.nonneg n _)) ?_).trans (le_of_eq ?_)
    · intro y hy
      rw [mem_singleton_iff.1 hy, BesselSpace.nonnegPotential_const_mul one_ne_zero hc0, hcE]
      calc (1 : ℝ≥0∞) = (a n)⁻¹ * a n := (ENNReal.inv_mul_cancel ha0 hfin).symm
        _ ≤ _ := mul_le_mul_right hpot _
    · rw [eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top, ← ENNReal.rpow_mul,
        ENNReal.toReal_ofNat, show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one]
      calc ∫⁻ y, ‖c * u y‖ₑ ^ (2 : ℝ)
          = ∫⁻ y, ENNReal.ofReal c ^ 2 * ENNReal.ofReal (truncKernel d n (x - y)) ^ 2 := by
            refine lintegral_congr fun y => ?_
            rw [Real.enorm_of_nonneg (mul_nonneg hc0 (truncKernel.nonneg n _)),
              ENNReal.ofReal_mul hc0, ENNReal.rpow_two, mul_pow]
        _ = ENNReal.ofReal c ^ 2 * a n := by
            rw [lintegral_const_mul' _ _ (by simp),
              lintegral_sub_left_eq_self (fun z => ENNReal.ofReal (truncKernel d n z) ^ 2) x]
        _ = (a n)⁻¹ := by
            rw [hcE, sq, mul_assoc, ENNReal.inv_mul_cancel ha0 hfin, mul_one]
      exact (measurable_const.mul hum).aestronglyMeasurable
  have hlim := truncKernel.tendsto_lintegral_sq (d := d) hd
  have hinv : Tendsto (fun n => (a n)⁻¹) atTop (𝓝 0) := by
    simpa using tendsto_inv_iff.2 hlim
  refine le_antisymm (ge_of_tendsto hinv ?_) bot_le
  exact (hlim.eventually (lt_mem_nhds ENNReal.one_lt_top)).mono fun n hn => hbound n hn

/-- **Subgoal** (Remark 4.4, singletons polar for d ≥ 2): for `d ≥ 2`, `T > 0`, singletons are polar
for Brownian motion (Definition 2.8, cited by v3 to [Fuk93], via `IsBrownianPolar.iff_isNull`). -/
theorem isBrownianPolar_singleton {T : ℝ} (hT : 0 < T) (hd : 2 ≤ d) (x : Rd d) :
    IsBrownianPolar d T {x} :=
  (IsBrownianPolar.iff_isNull hT _).2 (isNull_singleton hd x)

/-- **Remark 4.4** (Brownian range): for `d ≥ 2` and `T > 0`, the Brownian range `B([0,T])` has
Lebesgue measure zero `ℙ_x`-almost surely, for every starting point `x` (singletons are polar, then
Fubini over `(ω, y)`). -/
theorem remark_4_4_brownian_range_null {T : ℝ} (hT : 0 < T) (hd : 2 ≤ d) (x : Rd d) :
    ∀ᵐ (ω : CanonicalWienerSpace d T) ∂(CanonicalWienerSpace.P (T := T) x),
      (volume : Measure (Rd d)) (Set.range ⇑ω) = 0 := by
  have := CanonicalWienerSpace.isProbabilityMeasure_P (d := d) (T := T) x
  have : Nontrivial (Rd d) := by
    have h0 : 0 < d := by omega
    refine nontrivial_of_ne (EuclideanSpace.single ⟨0, h0⟩ (1 : ℝ)) 0 fun h => ?_
    have := congrArg (fun v : Rd d => v ⟨0, h0⟩) h
    simp at this
  set P := CanonicalWienerSpace.P (T := T) x
  let t0 : Icc (0 : ℝ) T := ⟨0, le_refl _, hT.le⟩
  set S : Set (CanonicalWienerSpace d T × Rd d) := {p | p.2 ∈ Set.range p.1} with hS
  set S0 : Set (CanonicalWienerSpace d T × Rd d) := {p | p.1 t0 = p.2} with hS0
  have hev : Continuous fun q : (CanonicalWienerSpace d T × Rd d) × Icc (0 : ℝ) T => q.1.1 q.2 :=
    continuous_fst.fst.eval continuous_snd
  have hSc : IsClosed S := by
    have hC : IsClosed {q : (CanonicalWienerSpace d T × Rd d) × Icc (0 : ℝ) T | q.1.1 q.2 = q.1.2} :=
      isClosed_eq hev continuous_fst.snd
    have hEq : S = Prod.fst '' {q : (CanonicalWienerSpace d T × Rd d) × Icc (0 : ℝ) T |
        q.1.1 q.2 = q.1.2} := by
      ext ⟨ω, y⟩
      constructor
      · rintro ⟨t, ht⟩; exact ⟨((ω, y), t), ht, rfl⟩
      · rintro ⟨⟨⟨ω', y'⟩, t⟩, ht, he⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
        exact ⟨t, ht⟩
    rw [hEq]
    exact isClosedMap_fst_of_compactSpace (X := CanonicalWienerSpace d T × Rd d)
      (Y := Icc (0 : ℝ) T) _ hC
  have hS0c : IsClosed S0 :=
    isClosed_eq (continuous_fst.eval_const t0) continuous_snd
  have hSm := hSc.measurableSet
  have hS0m := hS0c.measurableSet
  -- the y-sections of S are contained in {B(0) = y} ∪ {hit y after 0}
  have hsec : ∀ y, P ((fun ω => (ω, y)) ⁻¹' S) ≤ P ((fun ω => (ω, y)) ⁻¹' S0) := by
    intro y
    have hpol := isBrownianPolar_singleton hT hd y x
    refine (measure_mono (fun ω hω => ?_)).trans ((measure_union_le ((fun ω => (ω, y)) ⁻¹' S0)
      {ω : CanonicalWienerSpace d T | ∃ t : Icc (0 : ℝ) T, 0 < (t : ℝ) ∧ ω t ∈ ({y} : Set (Rd d))}).trans
      (by rw [hpol, add_zero]))
    obtain ⟨t, ht⟩ := hω
    by_cases h0 : (t : ℝ) = 0
    · left
      have : t = t0 := Subtype.ext h0
      show ω t0 = y
      rw [← this]; exact ht
    · right
      exact ⟨t, lt_of_le_of_ne t.2.1 (Ne.symm h0), ht⟩
  have hprod0 : (P.prod volume) S0 = 0 := by
    rw [Measure.prod_apply hS0m]
    refine lintegral_eq_zero_of_ae_eq_zero (Eventually.of_forall fun ω => ?_)
    have : Prod.mk ω ⁻¹' S0 = {ω t0} := by ext y; simp [hS0, eq_comm]
    simp [this]
  have hprod : (P.prod volume) S = 0 := by
    rw [Measure.prod_apply_symm hSm]
    refine le_antisymm ?_ bot_le
    calc ∫⁻ y, P ((fun ω => (ω, y)) ⁻¹' S) ≤ ∫⁻ y, P ((fun ω => (ω, y)) ⁻¹' S0) :=
          lintegral_mono hsec
      _ = 0 := by rw [← Measure.prod_apply_symm hS0m, hprod0]
  rw [Measure.prod_apply hSm] at hprod
  have hz := (lintegral_eq_zero_iff (measurable_measure_prodMk_left hSm)).1 hprod
  refine hz.mono fun ω hω => ?_
  have : Prod.mk ω ⁻¹' S = Set.range ⇑ω := by ext y; simp [hS]
  simpa [this] using hω

/-- **Remark 4.4** (Brownian range, path form): for `d ≥ 2`, `T > 0`, `ℙ_x`-a.s. the path
`t ↦ B(t)` has Lebesgue-null range `B([0,T])`, the hypothesis `hnull` of
`remark_4_4_not_weakLpTendsto`. -/
theorem remark_4_4_brownian_path_range_null {T : ℝ} (hT : 0 < T) (hd : 2 ≤ d) (x : Rd d) :
    ∀ᵐ ω ∂(CanonicalWienerSpace.P (T := T) x),
      volume (CanonicalWienerSpace.path ω '' Icc 0 T) = 0 := by
  refine (remark_4_4_brownian_range_null hT hd x).mono fun ω hω => ?_
  have : CanonicalWienerSpace.path ω '' Icc 0 T = Set.range ⇑ω := by
    ext y
    simp only [mem_image, Set.mem_range, CanonicalWienerSpace.path, CanonicalWienerSpace.B]
    constructor
    · rintro ⟨t, ht, rfl⟩; exact ⟨⟨t, ht⟩, by simp [ht]⟩
    · rintro ⟨t, rfl⟩; exact ⟨t, t.2, by simp [t.2]⟩
  rw [this]; exact hω

/-- **Subgoal** (Remark 4.4, Brownian case): `t ↦ B(t)` is continuous on `[0,T]`. -/
theorem continuousOn_brownianPath {T : ℝ} (ω : CanonicalWienerSpace d T) :
    ContinuousOn (CanonicalWienerSpace.path ω) (Icc 0 T) := by
  rw [continuousOn_iff_continuous_domRestrict]
  have : (Icc 0 T).domRestrict (CanonicalWienerSpace.path ω) = ω := by
    funext t
    show CanonicalWienerSpace.B t ω = ω t
    simp [CanonicalWienerSpace.B, t.2]
  rw [this]; exact ω.continuous

/-- **Subgoal** (Remark 4.4, Brownian case): `∑ (2Δy)² = 4 ∑ (Δy)²`. -/
theorem discreteQuadraticVariation_add_self {T : ℝ} (p : Partition T) (y : ℝ → ℝ) (t : ℝ) :
    discreteQuadraticVariation p (fun s => y s + y s) t = 4 * discreteQuadraticVariation p y t := by
  unfold discreteQuadraticVariation
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- **Subgoal** (Remark 4.4, Brownian case): if `[ω]_{ii}(t) = t` on `[0,T]` for all `i`, then
`tr[ω]_π(t) = d t` there. -/
theorem trace_eq_of_covariation {T : ℝ} {π : ℕ → Partition T} {ω : ℝ → Rd d}
    (h : HasQuadraticVariation π ω) (hcov : ∀ i j : Fin d, ∀ t, h.covariation i j t = if i = j then t else 0)
    {t : ℝ} (ht : t ∈ Icc 0 T) : h.trace t = d * t := by
  have hq : ∀ i, (h.coord i).qv t = t := by
    intro i
    have h4 : (h.pair i i).qv t = 4 * (h.coord i).qv t := by
      refine tendsto_nhds_unique ((h.pair i i).tendsto t ht) ?_
      simp_rw [discreteQuadraticVariation_add_self]
      exact ((h.coord i).tendsto t ht).const_mul 4
    have hc := hcov i i t
    simp only [HasQuadraticVariation.covariation, h4, ite_true] at hc
    linarith
  simp [HasQuadraticVariation.trace, hq]

/-- **Remark 4.4** (Brownian motion, `d ≥ 2`): for `T > 0` and `∑_n |π_n| < ∞`, `ℙ_x`-almost surely
the Brownian path has Lebesgue-null range and quadratic variation with nonzero trace, so the
weak-`L^r` hypothesis of Remark 4.4 fails: `𝓛^{π_n}_B` has no weak `L^r` limit `ℓ ≥ 0`,
`1 < r ≤ ∞`. -/
theorem remark_4_4_brownian_not_weakLpTendsto {T : ℝ} (hT : 0 < T) (hd : 2 ≤ d)
    {π : ℕ → Partition T} (hπ : Summable fun n => (π (n + 1)).mesh) (x : Rd d) :
    ∀ᵐ ω ∂(CanonicalWienerSpace.P (T := T) x),
      volume (CanonicalWienerSpace.path ω '' Icc 0 T) = 0 ∧
      ∃ hQV : HasQuadraticVariation π (CanonicalWienerSpace.path ω),
        hQV.traceMeasure (Icc 0 T) ≠ 0 ∧
        ∀ r : ℝ≥0∞, 1 < r → ∀ ℓ : Rd d → ℝ, 0 ≤ ℓ →
          ¬ WeakLpTendsto r (fun n => discreteOccupationDensity (π n)
            (CanonicalWienerSpace.path ω)) ℓ := by
  have hmesh : Tendsto (fun n => (π n).mesh) atTop (𝓝 0) :=
    (tendsto_add_atTop_iff_nat 1).1 hπ.tendsto_atTop_zero
  filter_upwards [remark_4_4_brownian_path_range_null hT hd x,
    appendix_B.ae_hasQuadraticVariation hT hπ x] with ω hnull hqv
  obtain ⟨hQV, hcov⟩ := hqv
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have htr : hQV.traceMeasure (Icc 0 T) ≠ 0 := by
    have hI := (lemma_4_2.traceMeasure_Ioc hQV le_rfl hT.le le_rfl).1
    rw [trace_eq_of_covariation hQV hcov ⟨hT.le, le_rfl⟩,
      trace_eq_of_covariation hQV hcov ⟨le_rfl, hT.le⟩, mul_zero, sub_zero] at hI
    intro h0
    have : hQV.traceMeasure (Ioc 0 T) = 0 := measure_mono_null Ioc_subset_Icc_self h0
    rw [measureReal_def, this, ENNReal.toReal_zero] at hI
    nlinarith
  refine ⟨hnull, hQV, htr, fun r hr ℓ hℓ => ?_⟩
  exact remark_4_4_not_weakLpTendsto (continuousOn_brownianPath ω) hQV
    (pathOscillation.vanishes_of_mesh (continuousOn_brownianPath ω) hmesh) hnull htr hr hℓ

end remark_4_4

end WeakPathwiseIto
