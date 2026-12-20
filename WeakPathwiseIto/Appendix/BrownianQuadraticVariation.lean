/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache-2.0 license as described in file LICENSE.
-/
module

public import Mathlib
public import WeakPathwiseIto.Stochastic.BrownianLaw
public import WeakPathwiseIto.Smooth.HasQuadraticVariation
public import WeakPathwiseIto.Smooth.DiscreteQuadraticVariation
public import WeakPathwiseIto.Bessel.WienerLawExists
public import WeakPathwiseIto.Stochastic.BrownianIncrements

/-!
# Brownian quadratic variation under summable mesh (Section 5.2, Appendix B)

v3, Section 5.2: if `∑_n |π_n| < ∞`, then for every starting point the Brownian path lies in
`Q^π([0,T]; ℝ^d)` and has quadratic variation `[B]_π(t) = t I_d`, almost surely.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal RealInnerProductSpace

namespace WeakPathwiseIto

namespace appendix_B

variable {T : ℝ} {d : ℕ}

/-- **Subgoal** (Appendix B, Borel-Cantelli / Tonelli step): if `∑_n E X_n < ∞` for nonnegative `X_n`, then
`∑_n X_n < ∞` almost surely, hence `X_n → 0` almost surely. -/
theorem ae_tendsto_zero_of_tsum_lintegral_lt_top {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : ℕ → Ω → ℝ≥0∞} (hX : ∀ n, AEMeasurable (X n) μ) (h : ∑' n, ∫⁻ ω, X n ω ∂μ < ∞) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => X n ω) atTop (𝓝 0) := by
  have hsum : ∫⁻ ω, ∑' n, X n ω ∂μ < ∞ := by rwa [lintegral_tsum hX]
  filter_upwards [ae_lt_top' (AEMeasurable.tsum hX) hsum.ne] with ω hω
  exact ENNReal.tendsto_atTop_zero_of_tsum_ne_top hω.ne

open ProbabilityTheory in
/-- **Subgoal** (Appendix B, Brownian QV.1, fourth Gaussian moment): `∫ x⁴ dN(0, v) = 3 v²` (the fourth
derivative at `0` of the moment generating function `exp(v t² / 2)`). -/
theorem integral_pow_four_gaussianReal (v : ℝ≥0) :
    ∫ x, x ^ 4 ∂ProbabilityTheory.gaussianReal 0 v = 3 * (v : ℝ) ^ 2 := by
  set w : ℝ := (v : ℝ) with hw
  set f : ℝ → ℝ := fun t => Real.exp (w * t ^ 2 / 2) with hf
  have hmgf : mgf id (gaussianReal 0 v) = f := by
    rw [mgf_id_gaussianReal]; funext t; simp [hf, w]
  have hd : ∀ (p : ℝ → ℝ) (p' : ℝ → ℝ), (∀ t, HasDerivAt p (p' t) t) →
      deriv (fun t => p t * f t) = fun t => (p' t + p t * (w * t)) * f t := by
    intro p p' hp
    funext t
    have hft : HasDerivAt f (f t * (w * t)) t := by
      have h1 : HasDerivAt (fun t : ℝ => w * t ^ 2 / 2) (w * t) t := by
        have := ((hasDerivAt_pow 2 t).const_mul w).div_const 2
        convert this using 1; push_cast; ring
      exact h1.exp
    rw [((hp t).fun_mul hft).deriv]; ring
  have h0 : deriv f = fun t => (w * t) * f t := by
    have := hd (fun _ => 1) (fun _ => 0) (fun t => hasDerivAt_const t 1)
    simp only [one_mul] at this
    rw [show f = fun t => f t from rfl, this]; funext t; ring
  have h1 : deriv (fun t => (w * t) * f t) = fun t => (w + w ^ 2 * t ^ 2) * f t := by
    rw [hd (fun t => w * t) (fun _ => w) (fun t => by simpa using (hasDerivAt_id t).const_mul w)]
    funext t; ring
  have h2 : deriv (fun t => (w + w ^ 2 * t ^ 2) * f t) =
      fun t => (3 * w ^ 2 * t + w ^ 3 * t ^ 3) * f t := by
    rw [hd (fun t => w + w ^ 2 * t ^ 2) (fun t => w ^ 2 * (2 * t)) (fun t => by
      simpa using ((hasDerivAt_pow 2 t).const_mul (w ^ 2)).const_add w)]
    funext t; ring
  have h3 : deriv (fun t => (3 * w ^ 2 * t + w ^ 3 * t ^ 3) * f t) =
      fun t => (3 * w ^ 2 + 3 * w ^ 3 * t ^ 2 + (3 * w ^ 2 * t + w ^ 3 * t ^ 3) * (w * t)) *
        f t := by
    rw [hd (fun t => 3 * w ^ 2 * t + w ^ 3 * t ^ 3) (fun t => 3 * w ^ 2 + w ^ 3 * (3 * t ^ 2))
      (fun t => by
        have := ((hasDerivAt_id t).const_mul (3 * w ^ 2)).fun_add
          ((hasDerivAt_pow 3 t).const_mul (w ^ 3))
        simp only [id] at this
        exact this.congr_deriv (by push_cast; ring))]
    funext t; ring
  have hit : iteratedDeriv 4 f 0 = 3 * w ^ 2 := by
    rw [iteratedDeriv_eq_iterate]
    simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id]
    rw [h0, h1, h2, h3]; simp [hf]
  have := iteratedDeriv_mgf_zero (X := id) (μ := gaussianReal 0 v)
    (by simp [integrableExpSet_id_gaussianReal]) 4
  rw [hmgf, hit] at this
  rw [← this.symm.trans rfl]
  simp [Pi.pow_apply]


open ProbabilityTheory in
/-- **Subgoal** (Appendix B, Brownian QV.2, variance of a squared centred Gaussian):
`∫ (x² - v)² dN(0, v) = 2 v²` (from `E x² = v`, `E x⁴ = 3 v²`). -/
theorem integral_sq_sub_sq_gaussianReal (v : ℝ≥0) :
    ∫ x, (x ^ 2 - v) ^ 2 ∂ProbabilityTheory.gaussianReal 0 v = 2 * (v : ℝ) ^ 2 := by
  have h4 := integral_pow_four_gaussianReal v
  have hm : ∀ n : ℕ, Integrable (fun x : ℝ => x ^ n) (gaussianReal 0 v) := fun n =>
    (memLp_id_gaussianReal (μ := 0) (v := v) n).integrable_norm_pow' |>.mono'
      (by fun_prop) (Eventually.of_forall fun x => by simp [norm_pow])
  have h2 : ∫ x, x ^ 2 ∂gaussianReal 0 v = v := by
    have := variance_fun_id_gaussianReal (μ := 0) (v := v)
    rw [variance_eq_integral (by fun_prop)] at this
    simpa [integral_id_gaussianReal] using this
  have hexp : (fun x : ℝ => (x ^ 2 - v) ^ 2) =
      fun x => x ^ 4 - 2 * (v : ℝ) * x ^ 2 + (v : ℝ) ^ 2 := by funext x; ring
  rw [hexp, integral_add (f := fun x : ℝ => x ^ 4 - 2 * (v : ℝ) * x ^ 2)
      ((hm 4).sub ((hm 2).const_mul _)) (integrable_const _),
    integral_sub (hm 4) ((hm 2).const_mul _), integral_const_mul, h4, h2]
  simp; ring


open ProbabilityTheory in
/-- **Subgoal** (Appendix B, Brownian QV.3, law of `⟨B(t) - B(s), a⟩`): under `ℙ_x`, for `0 ≤ s < t ≤ T`,
`⟨B(t) - B(s), a⟩ ∼ N(0, |a|² (t - s))` (Lemma A.1's `(t - s)^{-1/2}(B(t) - B(s)) ∼ N(0, I_d)` and
the image of the standard Gaussian under `⟨·, a⟩`). -/
theorem hasLaw_inner_increment (x a : Rd d) {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) (ht : t ≤ T) :
    ProbabilityTheory.HasLaw (fun ω : CanonicalWienerSpace d T =>
        ⟪CanonicalWienerSpace.path ω t - CanonicalWienerSpace.path ω s, a⟫)
      (ProbabilityTheory.gaussianReal 0 (‖a‖ ^ 2 * (t - s)).toNNReal)
      (CanonicalWienerSpace.P (T := T) x) := by
  have hZ := brownianIto.hasLaw_increment (T := T) x hs hst ht
  set c : ℝ := (t - s) ^ (1 / 2 : ℝ) with hc
  have hc0 : 0 < c := Real.rpow_pos_of_pos (sub_pos.2 hst) _
  set L : StrongDual ℝ (Rd d) := innerSL ℝ a
  have hY : HasLaw (fun z : Rd d => c * L z)
      (gaussianReal 0 (‖a‖ ^ 2 * (t - s)).toNNReal) (stdGaussian (Rd d)) := by
    refine ⟨by fun_prop, ?_⟩
    have hmap : (stdGaussian (Rd d)).map (fun z => c * L z) =
        ((stdGaussian (Rd d)).map L).map (c * ·) := by
      rw [Measure.map_map (by fun_prop) (by fun_prop)]; rfl
    rw [hmap, IsGaussian.map_eq_gaussianReal, integral_strongDual_stdGaussian,
      variance_dual_stdGaussian, gaussianReal_map_const_mul, mul_zero]
    congr 1
    ext
    simp only [NNReal.coe_mul, NNReal.coe_mk, Real.coe_toNNReal', L, innerSL_apply_norm]
    rw [max_eq_left (by positivity), max_eq_left (by have := sub_pos.2 hst; positivity), hc,
      ← Real.rpow_natCast, ← Real.rpow_mul (sub_pos.2 hst).le]
    norm_num; ring
  have := hY.comp hZ
  convert this using 1
  funext ω
  simp only [Function.comp_apply, L, innerSL_apply_apply, inner_smul_right]
  rw [real_inner_comm, ← mul_assoc, hc, ← Real.rpow_add (sub_pos.2 hst)]
  norm_num
  rfl


/-- **Subgoal** (Appendix B, Brownian QV.4): `∑_{t_{i+1} ≤ t} Δt_i² ≤ |π| T`. -/
theorem sum_sq_gap_le (π : Partition T) (t : ℝ) :
    ∑ i ∈ Finset.univ.filter (fun i => π.right i ≤ t), (π.right i - π.left i) ^ 2 ≤
      π.mesh * T := by
  calc ∑ i ∈ Finset.univ.filter (fun i => π.right i ≤ t), (π.right i - π.left i) ^ 2
      ≤ ∑ i ∈ Finset.univ.filter (fun i => π.right i ≤ t), π.mesh * (π.right i - π.left i) :=
        Finset.sum_le_sum fun i _ => by
          rw [sq]; exact mul_le_mul_of_nonneg_right (π.gap_le_mesh i)
            (sub_pos.2 (π.left_lt_right i)).le
    _ ≤ ∑ i, π.mesh * (π.right i - π.left i) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun i _ _ =>
          mul_nonneg π.mesh_nonneg (sub_pos.2 (π.left_lt_right i)).le
    _ = π.mesh * T := by rw [← Finset.mul_sum, π.sum_gap]


open ProbabilityTheory in
/-- **Subgoal** (Appendix B, quadratic variation of Brownian paths, variance step): for a fixed
direction `a` and `t ∈ [0, T]`,
`E |∑_{t_{i+1} ≤ t} ⟨ΔB, a⟩² - |a|² ∑_{t_{i+1} ≤ t} Δt|² = 2|a|⁴ ∑ Δt² ≤ 2|a|⁴ T |π|`. -/
theorem lintegral_discreteQV_sub_sq_le (x a : Rd d) (π : Partition T) {t : ℝ}
    (_ht : t ∈ Icc 0 T) :
    ∫⁻ ω, ‖discreteQuadraticVariation π (fun s => ⟪CanonicalWienerSpace.path ω s, a⟫) t -
        ‖a‖ ^ 2 * ∑ i ∈ Finset.univ.filter (fun i => π.right i ≤ t), (π.right i - π.left i)‖ₑ ^ 2
      ∂CanonicalWienerSpace.P (T := T) x ≤ ENNReal.ofReal (2 * ‖a‖ ^ 4 * T * π.mesh) := by
  set P := CanonicalWienerSpace.P (T := T) x
  have hPprob := CanonicalWienerSpace.isProbabilityMeasure_P (T := T) x
  set S := Finset.univ.filter (fun i : Fin π.m => π.right i ≤ t)
  set D : Fin π.m → CanonicalWienerSpace d T → Rd d := fun i ω =>
    CanonicalWienerSpace.path ω (π.right i) - CanonicalWienerSpace.path ω (π.left i) with hD
  set σ : Fin π.m → ℝ≥0 := fun i => (‖a‖ ^ 2 * (π.right i - π.left i)).toNNReal with hσ
  have hσv : ∀ i, (σ i : ℝ) = ‖a‖ ^ 2 * (π.right i - π.left i) := fun i =>
    Real.coe_toNNReal _ (mul_nonneg (sq_nonneg _) (sub_pos.2 (π.left_lt_right i)).le)
  set g : Fin π.m → Rd d → ℝ := fun i z => ⟪z, a⟫ ^ 2 - σ i with hg
  set Y : Fin π.m → CanonicalWienerSpace d T → ℝ := fun i => g i ∘ D i with hY
  have hX : ∀ i, HasLaw (fun ω => ⟪D i ω, a⟫) (gaussianReal 0 (σ i)) P := fun i =>
    hasLaw_inner_increment x a (π.t_mem _).1 (π.left_lt_right i) (π.t_mem _).2
  have hm : ∀ (v : ℝ≥0) (n : ℕ), Integrable (fun y : ℝ => y ^ n) (gaussianReal 0 v) :=
    fun v n => (memLp_id_gaussianReal (μ := 0) (v := v) n).integrable_norm_pow' |>.mono'
      (by fun_prop) (Eventually.of_forall fun y => by simp [norm_pow])
  have hsec : ∀ v : ℝ≥0, ∫ y, y ^ 2 ∂gaussianReal 0 v = v := fun v => by
    have := variance_fun_id_gaussianReal (μ := 0) (v := v)
    rw [variance_eq_integral (by fun_prop)] at this
    simpa [integral_id_gaussianReal] using this
  set q : Fin π.m → ℝ → ℝ := fun i y => y ^ 2 - σ i with hqdef
  have hYq : ∀ i, Y i = q i ∘ (fun ω => ⟪D i ω, a⟫) := fun i => rfl
  have hq2 : ∀ i, MemLp (q i) 2 (gaussianReal 0 (σ i)) := fun i => by
    refine (memLp_two_iff_integrable_sq (by fun_prop)).2 ?_
    have : (fun y : ℝ => q i y ^ 2) =
        fun y => y ^ 4 - 2 * (σ i : ℝ) * y ^ 2 + (σ i : ℝ) ^ 2 := by
      funext y; simp only [hqdef]; ring
    rw [this]
    exact ((hm _ 4).sub ((hm _ 2).const_mul _)).add (integrable_const _)
  have hYm : ∀ i, MemLp (Y i) 2 P := fun i => by rw [hYq]; exact (hX i).memLp_comp (hq2 i)
  have hY0 : ∀ i, ∫ ω, Y i ω ∂P = 0 := fun i => by
    rw [hYq, (hX i).integral_comp (by fun_prop)]
    simp only [hqdef]
    rw [integral_sub (hm _ 2) (integrable_const _), hsec]
    simp
  have hYsq : ∀ i, ∫ ω, Y i ω ^ 2 ∂P = 2 * (σ i : ℝ) ^ 2 := fun i => by
    have := (hX i).integral_comp (f := fun y => q i y ^ 2) (by fun_prop)
    rw [← integral_sq_sub_sq_gaussianReal]
    exact this
  have hind : iIndepFun Y P := by
    have := (brownianIto.iIndepFun_increments (T := T) x π).comp g fun i => by
      simp only [hg]; fun_prop
    exact this
  have hvar : variance (∑ i ∈ S, Y i) P = ∑ i ∈ S, 2 * (σ i : ℝ) ^ 2 := by
    rw [IndepFun.variance_sum (fun i _ => hYm i) fun i _ j _ hij => hind.indepFun hij]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [variance_eq_integral (hYm i).aestronglyMeasurable.aemeasurable, hY0 i]
    simpa using hYsq i
  have hsumm : MemLp (∑ i ∈ S, Y i) 2 P := memLp_finsetSum' S fun i _ => hYm i
  have hmean : ∫ ω, (∑ i ∈ S, Y i) ω ∂P = 0 := by
    rw [Finset.sum_fn, integral_finsetSum _ fun i _ => (hYm i).integrable one_le_two]
    simp [hY0]
  have hint2 : ∫ ω, ((∑ i ∈ S, Y i) ω) ^ 2 ∂P = ∑ i ∈ S, 2 * (σ i : ℝ) ^ 2 := by
    rw [← hvar, variance_eq_integral hsumm.aestronglyMeasurable.aemeasurable, hmean]
    simp
  have hpt : ∀ ω, discreteQuadraticVariation π (fun s => ⟪CanonicalWienerSpace.path ω s, a⟫) t -
      ‖a‖ ^ 2 * ∑ i ∈ S, (π.right i - π.left i) = (∑ i ∈ S, Y i) ω := fun ω => by
    simp only [discreteQuadraticVariation, Finset.sum_apply, hY, hg, hD, Function.comp_apply,
      Finset.mul_sum, hσv, inner_sub_left]
    rw [← Finset.sum_sub_distrib]
  simp_rw [hpt]
  have hsq : ∀ ω, ‖(∑ i ∈ S, Y i) ω‖ₑ ^ 2 = ENNReal.ofReal (((∑ i ∈ S, Y i) ω) ^ 2) :=
    fun ω => by
      rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
  simp_rw [hsq]
  rw [← ofReal_integral_eq_lintegral_ofReal
    ((memLp_two_iff_integrable_sq hsumm.aestronglyMeasurable).1 hsumm)
    (Eventually.of_forall fun ω => sq_nonneg _), hint2]
  refine ENNReal.ofReal_le_ofReal ?_
  have hS := sum_sq_gap_le π t
  calc ∑ i ∈ S, 2 * (σ i : ℝ) ^ 2 = 2 * ‖a‖ ^ 4 * ∑ i ∈ S, (π.right i - π.left i) ^ 2 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_; rw [hσv]; ring
    _ ≤ 2 * ‖a‖ ^ 4 * (π.mesh * T) := by gcongr
    _ = 2 * ‖a‖ ^ 4 * T * π.mesh := by ring


/-- **Subgoal** (Appendix B, Brownian QV.5, telescoping over a partition):
`∑_i (φ(t_{i+1}) - φ(t_i)) = φ(T) - φ(0)`. -/
theorem sum_telescope (π : Partition T) (φ : ℝ → ℝ) :
    ∑ i : Fin π.m, (φ (π.right i) - φ (π.left i)) = φ T - φ 0 := by
  set g : ℕ → ℝ := fun k => if h : k ≤ π.m then φ (π.t ⟨k, by omega⟩) else φ T with hg
  have h1 : ∑ i : Fin π.m, (φ (π.right i) - φ (π.left i)) = ∑ i : Fin π.m, (g (i + 1) - g i) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    have h1 : (i : ℕ) + 1 ≤ π.m := i.isLt
    have h2 : (i : ℕ) ≤ π.m := i.isLt.le
    simp only [hg, dite_eq_left h1, dite_eq_left h2, Partition.right, Partition.left]
    rfl
  rw [h1, Fin.sum_univ_eq_sum_range (fun k => g (k + 1) - g k), Finset.sum_range_sub]
  simp only [hg, dite_eq_left le_rfl, dite_eq_left (Nat.zero_le _)]
  rw [show (⟨π.m, by omega⟩ : Fin (π.m + 1)) = Fin.last π.m from rfl, π.t_last,
    show (⟨0, by omega⟩ : Fin (π.m + 1)) = 0 from rfl, π.t_zero]


/-- **Subgoal** (Appendix B, Brownian QV, quadratic variation, deterministic step): the cells of `π` ending by `t`
cover `[0, t]` up to one cell, `|∑_{t_{i+1} ≤ t} Δt - t| ≤ |π|`. -/
theorem abs_sum_cells_sub_le (π : Partition T) {t : ℝ} (ht : t ∈ Icc 0 T) :
    |∑ i ∈ Finset.univ.filter (fun i => π.right i ≤ t), (π.right i - π.left i) - t| ≤ π.mesh := by
  have htel := sum_telescope π (fun s => min s t)
  simp only [min_eq_right ht.2, min_eq_left ht.1] at htel
  rw [sub_zero, ← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun i => π.right i ≤ t)] at htel
  have hin : ∀ i ∈ Finset.univ.filter (fun i => π.right i ≤ t),
      min (π.right i) t - min (π.left i) t = π.right i - π.left i := fun i hi => by
    have hr := (Finset.mem_filter.1 hi).2
    rw [min_eq_left hr, min_eq_left ((π.left_lt_right i).le.trans hr)]
  rw [Finset.sum_congr rfl hin] at htel
  set S := ∑ i ∈ Finset.univ.filter (fun i => π.right i ≤ t), (π.right i - π.left i)
  set c : Fin π.m → ℝ := fun i => min (π.right i) t - min (π.left i) t with hc
  have hc0 : ∀ i, 0 ≤ c i := fun i => sub_nonneg.2 (min_le_min_right _ (π.left_lt_right i).le)
  have hcle : ∀ i, c i ≤ π.mesh := fun i => by
    refine le_trans ?_ (π.gap_le_mesh i)
    simp only [hc]
    rcases le_total (π.right i) t with h | h
    · rw [min_eq_left h, min_eq_left ((π.left_lt_right i).le.trans h)]
    · rw [min_eq_right h]
      rcases le_total (π.left i) t with h' | h'
      · rw [min_eq_left h']; linarith
      · rw [min_eq_right h']; linarith [π.left_lt_right i]
  -- at most one cell with `right > t` has `c > 0`
  have huniq : ∀ i ∈ Finset.univ.filter (fun i => ¬ π.right i ≤ t),
      ∀ j ∈ Finset.univ.filter (fun i => ¬ π.right i ≤ t), 0 < c i → 0 < c j → i = j := by
    intro i hi j hj hci hcj
    have hri := not_le.1 (Finset.mem_filter.1 hi).2
    have hrj := not_le.1 (Finset.mem_filter.1 hj).2
    have hli : π.left i < t := by
      by_contra hh; rw [not_lt] at hh
      simp only [hc, min_eq_right hri.le, min_eq_right hh, sub_self] at hci; exact lt_irrefl _ hci
    have hlj : π.left j < t := by
      by_contra hh; rw [not_lt] at hh
      simp only [hc, min_eq_right hrj.le, min_eq_right hh, sub_self] at hcj; exact lt_irrefl _ hcj
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · have : π.right i ≤ π.left j := π.strictMono.monotone (by
        rw [Fin.le_def]; simp; omega)
      linarith
    · have : π.right j ≤ π.left i := π.strictMono.monotone (by
        rw [Fin.le_def]; simp; omega)
      linarith
  set R := ∑ i ∈ Finset.univ.filter (fun i => ¬ π.right i ≤ t), c i
  have hR0 : 0 ≤ R := Finset.sum_nonneg fun i _ => hc0 i
  have hRle : R ≤ π.mesh := by
    by_cases hex : ∃ i ∈ Finset.univ.filter (fun i => ¬ π.right i ≤ t), 0 < c i
    · obtain ⟨i, hi, hci⟩ := hex
      rw [show R = c i from Finset.sum_eq_single_of_mem i hi fun j hj hji => by
        by_contra hne
        exact hji (huniq j hj i hi (lt_of_le_of_ne (hc0 j) (Ne.symm hne)) hci)]
      exact hcle i
    · simp only [not_exists, not_and, not_lt] at hex
      rw [show R = 0 from Finset.sum_eq_zero fun i hi => le_antisymm (hex i hi) (hc0 i)]
      exact π.mesh_nonneg
  rw [abs_le]; constructor <;> linarith


/-- **Subgoal** (Appendix B, Brownian QV, quadratic variation, from rational times to all times): monotone
functions converging at the rationals of `[0, T]` and at `T` to a continuous limit converge at every
`t ∈ [0, T]`. -/
theorem tendsto_forall_of_rat {f : ℕ → ℝ → ℝ} {g : ℝ → ℝ} (hf : ∀ n, Monotone (f n))
    (hg : ContinuousOn g (Icc 0 T))
    (h : ∀ q : ℚ, (q : ℝ) ∈ Icc 0 T → Tendsto (fun n => f n q) atTop (𝓝 (g q)))
    (hT : Tendsto (fun n => f n T) atTop (𝓝 (g T))) :
    ∀ t ∈ Icc 0 T, Tendsto (fun n => f n t) atTop (𝓝 (g t)) := by
  intro t ht
  rcases eq_or_lt_of_le ht.2 with htT | htT
  · rw [htT]; exact hT
  have hgt := hg t ht
  rw [tendsto_order]
  constructor
  · intro b hb
    -- a rational `q ≤ t` in `[0, T]` with `b < g q`
    obtain ⟨q, hq0, hqt, hbq⟩ : ∃ q : ℚ, (0 : ℝ) ≤ q ∧ (q : ℝ) ≤ t ∧ b < g q := by
      rcases eq_or_lt_of_le ht.1 with h0 | h0
      · exact ⟨0, by simp, by simp [← h0], by simpa [← h0] using hb⟩
      have hev : ∀ᶠ y in 𝓝[Icc 0 T] t, b < g y := hgt (lt_mem_nhds hb)
      obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.1 hev
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (max_lt h0 (sub_lt_self t hε) :
        max 0 (t - ε) < t)
      refine ⟨q, (le_max_left _ _).trans hq1.le, hq2.le, hball ⟨?_, ?_, ?_⟩⟩
      · rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff]
        constructor <;> linarith [le_max_right 0 (t - ε)]
      · exact (le_max_left _ _).trans hq1.le
      · linarith
    filter_upwards [(h q ⟨hq0, hqt.trans ht.2⟩).eventually (lt_mem_nhds hbq)] with n hn
    exact hn.trans_le (hf n hqt)
  · intro b hb
    obtain ⟨q, hq0, hqt, hbq⟩ : ∃ q : ℚ, (q : ℝ) ≤ T ∧ t ≤ q ∧ g q < b := by
      have hev : ∀ᶠ y in 𝓝[Icc 0 T] t, g y < b := hgt (gt_mem_nhds hb)
      obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.1 hev
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (lt_min htT (lt_add_of_pos_right t hε) :
        t < min T (t + ε))
      refine ⟨q, hq2.le.trans (min_le_left _ _), hq1.le, hball ⟨?_, ?_, ?_⟩⟩
      · rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff]
        constructor <;> linarith [min_le_right T (t + ε)]
      · linarith [ht.1]
      · exact hq2.le.trans (min_le_left _ _)
    filter_upwards [(h q ⟨ht.1.trans hqt, hq0⟩).eventually (gt_mem_nhds hbq)] with n hn
    exact (hf n hqt).trans_lt hn


/-- **Subgoal** (Appendix B, Brownian QV.7): `t ↦ ∑_{t_{i+1} ≤ t} (Δx_i)²` is monotone. -/
theorem monotone_discreteQV (π : Partition T) (x : ℝ → ℝ) :
    Monotone (discreteQuadraticVariation π x) := by
  intro s t hst
  simp only [discreteQuadraticVariation]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun i hi => ?_) fun i _ _ => sq_nonneg _
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  exact hi.trans hst


/-- **Subgoal** (Appendix B, Brownian QV.6, fixed time): for `∑_n |π_n| < ∞` and `t ∈ [0, T]`, almost surely
`∑_{t_{i+1} ≤ t} ⟨ΔB, a⟩² → |a|² t` (Borel–Cantelli from the variance bound, and the cells ending
by `t` sum to `t` up to `|π_n|`). -/
theorem ae_tendsto_discreteQV_inner_at {π : ℕ → Partition T}
    (hπ : Summable fun n => (π n).mesh) (x a : Rd d) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ∀ᵐ ω ∂CanonicalWienerSpace.P (T := T) x,
      Tendsto (fun n => discreteQuadraticVariation (π n)
        (fun s => ⟪CanonicalWienerSpace.path ω s, a⟫) t) atTop (𝓝 (‖a‖ ^ 2 * t)) := by
  set C : ℕ → ℝ := fun n =>
    ∑ i ∈ Finset.univ.filter (fun i => (π n).right i ≤ t), ((π n).right i - (π n).left i)
  have hC : Tendsto C atTop (𝓝 t) := by
    have hm := hπ.tendsto_atTop_zero
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun n => norm_nonneg _)
      (fun n => ?_) hm)
    rw [Real.norm_eq_abs]; exact abs_sum_cells_sub_le (π n) ht
  set X : ℕ → CanonicalWienerSpace d T → ℝ := fun n ω =>
    discreteQuadraticVariation (π n) (fun s => ⟪CanonicalWienerSpace.path ω s, a⟫) t -
      ‖a‖ ^ 2 * C n
  have hXm : ∀ n, Measurable (X n) := fun n => by
    simp only [X, discreteQuadraticVariation]
    refine Measurable.sub (Finset.measurable_sum _ fun i _ => ?_) measurable_const
    exact (((brownianIto.measurable_B _).inner measurable_const).sub
      ((brownianIto.measurable_B _).inner measurable_const)).pow_const 2
  have hsum : ∑' n, ∫⁻ ω, ‖X n ω‖ₑ ^ 2 ∂CanonicalWienerSpace.P (T := T) x < ∞ := by
    calc ∑' n, ∫⁻ ω, ‖X n ω‖ₑ ^ 2 ∂CanonicalWienerSpace.P (T := T) x
        ≤ ∑' n, ENNReal.ofReal (2 * ‖a‖ ^ 4 * T * (π n).mesh) :=
          ENNReal.tsum_le_tsum fun n => lintegral_discreteQV_sub_sq_le x a (π n) ht
      _ = ENNReal.ofReal (∑' n, 2 * ‖a‖ ^ 4 * T * (π n).mesh) :=
          (ENNReal.ofReal_tsum_of_nonneg (fun n => mul_nonneg (by
            have := ht.1.trans ht.2; positivity) (π n).mesh_nonneg) (hπ.mul_left _)).symm
      _ < ∞ := ENNReal.ofReal_lt_top
  filter_upwards [ae_tendsto_zero_of_tsum_lintegral_lt_top
    (fun n => ((hXm n).enorm.pow_const 2).aemeasurable) hsum] with ω hω
  have h0 : Tendsto (fun n => X n ω) atTop (𝓝 0) := by
    have : Tendsto (fun n => ‖X n ω‖ₑ) atTop (𝓝 0) := by
      have h2 := ((ENNReal.continuous_rpow_const (y := (1 / 2 : ℝ))).tendsto 0).comp hω
      simp only [ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at h2
      refine h2.congr fun n => ?_
      simp only [Function.comp_apply]
      rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
    exact tendsto_zero_iff_enorm_tendsto_zero.2 this
  have := h0.add (hC.const_mul (‖a‖ ^ 2))
  simp only [zero_add] at this
  refine this.congr fun n => ?_
  simp only [X]; ring


/-- **Subgoal** (Appendix B, Brownian QV, quadratic variation in a fixed direction): with `∑_n |π_n| < ∞`, almost
surely `∑_{t_{i+1} ≤ t} ⟨ΔB, a⟩² → |a|² t` for every `t ∈ [0, T]` (Borel–Cantelli via the
variance bound, then all `t` by monotonicity). -/
theorem ae_tendsto_discreteQV_inner (hT : 0 < T) {π : ℕ → Partition T}
    (hπ : Summable fun n => (π (n + 1)).mesh) (x a : Rd d) :
    ∀ᵐ ω ∂CanonicalWienerSpace.P (T := T) x, ∀ t ∈ Icc 0 T,
      Tendsto (fun n => discreteQuadraticVariation (π n)
        (fun s => ⟪CanonicalWienerSpace.path ω s, a⟫) t) atTop (𝓝 (‖a‖ ^ 2 * t)) := by
  have hπ' : Summable fun n => (π n).mesh := (summable_nat_add_iff 1).1 hπ
  have hq : ∀ q : ℚ, ∀ᵐ ω ∂CanonicalWienerSpace.P (T := T) x, (q : ℝ) ∈ Icc 0 T →
      Tendsto (fun n => discreteQuadraticVariation (π n)
        (fun s => ⟪CanonicalWienerSpace.path ω s, a⟫) q) atTop (𝓝 (‖a‖ ^ 2 * q)) := by
    intro q
    by_cases hqT : (q : ℝ) ∈ Icc 0 T
    · filter_upwards [ae_tendsto_discreteQV_inner_at hπ' x a hqT] with ω hω _ using hω
    · exact Eventually.of_forall fun ω h => absurd h hqT
  filter_upwards [ae_all_iff.2 hq,
    ae_tendsto_discreteQV_inner_at hπ' x a (right_mem_Icc.2 hT.le)] with ω hω hωT
  exact tendsto_forall_of_rat (fun n => monotone_discreteQV (π n) _)
    (continuous_const.mul continuous_id).continuousOn hω hωT



/-- **Subgoal** (Appendix B): `|e_i + e_j|^2 = |e_i|^2 + |e_j|^2 + 2 δ_{ij}` with `|e_i| = 1`. -/
theorem norm_basisVec_add_sq (i j : Fin d) :
    ‖Rd.basisVec i + Rd.basisVec j‖ ^ 2 = 2 + 2 * (if i = j then 1 else 0) := by
  have hn : ∀ k : Fin d, ‖Rd.basisVec k‖ = 1 := fun k => by simp [Rd.basisVec]
  have hi : ⟪Rd.basisVec i, Rd.basisVec j⟫ = if i = j then 1 else 0 := by
    simp [Rd.basisVec, EuclideanSpace.inner_single_left]
  rw [norm_add_sq_real, hn, hn, hi]
  ring

/-- **Subgoal** (Section 5.2, Appendix B: Brownian quadratic variation): if `∑_n |π_n| < ∞`, then
for every starting point `x`, almost surely `B ∈ Q^π([0,T]; ℝ^d)` with `[B]_π(t) = t I_d`. -/
theorem ae_hasQuadraticVariation (hT : 0 < T) {π : ℕ → Partition T}
    (hπ : Summable fun n => (π (n + 1)).mesh) (x : Rd d) :
    ∀ᵐ ω ∂CanonicalWienerSpace.P (T := T) x,
      ∃ h : HasQuadraticVariation π (CanonicalWienerSpace.path ω),
        ∀ i j : Fin d, ∀ t, h.covariation i j t = if i = j then t else 0 := by
  have hc := ae_all_iff.2 fun i : Fin d =>
    ae_tendsto_discreteQV_inner hT hπ x (Rd.basisVec i)
  have hp := ae_all_iff.2 fun i : Fin d => ae_all_iff.2 fun j : Fin d =>
    ae_tendsto_discreteQV_inner hT hπ x (Rd.basisVec i + Rd.basisVec j)
  filter_upwards [hc, hp] with ω hωc hωp
  let hmk : ∀ (c : ℝ), 0 ≤ c → ∀ (y : ℝ → ℝ),
      (∀ t ∈ Icc 0 T, Tendsto (fun n => discreteQuadraticVariation (π n) y t) atTop
        (𝓝 (c * t))) → HasScalarQuadraticVariation π y := fun c hc y hy =>
    { qv := fun t => c * t
      tendsto := hy
      continuousOn := (continuous_const.mul continuous_id).continuousOn
      monotoneOn := fun a _ b _ hab => mul_le_mul_of_nonneg_left hab hc }
  refine ⟨{ coord := fun i => hmk _ (sq_nonneg _) _ (hωc i)
            pair := fun i j => hmk (‖Rd.basisVec i + Rd.basisVec j‖ ^ 2) (sq_nonneg _) _
              fun t ht => by simpa only [Rd.coord, inner_add_right] using hωp i j t ht },
    fun i j t => ?_⟩
  show ((‖Rd.basisVec i + Rd.basisVec j‖ ^ 2 * t) - ‖Rd.basisVec i‖ ^ 2 * t -
    ‖Rd.basisVec j‖ ^ 2 * t) / 2 = _
  have h1 : ∀ k : Fin d, ‖Rd.basisVec k‖ = 1 := fun k => by
    simp [Rd.basisVec]
  rw [norm_basisVec_add_sq, h1, h1]
  split_ifs <;> ring

end appendix_B

end WeakPathwiseIto
