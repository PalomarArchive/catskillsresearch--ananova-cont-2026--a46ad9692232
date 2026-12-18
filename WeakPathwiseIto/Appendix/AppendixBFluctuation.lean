/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache-2.0 license as described in file LICENSE.
-/
module

public import Mathlib
public import WeakPathwiseIto.Appendix.AppendixBSums
public import WeakPathwiseIto.Appendix.BrownianQuadraticVariation

/-!
# Theorem 5.2 (v3), Appendix B: the fluctuation step (alternative proof)

**Alternative proof** step of Theorem 5.2 replacing eqs. (39)-(40): instead of the discrete martingale
moment inequality of the paper, the interval rewards `Y_i` are truncated at level `1`. The truncated
rewards minus their means given `𝓕_{t_i}` (computed explicitly against the Gaussian increment law)
are orthogonal in `L²`, with second moments bounded by `E Y_i^r` (`1 ≤ r ≤ 2`), and the part of
`Y_i` above the truncation level has expectation bounded by `E Y_i^r` as well. Summability of
`∑_n ∑_i E Y_i^r` (eq. (38) + eq. (16)) and Borel–Cantelli (Tonelli) then give the almost sure
vanishing of the fluctuations, for any selection of intervals (e.g. `t_{i+1} ≤ t`).
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Set ProbabilityTheory
open scoped ENNReal NNReal

namespace WeakPathwiseIto

namespace appendix_B

variable {d : ℕ} {T : ℝ}

/-- The law `p_τ(u) du = N(0, τ I_d)` of a Brownian increment over a time step `τ`. -/
abbrev incLaw (d : ℕ) (τ : ℝ) : Measure (Rd d) :=
  volume.withDensity fun u : Rd d => ENNReal.ofReal (heatKernel d τ u)

/-- **Subgoal** (Theorem 5.2, Appendix B): `p_τ(u) du` is a probability measure for `τ > 0`. -/
theorem isProbabilityMeasure_incLaw {τ : ℝ} (hτ : 0 < τ) : IsProbabilityMeasure (incLaw d τ) := by
  constructor
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (brownianHitting.integrable_heatKernel hτ)
      (Eventually.of_forall fun u => heatKernel_nonneg hτ.le u),
    brownianHitting.integral_heatKernel hτ, ENNReal.ofReal_one]

/-- **Subgoal** (Theorem 5.2, Appendix B: independence of the past, Bochner form): under `ℙ_x`,
for `0 ≤ s < t ≤ T`, an `𝓕_s`-measurable `Z` and a bounded measurable real `g`,
`E_x g(Z, B(t) - B(s)) = E_x ∫ g(Z, u) p_{t-s}(u) du`. -/
theorem integral_past_increment (x : Rd d) {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) (ht : t ≤ T)
    {α : Type*} [MeasurableSpace α] {Z : CanonicalWienerSpace d T → α}
    (hZ : Measurable[IsItoIntegral.naturalSigma d T s] Z) {g : α × Rd d → ℝ}
    (hg : Measurable g) {C : ℝ} (hC : ∀ q, |g q| ≤ C) :
    ∫ ω, g (Z ω, CanonicalWienerSpace.B t ω - CanonicalWienerSpace.B s ω)
        ∂CanonicalWienerSpace.P (T := T) x =
      ∫ ω, (∫ u, g (Z ω, u) ∂incLaw d (t - s)) ∂CanonicalWienerSpace.P (T := T) x := by
  have hP := CanonicalWienerSpace.isProbabilityMeasure_P (T := T) x
  have := isProbabilityMeasure_incLaw (d := d) (sub_pos.2 hst)
  set P := CanonicalWienerSpace.P (T := T) x
  set D : CanonicalWienerSpace d T → Rd d := fun ω =>
    CanonicalWienerSpace.B t ω - CanonicalWienerSpace.B s ω with hD
  have hDm : Measurable D :=
    (brownianIto.measurable_B t).sub (brownianIto.measurable_B s)
  have hZm : Measurable Z := hZ.mono (itoL2.naturalSigma_le s) le_rfl
  have hind : IndepFun Z D P := by
    rw [IndepFun_iff_Indep]
    exact indep_of_indep_of_le_left
      (brownianIto.indep_naturalSigma_increment x hs hst.le ht) hZ.comap_le
  have hlaw := hasLaw_increment_heatKernel x hs hst ht
  have hmap : P.map (fun ω => (Z ω, D ω)) = (P.map Z).prod (P.map D) :=
    (indepFun_iff_map_prod_eq_prod_map_map hZm.aemeasurable hDm.aemeasurable).1 hind
  have : IsProbabilityMeasure (P.map Z) :=
    ⟨by rw [Measure.map_apply hZm MeasurableSet.univ, preimage_univ, measure_univ]⟩
  have hint : Integrable g ((P.map Z).prod (incLaw d (t - s))) :=
    Integrable.of_bound hg.aestronglyMeasurable C
      (Eventually.of_forall fun q => by simpa [Real.norm_eq_abs] using hC q)
  have hin : StronglyMeasurable fun a => ∫ u, g (a, u) ∂incLaw d (t - s) :=
    hg.stronglyMeasurable.integral_prod_right'
  calc ∫ ω, g (Z ω, D ω) ∂P = ∫ q, g q ∂(P.map fun ω => (Z ω, D ω)) :=
        (integral_map (hZm.prodMk hDm).aemeasurable hg.aestronglyMeasurable).symm
    _ = ∫ a, ∫ u, g (a, u) ∂(incLaw d (t - s)) ∂(P.map Z) := by
        rw [hmap, hlaw.map_eq]
        exact integral_prod _ hint
    _ = _ := integral_map hZm.aemeasurable hin.aestronglyMeasurable

/-- The reward truncated at level one, as a real number: `min(Φ_τ(y, u), 1)`. -/
def truncReward (Φ : ℝ → Rd d × Rd d → ℝ≥0∞) (τ : ℝ) (q : Rd d × Rd d) : ℝ :=
  (min (Φ τ q) 1).toReal

/-- The interval reward `Y_i = Φ_{Δt_i}(b_i, Δ_i B)`. -/
def reward (Φ : ℝ → Rd d × Rd d → ℝ≥0∞) (π : Partition T) (i : Fin π.m)
    (ω : CanonicalWienerSpace d T) : ℝ≥0∞ :=
  Φ (π.right i - π.left i) (CanonicalWienerSpace.B (π.left i) ω,
    CanonicalWienerSpace.B (π.right i) ω - CanonicalWienerSpace.B (π.left i) ω)

/-- The conditional mean of the truncated reward given `𝓕_{t_i}`, computed against the increment
law: `m_i = ∫ min(Φ_{Δt_i}(b_i, u), 1) p_{Δt_i}(u) du`. -/
def truncMean (Φ : ℝ → Rd d × Rd d → ℝ≥0∞) (π : Partition T) (i : Fin π.m)
    (ω : CanonicalWienerSpace d T) : ℝ :=
  ∫ u, truncReward Φ (π.right i - π.left i) (CanonicalWienerSpace.B (π.left i) ω, u)
    ∂incLaw d (π.right i - π.left i)

/-- The truncated fluctuation `D_i = min(Y_i, 1) - m_i`. -/
def fluct (Φ : ℝ → Rd d × Rd d → ℝ≥0∞) (π : Partition T) (i : Fin π.m)
    (ω : CanonicalWienerSpace d T) : ℝ :=
  truncReward Φ (π.right i - π.left i) (CanonicalWienerSpace.B (π.left i) ω,
      CanonicalWienerSpace.B (π.right i) ω - CanonicalWienerSpace.B (π.left i) ω) -
    truncMean Φ π i ω

section trunc

variable {Φ : ℝ → Rd d × Rd d → ℝ≥0∞}

/-- **Subgoal** (Theorem 5.2, alternative proof, truncation). -/
theorem truncReward_nonneg (τ : ℝ) (q : Rd d × Rd d) : 0 ≤ truncReward Φ τ q :=
  ENNReal.toReal_nonneg

/-- **Subgoal** (Theorem 5.2, alternative proof, truncation). -/
theorem truncReward_le_one (τ : ℝ) (q : Rd d × Rd d) : truncReward Φ τ q ≤ 1 := by
  unfold truncReward
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simp)

/-- **Subgoal** (Theorem 5.2, alternative proof, truncation). -/
theorem measurable_truncReward (hΦ : ∀ τ, Measurable (Φ τ)) (τ : ℝ) :
    Measurable (truncReward Φ τ) :=
  ((hΦ τ).min measurable_const).ennreal_toReal

/-- **Subgoal** (Theorem 5.2, alternative proof, truncation). -/
theorem truncMean_nonneg (π : Partition T) (i : Fin π.m) (ω : CanonicalWienerSpace d T) :
    0 ≤ truncMean Φ π i ω :=
  integral_nonneg fun _ => truncReward_nonneg _ _

/-- **Subgoal** (Theorem 5.2, alternative proof, truncation). -/
theorem truncMean_le_one (π : Partition T) (i : Fin π.m) (ω : CanonicalWienerSpace d T) :
    truncMean Φ π i ω ≤ 1 := by
  have := isProbabilityMeasure_incLaw (d := d) (sub_pos.2 (π.left_lt_right i))
  have h := norm_integral_le_of_norm_le_const (μ := incLaw d (π.right i - π.left i))
    (f := fun u => truncReward Φ (π.right i - π.left i) (CanonicalWienerSpace.B (π.left i) ω, u))
    (C := 1) (Eventually.of_forall fun u => by
      rw [Real.norm_eq_abs, abs_of_nonneg (truncReward_nonneg _ _)]
      exact truncReward_le_one _ _)
  simp only [probReal_univ, mul_one, Real.norm_eq_abs] at h
  exact (le_abs_self _).trans h

/-- **Subgoal** (Theorem 5.2, alternative proof, truncation). -/
theorem abs_fluct_le_one (π : Partition T) (i : Fin π.m) (ω : CanonicalWienerSpace d T) :
    |fluct Φ π i ω| ≤ 1 := by
  unfold fluct
  have h1 := truncReward_nonneg (Φ := Φ) (π.right i - π.left i)
    (CanonicalWienerSpace.B (π.left i) ω,
      CanonicalWienerSpace.B (π.right i) ω - CanonicalWienerSpace.B (π.left i) ω)
  have h2 := truncReward_le_one (Φ := Φ) (π.right i - π.left i)
    (CanonicalWienerSpace.B (π.left i) ω,
      CanonicalWienerSpace.B (π.right i) ω - CanonicalWienerSpace.B (π.left i) ω)
  have h3 := truncMean_nonneg (Φ := Φ) π i ω
  have h4 := truncMean_le_one (Φ := Φ) π i ω
  rw [abs_le]; constructor <;> linarith

/-- **Subgoal** (Theorem 5.2, alternative proof, truncation). -/
theorem measurable_truncMean_naturalSigma (hΦ : ∀ τ, Measurable (Φ τ)) (π : Partition T)
    (i : Fin π.m) {u : ℝ} (hu : π.left i ≤ u) :
    Measurable[IsItoIntegral.naturalSigma d T u] (truncMean Φ π i) := by
  have hin : StronglyMeasurable fun y => ∫ v, truncReward Φ (π.right i - π.left i) (y, v)
      ∂incLaw d (π.right i - π.left i) :=
    (measurable_truncReward hΦ _).stronglyMeasurable.integral_prod_right'
  exact hin.measurable.comp (itoL2.measurable_B_naturalSigma (π.t_mem _) hu)

/-- **Subgoal** (Theorem 5.2, alternative proof, truncation). -/
theorem measurable_fluct_naturalSigma (hΦ : ∀ τ, Measurable (Φ τ)) (π : Partition T)
    (i : Fin π.m) {u : ℝ} (hu : π.right i ≤ u) :
    Measurable[IsItoIntegral.naturalSigma d T u] (fluct Φ π i) := by
  have hl : π.left i ≤ u := (π.left_lt_right i).le.trans hu
  have hb := itoL2.measurable_B_naturalSigma (d := d) (T := T) (π.t_mem i.castSucc) hl
  have hr := itoL2.measurable_B_naturalSigma (d := d) (T := T) (π.t_mem i.succ) hu
  exact ((measurable_truncReward hΦ _).comp (hb.prodMk (hr.sub hb))).sub
    (measurable_truncMean_naturalSigma hΦ π i hl)

/-- **Subgoal** (Theorem 5.2, alternative proof, truncation). -/
theorem measurable_fluct (hΦ : ∀ τ, Measurable (Φ τ)) (π : Partition T) (i : Fin π.m) :
    Measurable (fluct Φ π i) :=
  (measurable_fluct_naturalSigma hΦ π i le_rfl).mono (itoL2.naturalSigma_le _) le_rfl

end trunc

section fluct

variable {Φ : ℝ → Rd d × Rd d → ℝ≥0∞}

/-- **Subgoal** (Theorem 5.2, alternative proof, truncation): the conditional mean of the truncated
reward lies in `[0, 1]`. -/
theorem integral_truncReward_mem {τ : ℝ} (hτ : 0 < τ) (y : Rd d) :
    0 ≤ ∫ u, truncReward Φ τ (y, u) ∂incLaw d τ ∧ ∫ u, truncReward Φ τ (y, u) ∂incLaw d τ ≤ 1 := by
  have := isProbabilityMeasure_incLaw (d := d) hτ
  refine ⟨integral_nonneg fun _ => truncReward_nonneg _ _, ?_⟩
  have h := norm_integral_le_of_norm_le_const (μ := incLaw d τ)
    (f := fun u => truncReward Φ τ (y, u)) (C := 1) (Eventually.of_forall fun u => by
      rw [Real.norm_eq_abs, abs_of_nonneg (truncReward_nonneg _ _)]
      exact truncReward_le_one _ _)
  simp only [probReal_univ, mul_one, Real.norm_eq_abs] at h
  exact (le_abs_self _).trans h

/-- **Subgoal** (Theorem 5.2, alternative proof, orthogonality): for `i < j` the truncated
fluctuations are orthogonal, `E_x[D_i D_j] = 0` (independence of `Δ_j B` from `𝓕_{t_j}`). -/
theorem integral_fluct_mul_fluct (hΦ : ∀ τ, Measurable (Φ τ)) (x : Rd d) (π : Partition T)
    {i j : Fin π.m} (hij : i < j) :
    ∫ ω, fluct Φ π i ω * fluct Φ π j ω ∂CanonicalWienerSpace.P (T := T) x = 0 := by
  have hle : π.right i ≤ π.left j := π.strictMono.monotone (Fin.succ_le_castSucc_iff.2 hij)
  set τ := π.right j - π.left j with hτdef
  have hτ : 0 < τ := sub_pos.2 (π.left_lt_right j)
  have := isProbabilityMeasure_incLaw (d := d) hτ
  set m : Rd d → ℝ := fun y => ∫ v, truncReward Φ τ (y, v) ∂incLaw d τ with hm
  have hmm : Measurable m :=
    ((measurable_truncReward hΦ τ).stronglyMeasurable.integral_prod_right').measurable
  set g : (ℝ × Rd d) × Rd d → ℝ := fun q =>
    max (-1) (min q.1.1 1) * (truncReward Φ τ (q.1.2, q.2) - m q.1.2) with hg
  have hZ : Measurable[IsItoIntegral.naturalSigma d T (π.left j)]
      (fun ω => (fluct Φ π i ω, CanonicalWienerSpace.B (π.left j) ω)) :=
    (measurable_fluct_naturalSigma hΦ π i hle).prodMk
      (itoL2.measurable_B_naturalSigma (π.t_mem _) le_rfl)
  have hgm : Measurable g :=
    (measurable_const.max ((measurable_fst.comp measurable_fst).min measurable_const)).mul
      (((measurable_truncReward hΦ τ).comp
        ((measurable_snd.comp measurable_fst).prodMk measurable_snd)).sub
        (hmm.comp (measurable_snd.comp measurable_fst)))
  have hgC : ∀ q, |g q| ≤ 1 := by
    intro q
    have h1 := truncReward_nonneg (Φ := Φ) τ (q.1.2, q.2)
    have h2 := truncReward_le_one (Φ := Φ) τ (q.1.2, q.2)
    obtain ⟨h3, h4⟩ := integral_truncReward_mem (Φ := Φ) hτ q.1.2
    have hc : |max (-1) (min q.1.1 1)| ≤ 1 := by
      rw [abs_le]; constructor
      · exact le_max_left _ _
      · exact max_le (by norm_num) (min_le_right _ _)
    have hd : |truncReward Φ τ (q.1.2, q.2) - m q.1.2| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith
    simp only [hg, abs_mul]
    nlinarith [abs_nonneg (max (-1) (min q.1.1 1)),
      abs_nonneg (truncReward Φ τ (q.1.2, q.2) - m q.1.2)]
  have key := integral_past_increment x (π.t_mem j.castSucc).1 (π.left_lt_right j)
    (π.t_mem j.succ).2 hZ hgm hgC
  have h1 : ∀ ω, g ((fluct Φ π i ω, CanonicalWienerSpace.B (π.left j) ω),
      CanonicalWienerSpace.B (π.right j) ω - CanonicalWienerSpace.B (π.left j) ω) =
        fluct Φ π i ω * fluct Φ π j ω := by
    intro ω
    have hf := abs_fluct_le_one (Φ := Φ) π i ω
    rw [abs_le] at hf
    simp only [hg]
    rw [min_eq_left hf.2, max_eq_right hf.1]
    rfl
  have h2 : ∀ ω, ∫ u, g ((fluct Φ π i ω, CanonicalWienerSpace.B (π.left j) ω), u)
      ∂incLaw d (π.right j - π.left j) = 0 := by
    intro ω
    simp only [hg, ← hτdef]
    rw [integral_const_mul, integral_sub _ (integrable_const _), integral_const, probReal_univ,
      one_smul, sub_self, mul_zero]
    exact Integrable.of_bound
      ((measurable_truncReward hΦ τ).comp measurable_prodMk_left).aestronglyMeasurable 1
      (Eventually.of_forall fun u => by
        rw [Real.norm_eq_abs, abs_of_nonneg (truncReward_nonneg _ _)]
        exact truncReward_le_one _ _)
  calc ∫ ω, fluct Φ π i ω * fluct Φ π j ω ∂CanonicalWienerSpace.P (T := T) x
      = ∫ ω, g ((fluct Φ π i ω, CanonicalWienerSpace.B (π.left j) ω),
          CanonicalWienerSpace.B (π.right j) ω - CanonicalWienerSpace.B (π.left j) ω)
          ∂CanonicalWienerSpace.P (T := T) x :=
        integral_congr_ae (Eventually.of_forall fun ω => (h1 ω).symm)
    _ = _ := key
    _ = 0 := (integral_congr_ae (Eventually.of_forall h2)).trans (integral_zero _ _)

/-- **Subgoal** (Theorem 5.2, alternative proof, orthogonality): for any set `S` of intervals,
`E_x (∑_{i ∈ S} D_i)^2 = ∑_{i ∈ S} E_x D_i^2`. -/
theorem integral_sq_sum_fluct (hΦ : ∀ τ, Measurable (Φ τ)) (x : Rd d) (π : Partition T)
    (S : Finset (Fin π.m)) :
    ∫ ω, (∑ i ∈ S, fluct Φ π i ω) ^ 2 ∂CanonicalWienerSpace.P (T := T) x =
      ∑ i ∈ S, ∫ ω, fluct Φ π i ω ^ 2 ∂CanonicalWienerSpace.P (T := T) x := by
  have hP := CanonicalWienerSpace.isProbabilityMeasure_P (T := T) x
  have hint : ∀ i j, Integrable (fun ω => fluct Φ π i ω * fluct Φ π j ω)
      (CanonicalWienerSpace.P (T := T) x) := fun i j =>
    Integrable.of_bound ((measurable_fluct hΦ π i).mul (measurable_fluct hΦ π j)).aestronglyMeasurable
      1 (Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_mul]
        nlinarith [abs_fluct_le_one (Φ := Φ) π i ω, abs_fluct_le_one (Φ := Φ) π j ω,
          abs_nonneg (fluct Φ π i ω), abs_nonneg (fluct Φ π j ω)])
  simp_rw [sq, Finset.sum_mul_sum]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => hint i j)]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [integral_finsetSum _ (fun j _ => hint i j), Finset.sum_eq_single i]
  · intro j _ hji
    rcases lt_or_gt_of_ne hji with h | h
    · simp_rw [mul_comm (fluct Φ π i _)]
      exact integral_fluct_mul_fluct hΦ x π h
    · exact integral_fluct_mul_fluct hΦ x π h
  · intro hi'
    exact absurd hi hi'

/-- **Subgoal** (Theorem 5.2, alternative proof, Jensen): `(∫ f p_τ)^2 ≤ ∫ f^2 p_τ` for the truncated
reward. -/
theorem ofReal_sq_integral_truncReward_le (hΦ : ∀ τ, Measurable (Φ τ)) {τ : ℝ} (hτ : 0 < τ)
    (y : Rd d) :
    ENNReal.ofReal ((∫ u, truncReward Φ τ (y, u) ∂incLaw d τ) ^ 2) ≤
      ∫⁻ u, ENNReal.ofReal (heatKernel d τ u) * ENNReal.ofReal (truncReward Φ τ (y, u) ^ 2) := by
  have := isProbabilityMeasure_incLaw (d := d) hτ
  have hfm : Measurable fun u => truncReward Φ τ (y, u) :=
    (measurable_truncReward hΦ τ).comp measurable_prodMk_left
  have hf : Integrable (fun u => truncReward Φ τ (y, u)) (incLaw d τ) :=
    Integrable.of_bound hfm.aestronglyMeasurable 1 (Eventually.of_forall fun u => by
      rw [Real.norm_eq_abs, abs_of_nonneg (truncReward_nonneg _ _)]
      exact truncReward_le_one _ _)
  have hf2 : Integrable (fun u => truncReward Φ τ (y, u) ^ 2) (incLaw d τ) :=
    Integrable.of_bound (hfm.pow_const 2).aestronglyMeasurable 1 (Eventually.of_forall fun u => by
      have h1 := truncReward_nonneg (Φ := Φ) τ (y, u)
      have h2 := truncReward_le_one (Φ := Φ) τ (y, u)
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      nlinarith)
  have hJ : (∫ u, truncReward Φ τ (y, u) ∂incLaw d τ) ^ 2 ≤
      ∫ u, truncReward Φ τ (y, u) ^ 2 ∂incLaw d τ :=
    (Even.convexOn_pow (𝕜 := ℝ) even_two).map_integral_le (continuous_pow 2).continuousOn
      isClosed_univ (Eventually.of_forall fun _ => mem_univ _) hf hf2
  refine (ENNReal.ofReal_le_ofReal hJ).trans (le_of_eq ?_)
  rw [ofReal_integral_eq_lintegral_ofReal hf2 (Eventually.of_forall fun _ => sq_nonneg _),
    lintegral_withDensity_eq_lintegral_mul _ (measurable_heatKernel τ)
      (hfm.pow_const 2).ennreal_ofReal]
  rfl

/-- **Subgoal** (Theorem 5.2, alternative proof, second moments): `E_x D_i^2 ≤ 2 E_x min(Y_i, 1)^2`. -/
theorem lintegral_fluct_sq_le (hΦ : ∀ τ, Measurable (Φ τ)) (x : Rd d) (π : Partition T)
    (i : Fin π.m) :
    ∫⁻ ω, ENNReal.ofReal (fluct Φ π i ω ^ 2) ∂CanonicalWienerSpace.P (T := T) x ≤
      2 * ∫⁻ ω, min (reward Φ π i ω) 1 ^ 2 ∂CanonicalWienerSpace.P (T := T) x := by
  set τ := π.right i - π.left i with hτdef
  have hτ : 0 < τ := sub_pos.2 (π.left_lt_right i)
  have hb := itoL2.measurable_B_naturalSigma (d := d) (T := T) (π.t_mem i.castSucc) le_rfl
  have hbm : Measurable (CanonicalWienerSpace.B (d := d) (T := T) (π.left i)) :=
    brownianIto.measurable_B _
  have hrm : Measurable (CanonicalWienerSpace.B (d := d) (T := T) (π.right i)) :=
    brownianIto.measurable_B _
  have htr : ∀ ω, ENNReal.ofReal (truncReward Φ τ (CanonicalWienerSpace.B (π.left i) ω,
      CanonicalWienerSpace.B (π.right i) ω - CanonicalWienerSpace.B (π.left i) ω) ^ 2) =
        min (reward Φ π i ω) 1 ^ 2 := by
    intro ω
    rw [truncReward, ENNReal.ofReal_pow ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _))]
    rfl
  have hpt : ∀ ω, ENNReal.ofReal (fluct Φ π i ω ^ 2) ≤
      min (reward Φ π i ω) 1 ^ 2 + ENNReal.ofReal (truncMean Φ π i ω ^ 2) := by
    intro ω
    rw [← htr ω, ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 := truncReward_nonneg (Φ := Φ) τ (CanonicalWienerSpace.B (π.left i) ω,
      CanonicalWienerSpace.B (π.right i) ω - CanonicalWienerSpace.B (π.left i) ω)
    have h3 := truncMean_nonneg (Φ := Φ) π i ω
    unfold fluct
    nlinarith
  have hmean : ∫⁻ ω, ENNReal.ofReal (truncMean Φ π i ω ^ 2) ∂CanonicalWienerSpace.P (T := T) x ≤
      ∫⁻ ω, min (reward Φ π i ω) 1 ^ 2 ∂CanonicalWienerSpace.P (T := T) x := by
    have hΨ : Measurable fun q : Rd d × Rd d => ENNReal.ofReal (truncReward Φ τ q ^ 2) :=
      ((measurable_truncReward hΦ τ).pow_const 2).ennreal_ofReal
    calc ∫⁻ ω, ENNReal.ofReal (truncMean Φ π i ω ^ 2) ∂CanonicalWienerSpace.P (T := T) x
        ≤ ∫⁻ ω, (∫⁻ u, ENNReal.ofReal (heatKernel d (π.right i - π.left i) u) *
            ENNReal.ofReal (truncReward Φ τ (CanonicalWienerSpace.B (π.left i) ω, u) ^ 2))
            ∂CanonicalWienerSpace.P (T := T) x :=
          lintegral_mono fun ω => ofReal_sq_integral_truncReward_le hΦ hτ _
      _ = ∫⁻ ω, ENNReal.ofReal (truncReward Φ τ (CanonicalWienerSpace.B (π.left i) ω,
            CanonicalWienerSpace.B (π.right i) ω - CanonicalWienerSpace.B (π.left i) ω) ^ 2)
            ∂CanonicalWienerSpace.P (T := T) x :=
          (lintegral_past_increment x (π.t_mem i.castSucc).1 (π.left_lt_right i)
            (π.t_mem i.succ).2 hb hΨ).symm
      _ = _ := lintegral_congr fun ω => htr ω
  have hmin : Measurable fun ω => min (reward Φ π i ω) 1 ^ 2 :=
    (((hΦ τ).comp (hbm.prodMk (hrm.sub hbm))).min measurable_const).pow_const 2
  calc _ ≤ ∫⁻ ω, (min (reward Φ π i ω) 1 ^ 2 + ENNReal.ofReal (truncMean Φ π i ω ^ 2))
        ∂CanonicalWienerSpace.P (T := T) x := lintegral_mono hpt
    _ = ∫⁻ ω, min (reward Φ π i ω) 1 ^ 2 ∂CanonicalWienerSpace.P (T := T) x +
        ∫⁻ ω, ENNReal.ofReal (truncMean Φ π i ω ^ 2) ∂CanonicalWienerSpace.P (T := T) x :=
      lintegral_add_left hmin _
    _ ≤ _ := by rw [two_mul]; exact add_le_add le_rfl hmean

end fluct

/-- **Subgoal** (Theorem 5.2, alternative proof, truncation): `min(y, 1)^2 ≤ y^r` for `r ≤ 2`. -/
theorem min_one_sq_le_rpow {r : ℝ} (hr1 : 1 ≤ r) (hr2 : r ≤ 2) (y : ℝ≥0∞) :
    min y 1 ^ 2 ≤ y ^ r := by
  rcases le_total y 1 with hy | hy
  · rw [min_eq_left hy, ← ENNReal.rpow_two]
    exact ENNReal.rpow_le_rpow_of_exponent_ge hy hr2
  · rw [min_eq_right hy, one_pow]
    exact ENNReal.one_le_rpow hy (by linarith)

/-- **Subgoal** (Theorem 5.2, alternative proof, truncation): `y - min(y, 1) ≤ y^r` for `r ≥ 1`. -/
theorem sub_min_one_le_rpow {r : ℝ} (hr1 : 1 ≤ r) (y : ℝ≥0∞) : y - min y 1 ≤ y ^ r := by
  rcases le_total y 1 with hy | hy
  · rw [min_eq_left hy, tsub_self]
    exact zero_le
  · calc y - min y 1 ≤ y := tsub_le_self
      _ = y ^ (1 : ℝ) := (ENNReal.rpow_one y).symm
      _ ≤ y ^ r := ENNReal.rpow_le_rpow_of_exponent_le hy hr1

section main

variable {Φ : ℝ → Rd d × Rd d → ℝ≥0∞}

/-- **Subgoal** (Theorem 5.2, Appendix B: measurability of the interval rewards). -/
theorem measurable_reward (hΦ : ∀ τ, Measurable (Φ τ)) (π : Partition T) (i : Fin π.m) :
    Measurable (reward Φ π i) :=
  (hΦ _).comp ((brownianIto.measurable_B _).prodMk
    ((brownianIto.measurable_B _).sub (brownianIto.measurable_B _)))

/-- **Subgoal** (Theorem 5.2, alternative proof, replaces eqs. (39)-(40)): let `1 ≤ r ≤ 2` and suppose
`∑_n ∑_i E_x Y_i^r < ∞` (this is eq. (38) combined with eq. (16)). Then for every choice of sets
`S_n` of intervals, almost surely
`∑_{i ∈ S_n} Y_i - ∑_{i ∈ S_n} m_i → 0`, where `m_i = E_x[min(Y_i, 1) | 𝓕_{t_i}]` is computed
against the Gaussian increment law (`truncMean`). No martingale moment inequality is used: the
truncated fluctuations are orthogonal in `L²` and the excess `Y_i - min(Y_i, 1) ≤ Y_i^r`. -/
theorem ae_tendsto_sum_reward_sub_truncMean (hΦ : ∀ τ, Measurable (Φ τ)) (x : Rd d)
    (π : ℕ → Partition T) {r : ℝ} (hr1 : 1 ≤ r) (hr2 : r ≤ 2)
    (hsum : ∑' n, ∑ i, ∫⁻ ω, reward Φ (π n) i ω ^ r ∂CanonicalWienerSpace.P (T := T) x ≠ ∞)
    (S : ∀ n, Finset (Fin (π n).m)) :
    ∀ᵐ ω ∂CanonicalWienerSpace.P (T := T) x,
      Tendsto (fun n => ∑ i ∈ S n, (reward Φ (π n) i ω).toReal -
        ∑ i ∈ S n, truncMean Φ (π n) i ω) atTop (𝓝 0) := by
  set P := CanonicalWienerSpace.P (T := T) x
  have hP := CanonicalWienerSpace.isProbabilityMeasure_P (T := T) x
  set M : ℕ → ℝ≥0∞ := fun n => ∑ i, ∫⁻ ω, reward Φ (π n) i ω ^ r ∂P with hM
  set A : ℕ → CanonicalWienerSpace d T → ℝ≥0∞ := fun n ω =>
    ENNReal.ofReal ((∑ i ∈ S n, fluct Φ (π n) i ω) ^ 2) with hA
  set X : ℕ → CanonicalWienerSpace d T → ℝ≥0∞ := fun n ω =>
    ∑ i ∈ S n, (reward Φ (π n) i ω - min (reward Φ (π n) i ω) 1) with hX
  have hAm : ∀ n, Measurable (A n) := fun n =>
    ((Finset.measurable_sum _ fun i _ => measurable_fluct hΦ (π n) i).pow_const 2).ennreal_ofReal
  have hXm : ∀ n, Measurable (X n) := fun n =>
    Finset.measurable_sum _ fun i _ =>
      (measurable_reward hΦ (π n) i).sub ((measurable_reward hΦ (π n) i).min measurable_const)
  have hAle : ∀ n, ∫⁻ ω, A n ω ∂P ≤ 2 * M n := by
    intro n
    have hint : ∀ i, Integrable (fun ω => fluct Φ (π n) i ω ^ 2) P := fun i =>
      Integrable.of_bound ((measurable_fluct hΦ (π n) i).pow_const 2).aestronglyMeasurable 1
        (Eventually.of_forall fun ω => by
          have h := abs_fluct_le_one (Φ := Φ) (π n) i ω
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
          nlinarith [abs_nonneg (fluct Φ (π n) i ω)])
    have hint2 : Integrable (fun ω => (∑ i ∈ S n, fluct Φ (π n) i ω) ^ 2) P := by
      simp_rw [sq, Finset.sum_mul_sum]
      refine integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => ?_
      exact Integrable.of_bound ((measurable_fluct hΦ (π n) i).mul
        (measurable_fluct hΦ (π n) j)).aestronglyMeasurable 1 (Eventually.of_forall fun ω => by
          rw [Real.norm_eq_abs, abs_mul]
          nlinarith [abs_fluct_le_one (Φ := Φ) (π n) i ω, abs_fluct_le_one (Φ := Φ) (π n) j ω,
            abs_nonneg (fluct Φ (π n) i ω), abs_nonneg (fluct Φ (π n) j ω)])
    calc ∫⁻ ω, A n ω ∂P
        = ENNReal.ofReal (∫ ω, (∑ i ∈ S n, fluct Φ (π n) i ω) ^ 2 ∂P) :=
          (ofReal_integral_eq_lintegral_ofReal hint2
            (Eventually.of_forall fun _ => sq_nonneg _)).symm
      _ = ∑ i ∈ S n, ∫⁻ ω, ENNReal.ofReal (fluct Φ (π n) i ω ^ 2) ∂P := by
          rw [integral_sq_sum_fluct hΦ x (π n) (S n),
            ENNReal.ofReal_sum_of_nonneg fun i _ => integral_nonneg fun _ => sq_nonneg _]
          refine Finset.sum_congr rfl fun i _ => ?_
          exact ofReal_integral_eq_lintegral_ofReal (hint i)
            (Eventually.of_forall fun _ => sq_nonneg _)
      _ ≤ ∑ i ∈ S n, 2 * ∫⁻ ω, reward Φ (π n) i ω ^ r ∂P :=
          Finset.sum_le_sum fun i _ => (lintegral_fluct_sq_le hΦ x (π n) i).trans
            (mul_le_mul' le_rfl (lintegral_mono fun ω => min_one_sq_le_rpow hr1 hr2 _))
      _ ≤ ∑ i, 2 * ∫⁻ ω, reward Φ (π n) i ω ^ r ∂P :=
          Finset.sum_le_sum_of_subset (Finset.subset_univ _)
      _ = 2 * M n := (Finset.mul_sum _ _ _).symm
  have hXle : ∀ n, ∫⁻ ω, X n ω ∂P ≤ M n := by
    intro n
    have hXi : ∀ i, Measurable fun ω => reward Φ (π n) i ω - min (reward Φ (π n) i ω) 1 :=
      fun i => (measurable_reward hΦ (π n) i).sub
        ((measurable_reward hΦ (π n) i).min measurable_const)
    rw [hX]
    dsimp only
    rw [lintegral_finsetSum' _ fun i _ => (hXi i).aemeasurable]
    exact (Finset.sum_le_sum fun i _ => lintegral_mono fun ω => sub_min_one_le_rpow hr1 _).trans
      (Finset.sum_le_sum_of_subset (Finset.subset_univ _))
  have hZ : ∀ᵐ ω ∂P, Tendsto (fun n => A n ω + X n ω) atTop (𝓝 0) := by
    refine ae_tendsto_zero_of_tsum_lintegral_lt_top (fun n => ((hAm n).add (hXm n)).aemeasurable) ?_
    calc ∑' n, ∫⁻ ω, A n ω + X n ω ∂P ≤ ∑' n, 3 * M n := by
          refine ENNReal.tsum_le_tsum fun n => ?_
          rw [lintegral_add_left (hAm n)]
          calc ∫⁻ ω, A n ω ∂P + ∫⁻ ω, X n ω ∂P ≤ 2 * M n + M n := add_le_add (hAle n) (hXle n)
            _ = 3 * M n := by ring
      _ = 3 * ∑' n, M n := ENNReal.tsum_mul_left
      _ < ∞ := ENNReal.mul_lt_top (by norm_num) (lt_top_iff_ne_top.2 hsum)
  have hfin : ∀ᵐ ω ∂P, ∀ n, ∀ i, reward Φ (π n) i ω < ∞ := by
    rw [ae_all_iff]
    intro n
    rw [ae_all_iff]
    intro i
    have hne : ∫⁻ ω, reward Φ (π n) i ω ^ r ∂P ≠ ∞ := by
      refine ne_top_of_le_ne_top hsum ?_
      calc ∫⁻ ω, reward Φ (π n) i ω ^ r ∂P ≤ M n :=
            Finset.single_le_sum (f := fun i => ∫⁻ ω, reward Φ (π n) i ω ^ r ∂P)
              (fun _ _ => zero_le) (Finset.mem_univ i)
        _ ≤ ∑' n, M n := ENNReal.le_tsum n
    filter_upwards [ae_lt_top' ((measurable_reward hΦ (π n) i).pow_const r).aemeasurable hne]
      with ω hω
    exact (ENNReal.rpow_lt_top_iff_of_pos (by linarith)).1 hω
  filter_upwards [hZ, hfin] with ω hω hf
  have hA0 : Tendsto (fun n => A n ω) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hω (fun _ => zero_le)
      fun n => le_self_add
  have hX0 : Tendsto (fun n => X n ω) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hω (fun _ => zero_le)
      fun n => le_add_self
  have hA0' : Tendsto (fun n => Real.sqrt (A n ω).toReal) atTop (𝓝 0) := by
    have := ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hA0)
    simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto 0).comp this
  have hX0' : Tendsto (fun n => (X n ω).toReal) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hX0
  have hdecomp : ∀ n, ∑ i ∈ S n, (reward Φ (π n) i ω).toReal - ∑ i ∈ S n, truncMean Φ (π n) i ω =
      ∑ i ∈ S n, fluct Φ (π n) i ω + (X n ω).toReal := by
    intro n
    rw [hX, ENNReal.toReal_sum fun i _ => ne_top_of_le_ne_top (hf n i).ne tsub_le_self,
      ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hmin : min (reward Φ (π n) i ω) 1 ≤ reward Φ (π n) i ω := min_le_left _ _
    rw [ENNReal.toReal_sub_of_le hmin (hf n i).ne]
    unfold fluct truncReward
    change _ = (min (reward Φ (π n) i ω) 1).toReal - truncMean Φ (π n) i ω + _
    ring
  refine squeeze_zero_norm (fun n => ?_) (by simpa using hA0'.add hX0')
  rw [hdecomp n, Real.norm_eq_abs]
  refine (abs_add_le _ _).trans (add_le_add (le_of_eq ?_) (le_of_eq ?_))
  · rw [hA, ENNReal.toReal_ofReal (sq_nonneg _), Real.sqrt_sq_eq_abs]
  · exact abs_of_nonneg ENNReal.toReal_nonneg

end main

end appendix_B

end WeakPathwiseIto

