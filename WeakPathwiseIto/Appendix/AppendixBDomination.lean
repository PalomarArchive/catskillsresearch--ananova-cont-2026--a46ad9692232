/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache-2.0 license as described in file LICENSE.
-/
module

public import Mathlib
public import WeakPathwiseIto.Appendix.AppendixBFluctuation
public import WeakPathwiseIto.Bessel.SecondMoment

/-!
# Theorem 5.2 (v3), Appendix B: time integrals along the partition (alternative proof, toward eq. (41))

For a Borel `G ≥ 0` let `V_i(G) = ∫_{t_i}^{t_{i+1}} G(B(s)) ds` and
`k_i(G) = ∫_0^{Δt_i} P_u G(b_i) du`. The paper uses `k_i = E_x[V_i | 𝓕_{t_i}]`; here this is the
explicit identity `E_x[Z V_i] = E_x[Z k_i]` for `𝓕_{t_i}`-measurable `Z ≥ 0` (Tonelli plus
independence of one increment at each time `t_i + u`). It is the input of the comparison
`∑_i k_i(G)(b_i) → ∫_0^T G(B(s)) ds` used in the alternative proof of eq. (41).
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Set ProbabilityTheory
open scoped ENNReal NNReal

namespace WeakPathwiseIto

namespace appendix_B

variable {d : ℕ} {T : ℝ}

/-- **Subgoal** (Theorem 5.2, Appendix B): translation form of the heat semigroup,
`∫ p_u(v) G(y + v) dv = P_u G(y)`. -/
theorem lintegral_heatKernel_mul_add (u : ℝ) (G : Rd d → ℝ≥0∞) (y : Rd d) :
    ∫⁻ v, ENNReal.ofReal (heatKernel d u v) * G (y + v) = brownianHitting.heatSemigroup d u G y := by
  unfold brownianHitting.heatSemigroup
  rw [← lintegral_add_left_eq_self (fun z => ENNReal.ofReal (heatKernel d u (z - y)) * G z) y]
  simp only [add_sub_cancel_left]

/-- The time integral `V_i(G) = ∫_{t_i}^{t_{i+1}} G(B(s)) ds` over the `i`-th interval. -/
def timeIntegral (G : Rd d → ℝ≥0∞) (π : Partition T) (i : Fin π.m)
    (ω : CanonicalWienerSpace d T) : ℝ≥0∞ :=
  ∫⁻ r in Ioc (π.left i) (π.right i), G (CanonicalWienerSpace.B r ω)

/-- Its conditional mean given `𝓕_{t_i}`: `k_i(G) = ∫_0^{Δt_i} P_u G(b_i) du`. -/
def heatMean (G : Rd d → ℝ≥0∞) (π : Partition T) (i : Fin π.m)
    (ω : CanonicalWienerSpace d T) : ℝ≥0∞ :=
  ∫⁻ u in Ioc 0 (π.right i - π.left i),
    brownianHitting.heatSemigroup d u G (CanonicalWienerSpace.B (π.left i) ω)

/-- **Subgoal** (Theorem 5.2, Appendix B: Markov property for time integrals): for
`0 ≤ s`, `τ > 0`, `s + τ ≤ T`, an `𝓕_s`-measurable `Z ≥ 0` and Borel `G ≥ 0`,
`E_x[Z ∫_s^{s+τ} G(B(r)) dr] = E_x[Z ∫_0^τ P_u G(B(s)) du]`. -/
theorem lintegral_mul_timeIntegral (x : Rd d) {s τ : ℝ} (hs : 0 ≤ s) (hτ : 0 < τ)
    (hsτ : s + τ ≤ T) {Z : CanonicalWienerSpace d T → ℝ≥0∞}
    (hZ : Measurable[IsItoIntegral.naturalSigma d T s] Z) {G : Rd d → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ ω, Z ω * (∫⁻ r in Ioc s (s + τ), G (CanonicalWienerSpace.B r ω))
        ∂CanonicalWienerSpace.P (T := T) x =
      ∫⁻ ω, Z ω * (∫⁻ u in Ioc 0 τ,
          brownianHitting.heatSemigroup d u G (CanonicalWienerSpace.B s ω))
        ∂CanonicalWienerSpace.P (T := T) x := by
  have hP := CanonicalWienerSpace.isProbabilityMeasure_P (T := T) x
  set P := CanonicalWienerSpace.P (T := T) x
  have hT : 0 ≤ T := by linarith
  have hZm : Measurable Z := hZ.mono (itoL2.naturalSigma_le s) le_rfl
  have hBu := brownianHitting.measurable_B_uncurry (d := d) hT
  have hBs : Measurable (CanonicalWienerSpace.B (d := d) (T := T) s) :=
    brownianIto.measurable_B s
  have hBsN := itoL2.measurable_B_naturalSigma (d := d) (T := T) ⟨hs, by linarith⟩ le_rfl
  have hm1 : Measurable fun q : CanonicalWienerSpace d T × ℝ =>
      Z q.1 * G (CanonicalWienerSpace.B q.2 q.1) :=
    (hZm.comp measurable_fst).mul (hG.comp (hBu.comp (measurable_snd.prodMk measurable_fst)))
  have hH := measurable_heatSemigroup_uncurry (d := d) hG
  have hr2 : ∀ y : Rd d, Measurable fun r : ℝ => brownianHitting.heatSemigroup d (r - s) G y := by
    intro y
    have h := hH.comp ((measurable_id.sub measurable_const).prodMk measurable_const :
      Measurable fun r : ℝ => ((r - s, y) : ℝ × Rd d))
    simp only [Function.comp_def] at h
    exact h
  have hm2 : Measurable fun q : CanonicalWienerSpace d T × ℝ =>
      Z q.1 * brownianHitting.heatSemigroup d (q.2 - s) G (CanonicalWienerSpace.B s q.1) := by
    have hq : Measurable fun q : CanonicalWienerSpace d T × ℝ =>
        ((q.2 - s, CanonicalWienerSpace.B s q.1) : ℝ × Rd d) :=
      (measurable_snd.sub measurable_const).prodMk
        (hBu.comp ((measurable_const (a := s)).prodMk measurable_fst))
    have hg2 := hH.comp hq
    simp only [Function.comp_def] at hg2
    exact Measurable.mul (f := fun q : CanonicalWienerSpace d T × ℝ => Z q.1) (hZm.comp measurable_fst) hg2
  have hpt : ∀ r ∈ Ioc s (s + τ), ∫⁻ ω, Z ω * G (CanonicalWienerSpace.B r ω) ∂P =
      ∫⁻ ω, Z ω * brownianHitting.heatSemigroup d (r - s) G (CanonicalWienerSpace.B s ω) ∂P := by
    intro r hr
    have hΦ : Measurable fun q : (ℝ≥0∞ × Rd d) × Rd d => q.1.1 * G (q.1.2 + q.2) :=
      (measurable_fst.comp measurable_fst).mul
        (hG.comp ((measurable_snd.comp measurable_fst).add measurable_snd))
    have key := lintegral_past_increment x hs hr.1 (hr.2.trans hsτ)
      (hZ.prodMk hBsN) hΦ
    calc ∫⁻ ω, Z ω * G (CanonicalWienerSpace.B r ω) ∂P
        = ∫⁻ ω, Z ω * G (CanonicalWienerSpace.B s ω +
            (CanonicalWienerSpace.B r ω - CanonicalWienerSpace.B s ω)) ∂P := by
          simp only [add_sub_cancel]
      _ = _ := key
      _ = _ := by
          refine lintegral_congr fun ω => ?_
          have hmu : Measurable fun u : Rd d => ENNReal.ofReal (heatKernel d (r - s) u) *
              G (CanonicalWienerSpace.B s ω + u) :=
            (measurable_heatKernel _).mul (hG.comp (measurable_const.add measurable_id))
          simp_rw [mul_left_comm _ (Z ω)]
          rw [lintegral_const_mul _ hmu, lintegral_heatKernel_mul_add]
  have hGr : ∀ ω : CanonicalWienerSpace d T, Measurable fun r : ℝ => G (CanonicalWienerSpace.B r ω) :=
    fun ω => hG.comp (hBu.comp (measurable_id.prodMk measurable_const))
  calc ∫⁻ ω, Z ω * (∫⁻ r in Ioc s (s + τ), G (CanonicalWienerSpace.B r ω)) ∂P
      = ∫⁻ ω, (∫⁻ r in Ioc s (s + τ), Z ω * G (CanonicalWienerSpace.B r ω)) ∂P :=
        lintegral_congr fun ω => (lintegral_const_mul _ (hGr ω)).symm
    _ = ∫⁻ r in Ioc s (s + τ), ∫⁻ ω, Z ω * G (CanonicalWienerSpace.B r ω) ∂P :=
        lintegral_lintegral_swap hm1.aemeasurable
    _ = ∫⁻ r in Ioc s (s + τ), ∫⁻ ω, Z ω *
          brownianHitting.heatSemigroup d (r - s) G (CanonicalWienerSpace.B s ω) ∂P :=
        setLIntegral_congr_fun measurableSet_Ioc hpt
    _ = ∫⁻ ω, (∫⁻ r in Ioc s (s + τ), Z ω *
          brownianHitting.heatSemigroup d (r - s) G (CanonicalWienerSpace.B s ω)) ∂P :=
        (lintegral_lintegral_swap hm2.aemeasurable).symm
    _ = _ := by
        refine lintegral_congr fun ω => ?_
        rw [lintegral_const_mul _ (hr2 _), ← setLIntegral_Ioc_add]
        simp only [add_sub_cancel_left]

/-- **Subgoal** (Theorem 5.2, Appendix B: `E_x[Z V_i] = E_x[Z k_i]` for `𝓕_{t_i}`-measurable
`Z ≥ 0`; the paper's `E_x[V_i | 𝓕_{t_i}] = k_i`). -/
theorem lintegral_mul_timeIntegral_eq (x : Rd d) (π : Partition T) (i : Fin π.m)
    {Z : CanonicalWienerSpace d T → ℝ≥0∞}
    (hZ : Measurable[IsItoIntegral.naturalSigma d T (π.left i)] Z) {G : Rd d → ℝ≥0∞}
    (hG : Measurable G) :
    ∫⁻ ω, Z ω * timeIntegral G π i ω ∂CanonicalWienerSpace.P (T := T) x =
      ∫⁻ ω, Z ω * heatMean G π i ω ∂CanonicalWienerSpace.P (T := T) x := by
  have h := lintegral_mul_timeIntegral (s := π.left i) (τ := π.right i - π.left i) x
    (π.t_mem i.castSucc).1 (sub_pos.2 (π.left_lt_right i))
    (by rw [add_sub_cancel]; exact (π.t_mem i.succ).2) hZ hG
  simp only [add_sub_cancel] at h
  exact h

/-- **Subgoal** (Theorem 5.2, Appendix B): the intervals of a partition are disjoint subsets of
`(0, T]`, so `∑_i V_i(G) ≤ ∫_0^T G(B(s)) ds`. -/
theorem sum_timeIntegral_le (G : Rd d → ℝ≥0∞) (π : Partition T) (ω : CanonicalWienerSpace d T) :
    ∑ i, timeIntegral G π i ω ≤ ∫⁻ r in Ioc 0 T, G (CanonicalWienerSpace.B r ω) := by
  show ∑ i : Fin π.m, ∫⁻ r in Ioc (π.t i.castSucc) (π.t i.succ), G (CanonicalWienerSpace.B r ω) ≤ _
  rw [← lintegral_biUnion_finset (fun i _ j _ hij =>
    brownianIto.disjoint_Ioc_grid π.strictMono.monotone hij) (fun _ _ => measurableSet_Ioc)]
  exact lintegral_mono_set (iUnion₂_subset fun i _ =>
    Ioc_subset_Ioc (π.t_mem _).1 (π.t_mem _).2)

/-- **Subgoal** (Theorem 5.2, Appendix B: Tonelli and the Markov property),
`E_x ∫_0^T g(B(s)) ds = ∫_0^T P_s g(x) ds`. -/
theorem lintegral_timeIntegral_eq (x : Rd d) (hT : 0 ≤ T) {g : Rd d → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ ω, (∫⁻ r in Ioc 0 T, g (CanonicalWienerSpace.B r ω)) ∂CanonicalWienerSpace.P (T := T) x =
      ∫⁻ r in Ioc 0 T, brownianHitting.heatSemigroup d r g x := by
  have hP := CanonicalWienerSpace.isProbabilityMeasure_P (T := T) x
  have hBu := brownianHitting.measurable_B_uncurry (d := d) hT
  have hm : Measurable fun q : CanonicalWienerSpace d T × ℝ => g (CanonicalWienerSpace.B q.2 q.1) :=
    hg.comp (hBu.comp (measurable_snd.prodMk measurable_fst))
  rw [lintegral_lintegral_swap hm.aemeasurable]
  exact setLIntegral_congr_fun measurableSet_Ioc fun r hr =>
    brownianHitting.lintegral_B_eq_heatSemigroup hr.1 hr.2 hg x

/-- **Subgoal** (Theorem 5.2, alternative proof, truncation of large values):
`(y - K)^+ ≤ K^{1-r} y^r` for `0 < K < ∞`, `r ≥ 1`. -/
theorem tsub_le_rpow_mul_rpow {K : ℝ≥0∞} (hK0 : K ≠ 0) (hKt : K ≠ ⊤) {r : ℝ} (hr : 1 ≤ r)
    (y : ℝ≥0∞) : y - K ≤ K ^ (1 - r) * y ^ r := by
  rcases le_or_gt y K with hy | hy
  · rw [tsub_eq_zero_of_le hy]; exact zero_le
  have hy0 : y ≠ 0 := (lt_of_le_of_lt zero_le hy).ne'
  rcases eq_or_ne y ⊤ with rfl | hyt
  · rw [ENNReal.top_rpow_of_pos (by linarith), ENNReal.mul_top
      (ENNReal.rpow_pos (pos_iff_ne_zero.2 hK0) hKt).ne']
    exact le_top
  calc y - K ≤ y := tsub_le_self
    _ = y ^ (1 - r) * y ^ r := by
        rw [← ENNReal.rpow_add _ _ hy0 hyt, sub_add_cancel, ENNReal.rpow_one]
    _ ≤ K ^ (1 - r) * y ^ r :=
        mul_le_mul' (ENNReal.rpow_le_rpow_of_nonpos (by linarith) hy.le) le_rfl

/-- **Subgoal** (Theorem 5.2, alternative proof, large values): for levels `K_n ∈ (0, ∞)` with
`∑_n K_n^{1-r} < ∞` and `∫_0^T P_s(G^r)(x) ds < ∞`, almost surely
`∑_i k_i((G - K_n)^+) → 0`. -/
theorem ae_tendsto_sum_heatMean_tsub (x : Rd d) (hT : 0 ≤ T) (π : ℕ → Partition T) {r : ℝ}
    (hr : 1 ≤ r) {K : ℕ → ℝ≥0∞} (hK0 : ∀ n, K n ≠ 0) (hKt : ∀ n, K n ≠ ⊤)
    (hK : ∑' n, K n ^ (1 - r) ≠ ∞) {G : Rd d → ℝ≥0∞} (hG : Measurable G)
    (hU : ∫⁻ s in Ioc 0 T, brownianHitting.heatSemigroup d s (fun z => G z ^ r) x ≠ ∞) :
    ∀ᵐ ω ∂CanonicalWienerSpace.P (T := T) x,
      Tendsto (fun n => ∑ i, heatMean (fun z => G z - K n) (π n) i ω) atTop (𝓝 0) := by
  set P := CanonicalWienerSpace.P (T := T) x
  have hGK : ∀ n, Measurable fun z => G z - K n := fun n => hG.sub measurable_const
  have hmeas : ∀ n (i : Fin (π n).m), Measurable (heatMean (fun z => G z - K n) (π n) i) := by
    intro n i
    have hH := measurable_heatSemigroup_uncurry (d := d) (hGK n)
    have hB : Measurable (CanonicalWienerSpace.B (d := d) (T := T) ((π n).left i)) :=
      brownianIto.measurable_B _
    have h2 : Measurable fun q : CanonicalWienerSpace d T × ℝ =>
        brownianHitting.heatSemigroup d q.2 (fun z => G z - K n)
          (CanonicalWienerSpace.B ((π n).left i) q.1) := by
      have h := hH.comp (measurable_snd.prodMk (hB.comp measurable_fst) :
        Measurable fun q : CanonicalWienerSpace d T × ℝ =>
          ((q.2, CanonicalWienerSpace.B ((π n).left i) q.1) : ℝ × Rd d))
      simp only [Function.comp_def] at h
      exact h
    exact h2.lintegral_prod_right'
  refine ae_tendsto_zero_of_tsum_lintegral_lt_top
    (fun n => (Finset.measurable_sum _ fun i _ => hmeas n i).aemeasurable) ?_
  have hbound : ∀ n, ∫⁻ ω, ∑ i, heatMean (fun z => G z - K n) (π n) i ω ∂P ≤
      K n ^ (1 - r) * ∫⁻ s in Ioc 0 T, brownianHitting.heatSemigroup d s (fun z => G z ^ r) x := by
    intro n
    have hGr : Measurable fun z => G z ^ r := hG.pow_const r
    calc ∫⁻ ω, ∑ i, heatMean (fun z => G z - K n) (π n) i ω ∂P
        = ∑ i, ∫⁻ ω, heatMean (fun z => G z - K n) (π n) i ω ∂P :=
          lintegral_finsetSum _ fun i _ => hmeas n i
      _ = ∑ i, ∫⁻ ω, timeIntegral (fun z => G z - K n) (π n) i ω ∂P := by
          refine Finset.sum_congr rfl fun i _ => ?_
          have h := lintegral_mul_timeIntegral_eq x (π n) i
            (measurable_const (a := (1 : ℝ≥0∞))) (hGK n)
          simp only [one_mul] at h
          exact h.symm
      _ = ∫⁻ ω, ∑ i, timeIntegral (fun z => G z - K n) (π n) i ω ∂P := by
          refine (lintegral_finsetSum' _ fun i _ => ?_).symm
          have hBu := brownianHitting.measurable_B_uncurry (d := d) hT
          exact (((hGK n).comp (hBu.comp (measurable_snd.prodMk measurable_fst))).lintegral_prod_right'
            (ν := volume.restrict (Ioc ((π n).left i) ((π n).right i)))).aemeasurable
      _ ≤ ∫⁻ ω, (∫⁻ r' in Ioc 0 T, G (CanonicalWienerSpace.B r' ω) - K n) ∂P :=
          lintegral_mono fun ω => sum_timeIntegral_le _ _ _
      _ ≤ ∫⁻ ω, (∫⁻ r' in Ioc 0 T, K n ^ (1 - r) * G (CanonicalWienerSpace.B r' ω) ^ r) ∂P :=
          lintegral_mono fun ω => lintegral_mono fun r' =>
            tsub_le_rpow_mul_rpow (hK0 n) (hKt n) hr _
      _ = K n ^ (1 - r) * ∫⁻ ω, (∫⁻ r' in Ioc 0 T, G (CanonicalWienerSpace.B r' ω) ^ r) ∂P := by
          have hBu := brownianHitting.measurable_B_uncurry (d := d) hT
          rw [← lintegral_const_mul]
          · refine lintegral_congr fun ω => ?_
            exact lintegral_const_mul _ (hGr.comp (hBu.comp (measurable_id.prodMk measurable_const)))
          · exact (hGr.comp (hBu.comp (measurable_snd.prodMk measurable_fst))).lintegral_prod_right'
      _ = _ := by rw [lintegral_timeIntegral_eq x hT hGr]
  calc ∑' n, ∫⁻ ω, ∑ i, heatMean (fun z => G z - K n) (π n) i ω ∂P
      ≤ ∑' n, K n ^ (1 - r) *
          ∫⁻ s in Ioc 0 T, brownianHitting.heatSemigroup d s (fun z => G z ^ r) x :=
        ENNReal.tsum_le_tsum hbound
    _ = (∑' n, K n ^ (1 - r)) *
          ∫⁻ s in Ioc 0 T, brownianHitting.heatSemigroup d s (fun z => G z ^ r) x :=
        ENNReal.tsum_mul_right
    _ < ∞ := ENNReal.mul_lt_top (lt_top_iff_ne_top.2 hK) (lt_top_iff_ne_top.2 hU)

end appendix_B

end WeakPathwiseIto

