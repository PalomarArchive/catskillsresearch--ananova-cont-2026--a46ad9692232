/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache-2.0 license as described in file LICENSE.
-/
module

public import Mathlib
public import WeakPathwiseIto.Appendix.AppendixBSmooth
public import WeakPathwiseIto.Appendix.BrownianQuadraticVariation
public import WeakPathwiseIto.Main.MeshSummability

/-!
# Theorem 5.2 (v3), Appendix B: the three sums for a continuous integrand

In Appendix B, the convergence (uniform in `t`) of the three partial sums for each approximating
function `h_j` rests on the quadratic variation identity and on uniform continuity of `h_j` on
compact sets. For a continuous `h`
(in particular `h_j ∈ C_c^∞`) and partitions with `∑_n |π_n| < ∞`:
* `∑_{t_{i+1} ≤ t} Δt_i h(b_{i+1}) → ∫_0^t h(B(s)) ds` (Riemann sums; every path);
* `∑_{t_{i+1} ≤ t} |Δ_i B|^2 h(b_{i+1}) → d ∫_0^t h(B(s)) ds` (a.s., from `[B]_π = t I_d`);
* `∑_{t_{i+1} ≤ t} ∫ h L_B^{n,i} → d ∫_0^t h(B(s)) ds` (a.s.; the discrepancy with the previous sum is
  at most the oscillation of `h` at the largest spatial increment times the terminal quadratic sum),
all uniformly in `t ∈ [0, T]`. Only continuity of `h` is used (uniform continuity on a compact
neighbourhood of the path).
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal RealInnerProductSpace
open WeakPathwiseIto.discreteOccupationDensity

namespace WeakPathwiseIto

namespace appendix_B

variable {d : ℕ} {T : ℝ}

/-- **Subgoal** (Appendix B: Brownian paths are continuous on `[0, T]`). -/
theorem continuousOn_path (ω : CanonicalWienerSpace d T) :
    ContinuousOn (CanonicalWienerSpace.path ω) (Icc 0 T) := by
  rw [continuousOn_iff_continuous_domRestrict]
  have h : (Icc 0 T).domRestrict (CanonicalWienerSpace.path ω) = ω := by
    funext t
    simp [Set.domRestrict, CanonicalWienerSpace.path, CanonicalWienerSpace.B, t.2]
  rw [h]
  exact ω.continuous

/-- **Subgoal** (eq. (16) ⟹ `|π_n| → 0`). -/
theorem tendsto_mesh_of_meshSummable {π : ℕ → Partition T} {r : ℝ} (hπ : MeshSummable π r)
    (hr : 1 < r) (hr2 : r ≤ 2) : Tendsto (fun n => (π n).mesh) atTop (𝓝 0) :=
  (tendsto_add_atTop_iff_nat 1).1 (hπ.summable_mesh hr hr2).tendsto_atTop_zero

/-- **Subgoal** (Riemann sums): if `|π_n| → 0` then `∑_{t_{i+1} ≤ s} Δt_i → s` for `s ∈ [0, T]`. -/
theorem tendsto_sum_cells {π : ℕ → Partition T} (hπ : Tendsto (fun n => (π n).mesh) atTop (𝓝 0)) :
    ∀ s ∈ Icc 0 T, Tendsto (fun n => ∑ i ∈ Finset.univ.filter (fun i => (π n).right i ≤ s),
      ((π n).right i - (π n).left i)) atTop (𝓝 (1 * s)) := by
  intro s hs
  rw [one_mul]
  refine tendsto_iff_norm_sub_tendsto_zero.2
    (squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) hπ)
  rw [Real.norm_eq_abs]
  exact abs_sum_cells_sub_le (π n) hs

/-- **Subgoal**: `|v|^2 = ∑_j ⟨v, e_j⟩^2`. -/
theorem norm_sq_eq_sum_inner (v : Rd d) : ‖v‖ ^ 2 = ∑ j, ⟪v, Rd.basisVec j⟫ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [Rd.basisVec, EuclideanSpace.inner_single_right]

/-- **Subgoal** (Brownian quadratic variation, trace): with `∑_n |π_n| < ∞`, almost surely
`∑_{t_{i+1} ≤ s} |Δ_i B|^2 → d s` for every `s ∈ [0, T]`. -/
theorem ae_tendsto_sum_sq (hT : 0 < T) {π : ℕ → Partition T}
    (hπ : Summable fun n => (π (n + 1)).mesh) (x : Rd d) :
    ∀ᵐ ω ∂CanonicalWienerSpace.P (T := T) x, ∀ s ∈ Icc 0 T,
      Tendsto (fun n => ∑ i ∈ Finset.univ.filter (fun i => (π n).right i ≤ s),
        ‖CanonicalWienerSpace.B ((π n).right i) ω - CanonicalWienerSpace.B ((π n).left i) ω‖ ^ 2)
        atTop (𝓝 (d * s)) := by
  have h := ae_all_iff.2 fun j : Fin d => ae_tendsto_discreteQV_inner hT hπ x (Rd.basisVec j)
  filter_upwards [h] with ω hω s hs
  have e : ∀ n, ∑ i ∈ Finset.univ.filter (fun i => (π n).right i ≤ s),
      ‖CanonicalWienerSpace.B ((π n).right i) ω - CanonicalWienerSpace.B ((π n).left i) ω‖ ^ 2 =
      ∑ j, discreteQuadraticVariation (π n)
        (fun s => ⟪CanonicalWienerSpace.path ω s, Rd.basisVec j⟫) s := by
    intro n
    simp only [discreteQuadraticVariation]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [norm_sq_eq_sum_inner]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [inner_sub_left]
    rfl
  simp_rw [e]
  have hl : (d : ℝ) * s = ∑ j : Fin d, ‖Rd.basisVec j‖ ^ 2 * s := by
    simp [Rd.basisVec]
  rw [hl]
  exact tendsto_finsetSum _ fun j _ => hω j s hs

/-- **Subgoal** (eq. (7)): `𝓛_{a,b}` vanishes off the ball `Q = B̄((a+b)/2, |b-a|/2)`. -/
theorem piece_eq_zero_of_notMem {a b x : Rd d} (hx : x ∉ incrementBall a b) : piece a b x = 0 := by
  unfold piece
  split_ifs
  · rfl
  · exact Set.indicator_of_notMem hx _

/-- **Subgoal** (eq. (7)): points of `Q` are within `|b - a|` of `b`. -/
theorem norm_sub_right_le_of_mem {a b x : Rd d} (hx : x ∈ incrementBall a b) :
    ‖x - b‖ ≤ ‖b - a‖ := by
  rw [incrementBall, Metric.mem_closedBall] at hx
  have h1 := dist_triangle x (midpoint ℝ a b) b
  rw [dist_midpoint_right (𝕜 := ℝ)] at h1
  rw [← dist_eq_norm, ← dist_eq_norm, dist_comm b]
  have h2 : ‖(2 : ℝ)‖⁻¹ * dist a b = dist a b / 2 := by rw [Real.norm_two]; ring
  linarith

/-- **Subgoal** (Appendix B, smooth case, right-endpoint comparison): if `φ` is continuous and
`|φ(x) - φ(b)| ≤ ε` whenever `|x - b| ≤ |b - a|`, then
`|∫ φ 𝓛_{a,b} - φ(b) |b - a|^2| ≤ ε |b - a|^2`. -/
theorem abs_integral_mul_piece_sub_le {φ : Rd d → ℝ} (hφ : Continuous φ) (a b : Rd d) {ε : ℝ}
    (hmod : ∀ x, ‖x - b‖ ≤ ‖b - a‖ → |φ x - φ b| ≤ ε) :
    |(∫ x, φ x * piece a b x) - φ b * ‖b - a‖ ^ 2| ≤ ε * ‖b - a‖ ^ 2 := by
  have hint : Integrable (fun x => φ x * piece a b x) := by
    have hon : IntegrableOn (fun x => φ x * piece a b x) (incrementBall a b) :=
      (integrable_piece a b).integrableOn.continuousOn_mul hφ.continuousOn
        (isCompact_closedBall _ _)
    refine (integrableOn_iff_integrable_of_support_subset fun x hx => ?_).1 hon
    by_contra hQ
    exact hx (by simp [piece_eq_zero_of_notMem hQ])
  have hP : ∀ x, |(φ x - φ b) * piece a b x| ≤ ε * piece a b x := by
    intro x
    have hP0 := piece_nonneg a b x
    by_cases hx : x ∈ incrementBall a b
    · rw [abs_mul, abs_of_nonneg hP0]
      exact mul_le_mul_of_nonneg_right (hmod x (norm_sub_right_le_of_mem hx)) hP0
    · rw [piece_eq_zero_of_notMem hx, mul_zero, mul_zero, abs_zero]
  have e2 : φ b * ‖b - a‖ ^ 2 = ∫ x, φ b * piece a b x := by
    rw [integral_const_mul, integral_piece]
  rw [e2, ← integral_sub hint ((integrable_piece _ _).const_mul _)]
  have e3 : (fun x => φ x * piece a b x - φ b * piece a b x) =
      fun x => (φ x - φ b) * piece a b x := by
    funext x; ring
  rw [e3, ← Real.norm_eq_abs, ← integral_piece, ← integral_const_mul]
  exact norm_integral_le_of_norm_le ((integrable_piece _ _).const_mul ε)
    (Filter.Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hP x)

/-- **Subgoal** (Appendix B, smooth case: occupation sums vs right-endpoint quadratic sums): for a
continuous path `ω` with vanishing oscillation (6) and convergent terminal quadratic sums, and a
continuous `h`, if the right-endpoint quadratic sums `∑_{t_{i+1} ≤ t} h(ω(t_{i+1})) |Δ_i ω|^2` converge
uniformly on `[0, T]` to `G`, then so do the occupation sums `∑_{t_{i+1} ≤ t} ∫ h 𝓛^{n,i}_ω`. -/
theorem tendstoUniformlyOn_occupation_of {π : ℕ → Partition T} {ω : ℝ → Rd d}
    (hω : ContinuousOn ω (Icc 0 T))
    (hosc : Tendsto (fun n => pathOscillation ω (π n)) atTop (𝓝 0))
    {h : Rd d → ℝ} (hh : Continuous h) {S : ℝ}
    (hS : Tendsto (fun n => ∑ i, ‖ω ((π n).right i) - ω ((π n).left i)‖ ^ 2) atTop (𝓝 S))
    {G : ℝ → ℝ}
    (hU : TendstoUniformlyOn (fun n t => ∑ i ∈ Finset.univ.filter (fun i => (π n).right i ≤ t),
      h (ω ((π n).right i)) * ‖ω ((π n).right i) - ω ((π n).left i)‖ ^ 2) G atTop (Icc 0 T)) :
    TendstoUniformlyOn (fun n t => ∑ i ∈ Finset.univ.filter (fun i => (π n).right i ≤ t),
      ∫ z, h z * piece (ω ((π n).left i)) (ω ((π n).right i)) z) G atTop (Icc 0 T) := by
  rw [Metric.tendstoUniformlyOn_iff] at hU ⊢
  intro ε hε
  have hS0 : 0 ≤ S := ge_of_tendsto' hS fun n => Finset.sum_nonneg fun i _ => by positivity
  obtain ⟨R, hR⟩ := (isCompact_Icc.image_of_continuousOn hω).isBounded.exists_norm_le
  set ε' : ℝ := ε / (2 * (S + 1)) with hε'
  have hε'0 : 0 < ε' := by positivity
  obtain ⟨δ, hδ, hδh⟩ := Metric.uniformContinuousOn_iff_le.1
    ((isCompact_closedBall (0 : Rd d) (R + 1)).uniformContinuousOn_of_continuous hh.continuousOn)
    ε' hε'0
  have hev1 : ∀ᶠ n in atTop, pathOscillation ω (π n) < min δ 1 :=
    hosc.eventually (gt_mem_nhds (lt_min hδ one_pos))
  have hev2 : ∀ᶠ n in atTop, ∑ i, ‖ω ((π n).right i) - ω ((π n).left i)‖ ^ 2 < S + 1 :=
    hS.eventually (gt_mem_nhds (by linarith))
  filter_upwards [hev1, hev2, hU (ε / 2) (by positivity)] with n h1 h2 h3 t ht
  have hpiece : ∀ i : Fin (π n).m,
      |(∫ z, h z * piece (ω ((π n).left i)) (ω ((π n).right i)) z) -
        h (ω ((π n).right i)) * ‖ω ((π n).right i) - ω ((π n).left i)‖ ^ 2| ≤
      ε' * ‖ω ((π n).right i) - ω ((π n).left i)‖ ^ 2 := by
    intro i
    refine abs_integral_mul_piece_sub_le hh _ _ fun x hx => ?_
    have hinc := (lemma_4_2.norm_increment_le hω (π n) i).trans_lt h1
    have hb : ‖ω ((π n).right i)‖ ≤ R := hR _ ⟨_, (π n).t_mem _, rfl⟩
    have hx1 : ‖x - ω ((π n).right i)‖ < min δ 1 := hx.trans_lt hinc
    have hxn : ‖x‖ ≤ ‖x - ω ((π n).right i)‖ + ‖ω ((π n).right i)‖ := by
      calc ‖x‖ = ‖(x - ω ((π n).right i)) + ω ((π n).right i)‖ := by rw [sub_add_cancel]
        _ ≤ _ := norm_add_le _ _
    have hxm : x ∈ Metric.closedBall (0 : Rd d) (R + 1) := by
      rw [mem_closedBall_zero_iff]
      linarith [min_le_right δ 1]
    have hbm : ω ((π n).right i) ∈ Metric.closedBall (0 : Rd d) (R + 1) := by
      rw [mem_closedBall_zero_iff]
      linarith
    have := hδh x hxm _ hbm (by rw [dist_eq_norm]; exact (hx1.trans_le (min_le_left _ _)).le)
    rwa [Real.dist_eq] at this
  have hdiff : |(∑ i ∈ Finset.univ.filter (fun i => (π n).right i ≤ t),
        h (ω ((π n).right i)) * ‖ω ((π n).right i) - ω ((π n).left i)‖ ^ 2) -
      ∑ i ∈ Finset.univ.filter (fun i => (π n).right i ≤ t),
        ∫ z, h z * piece (ω ((π n).left i)) (ω ((π n).right i)) z| ≤ ε / 2 := by
    rw [← Finset.sum_sub_distrib]
    calc _ ≤ ∑ i ∈ Finset.univ.filter (fun i => (π n).right i ≤ t),
          |h (ω ((π n).right i)) * ‖ω ((π n).right i) - ω ((π n).left i)‖ ^ 2 -
            ∫ z, h z * piece (ω ((π n).left i)) (ω ((π n).right i)) z| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ Finset.univ.filter (fun i => (π n).right i ≤ t),
          ε' * ‖ω ((π n).right i) - ω ((π n).left i)‖ ^ 2 :=
          Finset.sum_le_sum fun i _ => by rw [abs_sub_comm]; exact hpiece i
      _ ≤ ∑ i, ε' * ‖ω ((π n).right i) - ω ((π n).left i)‖ ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun i _ _ => by positivity
      _ = ε' * ∑ i, ‖ω ((π n).right i) - ω ((π n).left i)‖ ^ 2 := by rw [Finset.mul_sum]
      _ ≤ ε' * (S + 1) := mul_le_mul_of_nonneg_left h2.le hε'0.le
      _ = ε / 2 := by rw [hε']; field_simp
  have h3t := h3 t ht
  rw [Real.dist_eq] at h3t ⊢
  calc _ ≤ |G t - ∑ i ∈ Finset.univ.filter (fun i => (π n).right i ≤ t),
          h (ω ((π n).right i)) * ‖ω ((π n).right i) - ω ((π n).left i)‖ ^ 2| + |(∑ i ∈ Finset.univ.filter (fun i => (π n).right i ≤ t),
        h (ω ((π n).right i)) * ‖ω ((π n).right i) - ω ((π n).left i)‖ ^ 2) -
      ∑ i ∈ Finset.univ.filter (fun i => (π n).right i ≤ t),
        ∫ z, h z * piece (ω ((π n).left i)) (ω ((π n).right i)) z| := abs_sub_le _ _ _
    _ < ε := by linarith

/-- **Theorem 5.2, smooth case** (Appendix B, the continuous-integrand step; alternative proof): let `T > 0`,
`∑_n |π_n| < ∞` and `h` continuous. For every starting point `x`, `P_x`-almost surely, uniformly in
`t ∈ [0, T]`:
`∑_{t_{i+1} ≤ t} ∫ h L_B^{n,i} → d ∫_0^t h(B(s)) ds`,
`∑_{t_{i+1} ≤ t} Δt_i h(b_{i+1}) → ∫_0^t h(B(s)) ds` and
`∑_{t_{i+1} ≤ t} |Δ_i B|^2 h(b_{i+1}) → d ∫_0^t h(B(s)) ds`. -/
theorem ae_tendstoUniformlyOn_continuous (hT : 0 < T) {π : ℕ → Partition T}
    (hπ : Summable fun n => (π (n + 1)).mesh) {h : Rd d → ℝ} (hh : Continuous h) (x : Rd d) :
    ∀ᵐ ω ∂CanonicalWienerSpace.P (T := T) x,
      TendstoUniformlyOn (fun n t => ∑ i ∈ Finset.univ.filter (fun i => (π n).right i ≤ t),
          ∫ z, h z * piece (CanonicalWienerSpace.B ((π n).left i) ω)
            (CanonicalWienerSpace.B ((π n).right i) ω) z)
        (fun t => d * ∫ s in (0 : ℝ)..t, h (CanonicalWienerSpace.B s ω)) atTop (Icc 0 T) ∧
      TendstoUniformlyOn (fun n t => ∑ i ∈ Finset.univ.filter (fun i => (π n).right i ≤ t),
          ((π n).right i - (π n).left i) * h (CanonicalWienerSpace.B ((π n).right i) ω))
        (fun t => ∫ s in (0 : ℝ)..t, h (CanonicalWienerSpace.B s ω)) atTop (Icc 0 T) ∧
      TendstoUniformlyOn (fun n t => ∑ i ∈ Finset.univ.filter (fun i => (π n).right i ≤ t),
          ‖CanonicalWienerSpace.B ((π n).right i) ω - CanonicalWienerSpace.B ((π n).left i) ω‖ ^ 2 *
            h (CanonicalWienerSpace.B ((π n).right i) ω))
        (fun t => d * ∫ s in (0 : ℝ)..t, h (CanonicalWienerSpace.B s ω)) atTop (Icc 0 T) := by
  have hmesh : Tendsto (fun n => (π n).mesh) atTop (𝓝 0) :=
    (tendsto_add_atTop_iff_nat 1).1 hπ.tendsto_atTop_zero
  filter_upwards [ae_tendsto_sum_sq hT hπ x] with ω hq
  have hg : ContinuousOn (fun s => h (CanonicalWienerSpace.B s ω)) (Icc 0 T) :=
    hh.comp_continuousOn (continuousOn_path ω)
  have hQV := tendstoUniformlyOn_sum_weighted
    (w := fun n i => ‖CanonicalWienerSpace.B ((π n).right i) ω -
      CanonicalWienerSpace.B ((π n).left i) ω‖ ^ 2) (fun _ _ => by positivity) hq hg
  have hTime := tendstoUniformlyOn_sum_weighted
    (w := fun n i => (π n).right i - (π n).left i)
    (fun n i => (sub_pos.2 ((π n).left_lt_right i)).le) (tendsto_sum_cells hmesh) hg
  simp only [one_mul] at hTime
  have hS : Tendsto (fun n => ∑ i, ‖CanonicalWienerSpace.path ω ((π n).right i) -
      CanonicalWienerSpace.path ω ((π n).left i)‖ ^ 2) atTop (𝓝 (d * T)) := by
    refine (hq T ⟨hT.le, le_rfl⟩).congr fun n => ?_
    rw [Finset.filter_true_of_mem fun i _ => ((π n).t_mem i.succ).2]
    rfl
  have hosc := pathOscillation.vanishes_of_mesh (continuousOn_path ω) hmesh
  refine ⟨tendstoUniformlyOn_occupation_of (continuousOn_path ω) hosc hh hS hQV, ?_, ?_⟩
  · exact hTime.congr (Eventually.of_forall fun n t _ =>
      Finset.sum_congr rfl fun i _ => mul_comm _ _)
  · exact hQV.congr (Eventually.of_forall fun n t _ =>
      Finset.sum_congr rfl fun i _ => mul_comm _ _)

end appendix_B

end WeakPathwiseIto
