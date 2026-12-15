/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache-2.0 license as described in file LICENSE.
-/
module

public import Mathlib
public import WeakPathwiseIto.Main.Proposition53Proof
public import WeakPathwiseIto.Main.Theorem52
public import WeakPathwiseIto.Main.Theorem51
public import WeakPathwiseIto.Main.WeakPathwiseIntegral
public import WeakPathwiseIto.Main.WeakCovariation
public import WeakPathwiseIto.Sobolev.PreciseRepresentative
public import WeakPathwiseIto.Sobolev.IsLebesguePoint
public import WeakPathwiseIto.Appendix.BrownianQuadraticVariation

/-! # Proposition 5.3, assembly (P53.E)

Steps of the paper's proof of Proposition 5.3 that combine Theorem 5.2's smooth sequence, the
`L²_loc` convergence of the gradients, the stopped integrals and Theorem 5.1:

* the gradients of the mollifications converge in `L²_loc` (`F ∈ W^{1,2}_loc`);
* Theorem 5.2's construction, keeping track of `∇F_m → ∇F` in `L²_loc`;
* subsequences keep Theorem 5.2's two conclusions;
* `∇F_m` is Lipschitz (`F_m ∈ C²_b`);
* the stopped energies are finite and summable (via `H_R`, `G_R` and the potential bound);
* Brownian paths have quadratic variation along `π` almost surely;
* `sup_t |J_m - J| → 0` almost surely;
* the weak pathwise integral is the limit of the Föllmer integrals;
* the final assembly. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal RealInnerProductSpace

namespace WeakPathwiseIto

namespace proposition_5_3

variable {d : ℕ} {T : ℝ}

/-- **Subgoal** (P53.E, G.1): for `F ∈ W^{1,2}_loc` with weak gradient `G`, each
`1_{B̄_r} ∂_i F` is in `L²` (uniqueness of weak derivatives). -/
theorem memLp_indicator_coord_of_memWLoc {F : Rd d → ℝ} (hFloc : MemWLoc 1 2 F) {G : Rd d → Rd d}
    (hG : IsWeakGradient F G)
    (i : Fin d) (r : ℝ) :
    MemLp ((Metric.closedBall (0 : Rd d) r).indicator fun z => Rd.coord i (G z)) 2 volume := by
  have hord : IsWeakDerivative.order (Pi.single i 1 : Fin d → ℕ) ≤ 1 := by
    simp [IsWeakDerivative.order]
  obtain ⟨g, hg, hgK⟩ := hFloc.2 _ hord
  have hae : (fun z => Rd.coord i (G z)) =ᵐ[volume] g := IsWeakDerivative.ae_unique (hG i) hg
  have hK := hgK _ (isCompact_closedBall (0 : Rd d) r)
  rw [memLp_indicator_iff_restrict Metric.isClosed_closedBall.measurableSet.nullMeasurableSet]
  exact hK.ae_eq (hae.filter_mono ae_restrict_le).symm


/-- **Subgoal** (P53.E, G.2): if `supp ψ ⊆ B(0, 1)` and `|y| < R`, then
`∫ f(z) ψ(y - z) dz` only sees `f` on `B̄(0, R + 1)`. -/
theorem mollify_eq_indicator_of_mem_ball {f ψ : Rd d → ℝ}
    (hψs : Function.support ψ ⊆ Metric.ball 0 1) {R : ℝ} {y : Rd d}
    (hy : y ∈ Metric.ball (0 : Rd d) R) :
    ∫ z, f z * ψ (y - z) =
      ∫ z, (Metric.closedBall (0 : Rd d) (R + 1)).indicator f z * ψ (y - z) := by
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  by_cases hz : ψ (y - z) = 0
  · simp [hz]
  have hm : y - z ∈ Metric.ball (0 : Rd d) 1 := hψs hz
  have hzR : z ∈ Metric.closedBall (0 : Rd d) (R + 1) := by
    rw [Metric.mem_ball, dist_zero_right] at hm hy
    rw [Metric.mem_closedBall, dist_zero_right]
    have : ‖z‖ ≤ ‖y‖ + ‖y - z‖ := by
      calc ‖z‖ = ‖y - (y - z)‖ := by rw [sub_sub_cancel]
        _ ≤ ‖y‖ + ‖y - z‖ := norm_sub_le _ _
    linarith
  simp [Set.indicator_of_mem hzR]


/-- **Subgoal** (P53.E, G.3): `∫_{B_R} |f|² ≤ ‖f‖_2²`. -/
theorem setLIntegral_ball_sq_le_eLpNorm {f : Rd d → ℝ} (hf : AEStronglyMeasurable f volume)
    (R : ℝ) :
    ∫⁻ y in Metric.ball (0 : Rd d) R, ‖f y‖ₑ ^ 2 ≤ eLpNorm f 2 volume ^ 2 := by
  calc ∫⁻ y in Metric.ball (0 : Rd d) R, ‖f y‖ₑ ^ 2 ≤ ∫⁻ y, ‖f y‖ₑ ^ 2 :=
        setLIntegral_le_lintegral _ _
    _ = eLpNorm f 2 volume ^ 2 := by
        have := hf
        rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
        simp only [ENNReal.toReal_ofNat, one_div]
        rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
        norm_num
        all_goals exact hf


/-- **Subgoal** (P53.E, G.4): `|v|² = ∑_i |v^i|²`. -/
theorem enorm_sq_eq_sum_coord (v : Rd d) : ‖v‖ₑ ^ 2 = ∑ i, ‖Rd.coord i v‖ₑ ^ 2 := by
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), EuclideanSpace.norm_sq_eq,
    ENNReal.ofReal_sum_of_nonneg fun i _ => sq_nonneg _]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [proposition_5_3.coord_apply, Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _),
    Real.norm_eq_abs, sq_abs]


/-- **Subgoal** (P53.E, G.5): for `f ∈ L²` and a mollifier `ψ`, `‖ψ ⋆ f - f‖_2 < ∞`. -/
theorem eLpNorm_mollify_sub_lt_top {f : Rd d → ℝ} (hf : MemLp f 2 volume) {ψ : Rd d → ℝ}
    (hψc : Continuous ψ) (hψ0 : ∀ x, 0 ≤ ψ x) (hψ1 : ∫ x, ψ x = 1) {r : ℝ}
    (hψs : Function.support ψ ⊆ Metric.ball 0 r) :
    eLpNorm (fun x => (∫ y, ψ (x - y) • f y) - f x) 2 volume < ∞ := by
  have hf' : MemLp f (ENNReal.ofReal 2) volume := by simpa using hf
  have := theorem_5_2.eLpNorm_mollify_sub_le (by norm_num : (1 : ℝ) ≤ 2) hf' hψc hψ0 hψ1 hψs
  rw [show (ENNReal.ofReal 2) = 2 by simp] at this
  refine this.trans_lt ?_
  refine lt_of_le_of_lt (iSup₂_le fun z _ => ?_ : _ ≤ eLpNorm f 2 volume + eLpNorm f 2 volume)
    (ENNReal.add_lt_top.2 ⟨hf.eLpNorm_lt_top, hf.eLpNorm_lt_top⟩)
  refine (eLpNorm_sub_le (f := fun x => f (x - z)) (g := f) (p := 2) (μ := volume)
    (by norm_num)).trans_eq ?_
  have := eLpNorm_comp_measurePreserving (p := 2) hf.aestronglyMeasurable
    (measurePreserving_sub_right volume z)
  rw [← this]; rfl


/-- **Subgoal** (P53.E, G.6): `x ↦ ∫ h(z) ψ(x - z) dz` is continuous for `h ∈ L¹_loc`, `ψ ∈ C_c`. -/
theorem continuous_mollify {h : Rd d → ℝ} (hh : LocallyIntegrable h) {ψ : Rd d → ℝ}
    (hψ : Continuous ψ)
    (hψc : HasCompactSupport ψ) : Continuous fun x => ∫ z, h z * ψ (x - z) := by
  have := hψc.continuous_convolution_right (ContinuousLinearMap.mul ℝ ℝ) hh hψ
  convert this using 1
  funext x
  rw [convolution_def]
  rfl


/-- **Subgoal** (P53.E, mollified gradients converge in `L²_loc`): for `F ∈ W^{1,2}_loc` with weak
gradient `G` and a standard mollifier `ψ_n` (support in `B(0, 1/(n+1))`), `∇(ψ_n ⋆ F) = ψ_n ⋆ G`
is finite in `L²(B_R)` and converges to `G` in `L²(B_R)` for every `R` ("Since `F_m` are
standard mollifications of `F ∈ W^{1,2}_loc`, `∇F_m → ∇F` in `L²_loc`"). -/
theorem tendsto_gradient_mollify_L2loc {F : Rd d → ℝ} (hFloc : MemWLoc 1 2 F)
    {G : Rd d → Rd d} (hG : IsWeakGradient F G) {ψ : ℕ → Rd d → ℝ}
    (hψ : ∀ n, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (ψ n)) (hψc : ∀ n, HasCompactSupport (ψ n))
    (hψ0 : ∀ n x, 0 ≤ ψ n x) (hψ1 : ∀ n, ∫ x, ψ n x = 1)
    (hψs : ∀ n, Function.support (ψ n) ⊆ Metric.ball 0 (1 / ((n : ℝ) + 1))) :
    (∀ n R : ℕ, ∫⁻ y in Metric.ball (0 : Rd d) R,
      ‖gradient (fun x => ∫ z, F z * ψ n (x - z)) y - G y‖ₑ ^ 2 < ∞) ∧
    ∀ R : ℕ, Tendsto (fun n => ∫⁻ y in Metric.ball (0 : Rd d) R,
      ‖gradient (fun x => ∫ z, F z * ψ n (x - z)) y - G y‖ₑ ^ 2) atTop (𝓝 0) := by
  have hψs1 : ∀ n, Function.support (ψ n) ⊆ Metric.ball 0 1 := fun n =>
    (hψs n).trans (Metric.ball_subset_ball (by
      rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]))
  set Gi : Fin d → Rd d → ℝ := fun i z => Rd.coord i (G z)
  have hGl : ∀ i, LocallyIntegrable (Gi i) := fun i => (hG i).2.1
  set f : ℕ → Fin d → Rd d → ℝ := fun R i =>
    (Metric.closedBall (0 : Rd d) ((R : ℝ) + 1)).indicator (Gi i)
  have hf2 : ∀ R i, MemLp (f R i) 2 volume := fun R i =>
    memLp_indicator_coord_of_memWLoc hFloc hG i _
  set D : ℕ → ℕ → Fin d → Rd d → ℝ := fun n R i x =>
    (∫ y, ψ n (x - y) • f R i y) - f R i x
  -- on the ball, the coordinates of `∇(ψ_n ⋆ F) - G` are `D`
  have hcoord : ∀ n (R : ℕ) i, ∀ y ∈ Metric.ball (0 : Rd d) R,
      Rd.coord i (gradient (fun x => ∫ z, F z * ψ n (x - z)) y - G y) = D n R i y := by
    intro n R i y hy
    rw [(theorem_2_1_first.contDiff_convolution hG (hψ n) (hψc n)).2 y]
    have hyR : y ∈ Metric.closedBall (0 : Rd d) ((R : ℝ) + 1) := by
      rw [Metric.mem_ball, dist_zero_right] at hy
      rw [Metric.mem_closedBall, dist_zero_right]; linarith
    simp only [D, f, Set.indicator_of_mem hyR]
    rw [Rd.coord, inner_sub_left, ← Rd.coord, ← Rd.coord, proposition_5_3.coord_sum_smul_basisVec,
      mollify_eq_indicator_of_mem_ball (hψs1 n) hy]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp only [smul_eq_mul, mul_comm]
    rfl
  have hmeasG : ∀ n i, AEMeasurable (fun y =>
      ‖Rd.coord i (gradient (fun x => ∫ z, F z * ψ n (x - z)) y - G y)‖ₑ ^ 2) volume := by
    intro n i
    have hc : Continuous fun y => ∫ z, Gi i z * ψ n (y - z) :=
      continuous_mollify (hGl i) (hψ n).continuous (hψc n)
    have heq : (fun y => Rd.coord i (gradient (fun x => ∫ z, F z * ψ n (x - z)) y - G y)) =
        fun y => (∫ z, Gi i z * ψ n (y - z)) - Gi i y := by
      funext y
      rw [(theorem_2_1_first.contDiff_convolution hG (hψ n) (hψc n)).2 y, Rd.coord,
        inner_sub_left, ← Rd.coord, ← Rd.coord, proposition_5_3.coord_sum_smul_basisVec]
    refine (AEMeasurable.enorm ?_).pow_const 2
    rw [heq]
    exact (hc.aestronglyMeasurable.sub (hGl i).aestronglyMeasurable).aemeasurable
  have hsplit : ∀ n (R : ℕ), ∫⁻ y in Metric.ball (0 : Rd d) R,
      ‖gradient (fun x => ∫ z, F z * ψ n (x - z)) y - G y‖ₑ ^ 2 ≤
        ∑ i, eLpNorm (D n R i) 2 volume ^ 2 := by
    intro n R
    simp_rw [enorm_sq_eq_sum_coord]
    rw [lintegral_finsetSum' _ fun i _ => (hmeasG n i).restrict]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [setLIntegral_congr_fun measurableSet_ball fun y hy => by rw [hcoord n R i y hy]]
    have hc : Continuous fun x => ∫ y, ψ n (x - y) • f R i y := by
      have := continuous_mollify ((hf2 R i).locallyIntegrable one_le_two) (hψ n).continuous (hψc n)
      refine this.congr fun x => ?_
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      simp only [smul_eq_mul, mul_comm]
    have hDm : AEStronglyMeasurable (D n R i) volume :=
      hc.aestronglyMeasurable.sub (hf2 R i).aestronglyMeasurable
    exact setLIntegral_ball_sq_le_eLpNorm hDm R
  have hD2 : ∀ (R : ℕ) i, MemLp (f R i) (ENNReal.ofReal 2) volume := fun R i => by
    simpa using hf2 R i
  refine ⟨fun n R => (hsplit n R).trans_lt ?_, fun R => ?_⟩
  · refine ENNReal.sum_lt_top.2 fun i _ => ENNReal.pow_lt_top ?_
    exact eLpNorm_mollify_sub_lt_top (hf2 R i) (hψ n).continuous (hψ0 n) (hψ1 n) (hψs n)
  · have hlim : Tendsto (fun n => ∑ i, eLpNorm (D n R i) 2 volume ^ 2) atTop (𝓝 0) := by
      have : ∀ i, Tendsto (fun n => eLpNorm (D n R i) 2 volume ^ 2) atTop (𝓝 0) := fun i => by
        have h := theorem_5_2.tendsto_eLpNorm_mollify_sub (by norm_num : (1 : ℝ) ≤ 2) (hD2 R i)
          (fun n => (hψ n).continuous) hψ0 hψ1 hψs
        rw [show ENNReal.ofReal 2 = 2 by simp] at h
        have := (ENNReal.continuous_pow 2).continuousAt.tendsto.comp h
        simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at this
        exact this
      simpa using tendsto_finsetSum Finset.univ fun i _ => this i
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun n => zero_le) fun n => hsplit n R


/-- **Subgoal** (P53.E, Theorem 5.2's construction with gradient convergence): the deterministic
sequence `F_m = ψ_{φ(m)+N} ⋆ F` of Theorem 5.2's proof satisfies Theorem 5.2's conclusions and,
when `F ∈ W^{1,2}_loc`, also `∇F_m → ∇F` in `L²_loc` (it is a subsequence of the mollifications). -/
theorem theorem_5_2_deterministic_grad {π : ℕ → Partition T}
    (hT : 0 < T) (h1 : BalancedPartitions π) (h2 : GeometricMeshDecay π) {p : ℝ} (hp : 1 < p)
    {F : Rd d → ℝ} (hF : MemW2Plus p F) (hF1 : MemW 2 1 F) (hFloc : MemWLoc 1 2 F)
    {G : Rd d → Rd d} (hG : IsWeakGradient F G)
    (hFrep : ∀ x, IsLebesguePoint F x → F x = preciseRepresentative F x) :
    ∃ H : Rd d → (Rd d →L[ℝ] Rd d), IsWeakHessian F H ∧ ∃ Fm : ℕ → Rd d → ℝ,
      (∀ m, 1 ≤ m → ContDiffBounded 2 (Fm m) ∧ MemW 2 1 (Fm m)) ∧
      (∀ m R : ℕ, ∫⁻ y in Metric.ball (0 : Rd d) R, ‖gradient (Fm m) y - G y‖ₑ ^ 2 < ∞) ∧
      (∀ R : ℕ, Tendsto (fun m => ∫⁻ y in Metric.ball (0 : Rd d) R,
        ‖gradient (Fm m) y - G y‖ₑ ^ 2) atTop (𝓝 0)) ∧
      ∃ E : Set (Rd d), IsBrownianPolar d T E ∧ ∀ x₀ ∉ E,
        ∀ᵐ ω ∂(CanonicalWienerSpace.P (T := T) x₀),
          (∀ t ∈ Icc 0 T, Tendsto (fun m => Fm m (CanonicalWienerSpace.path ω t)) atTop
            (𝓝 (F (CanonicalWienerSpace.path ω t)))) ∧
          Tendsto (fun m => occupationSeminorm π (CanonicalWienerSpace.path ω)
            (fun x => smoothHessian (Fm m) x - H x)) atTop (𝓝 0) := by
  open theorem_5_2 in (
  -- Theorem 5.2's construction (`theorem_5_2_deterministic`), keeping `F_m = ψ_{φ(m)+N} ⋆ F`
  obtain ⟨s, hs, hFs⟩ := hF
  obtain ⟨H, hH⟩ := exists_isWeakHessian hF1
  obtain ⟨ψ, hψ, hψc, hψ0, hψ1, hψs, hψb⟩ := exists_mollifier d
  set Fn : ℕ → Rd d → ℝ := fun n x => ∫ y, F y * ψ n (x - y) with hFn
  have hmem : ∀ n, ContDiffBounded 2 (Fn n) ∧ MemW 2 1 (Fn n) := fun n =>
    mollify_mem hF1 (hψ n) (hψc n)
  obtain ⟨hA, hGh⟩ := tendsto_mollify_hessian hs.1 hp hFs hH hψ hψ0 hψ1 hψs
  obtain ⟨N, hN⟩ := exists_index_memLp_gagliardo hA hGh
  set v : ℕ → Rd d → ℝ := fun m x => ‖smoothHessian (Fn (m + N)) x - H x‖ with hv
  have hvp : ∀ m, MemLp (v m) (ENNReal.ofReal p) := fun m => (hN (m + N) (by omega)).1
  have hvs : ∀ m, ∫⁻ x, ∫⁻ y, ‖v m x - v m y‖ₑ ^ p / edist x y ^ (s * p + d) < ⊤ := fun m =>
    (hN (m + N) (by omega)).2
  have hvint : ∀ m, Integrable (v m) := fun m =>
    integrable_norm_hessian_sub hF1 hH (hmem _).1 (hmem _).2
  have hvlim : Tendsto (fun m => eLpNorm (v m) (ENNReal.ofReal p) volume) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      ((tendsto_add_atTop_iff_nat N).2 hA) (fun _ => zero_le) fun m => ?_
    exact eLpNorm_mono_enorm (hvp m).aestronglyMeasurable fun x => by
      simp only [v, enorm_norm]; exact le_rfl
  have hhyp := fun m => lemma_B_2_hyps_maximal hs.1 hp (hvp m) (hvs m)
  obtain ⟨E2, hE2, φ, hφ, -, hB2⟩ := lemma_B_2 hT h1 h2
    (h := fun m x => (localMaximalFunction 1 (v m) x).toReal ^ p)
    (fun m _ => (hhyp m).1) (fun m _ => (hhyp m).2.1) (fun m _ => (hhyp m).2.2.1)
    (tendsto_eLpNorm_maximal_rpow hp hvlim) (fun m _ => (hhyp m).2.2.2)
  obtain ⟨E1, hE1, hpot⟩ := exists_polar_forall_potential_lt_top T hvint
  have hφN : StrictMono fun m => φ m + N := fun a b hab => Nat.add_lt_add_right (hφ hab) N
  -- `∇F_m → ∇F` in `L²_loc` along the subsequence of the mollifications
  obtain ⟨hgf, hgl⟩ := tendsto_gradient_mollify_L2loc hFloc hG hψ hψc hψ0 hψ1 hψs
  refine ⟨H, hH, fun m => Fn (φ m + N), fun m _ => hmem _, fun m R => hgf _ R,
    fun R => (hgl R).comp hφN.tendsto_atTop, ({x | ¬ IsLebesguePoint F x} ∪ E2) ∪ E1,
    isBrownianPolar_union (isBrownianPolar_union
    (isBrownianPolar_nonLebesgue hT hp ⟨s, hs, hFs⟩) hE2) hE1, fun x₀ hx₀ => ?_⟩
  have hx₂ : x₀ ∉ E2 := fun h => hx₀ (Or.inl (Or.inr h))
  have hx₁ : x₀ ∉ E1 := fun h => hx₀ (Or.inr h)
  have hpq : p.HolderConjugate (Real.conjExponent p) := Real.HolderConjugate.conjExponent hp
  have hFl : LocallyIntegrable F := (memLp_one_iff_integrable.1 hF1.1).locallyIntegrable
  have hnull := volume_iUnion_maximal_eq_top hp (u := fun k => v (φ k)) fun k => hvp _
  filter_upwards [ae_tendsto_mollify_path hT.le hFl hFrep hψ0 hψ1 hψs hψb
      (isBrownianPolar_union (isBrownianPolar_union
        (isBrownianPolar_nonLebesgue hT hp ⟨s, hs, hFs⟩) hE2) hE1)
      (fun x hx => Or.inl (Or.inl hx)) hx₀ hφN,
    hB2 x₀ hx₂, bounded_normalizedQuadraticDensity (h2.summable_mesh hT) hpq.symm.lt x₀, ae_path_zero hT.le x₀,
    ae_forall_partition_not_mem hnull π x₀] with ω hconv hlim hρ h0 hfin
  refine ⟨hconv, ?_⟩
  have heq : ∀ m, occupationSeminorm π (CanonicalWienerSpace.path ω)
      (fun x => smoothHessian (Fn (φ m + N)) x - H x) =
      occupationSeminorm π (CanonicalWienerSpace.path ω) (v (φ m)) := fun m =>
    occupationSeminorm_norm _ _ _
  refine Tendsto.congr (fun m => (heq m).symm) ?_
  refine tendsto_occupationSeminorm_of_maximal hpq π _ (continuousOn_path ω)
    (vanishes_path hT h2 ω) hρ (u := fun k => v (φ k)) (fun k => (hvint _).locallyIntegrable)
    (fun k n j hj hc => hfin n j hj (mem_iUnion.2 ⟨k, hc⟩)) (fun k => ?_) hlim
  rw [h0]
  exact tendsto_lintegral_closedBall_kernel (hpot x₀ hx₁ (φ k)) (vanishes_path hT h2 ω))


/-- **Subgoal** (P53.E, "Passing to this subsequence does not affect the two conclusions obtained
from Theorem 5.2"): along a strictly increasing `φ`, `F_{φ(m)}` still converges along the path and
in the occupation seminorm, and `φ(m) ≥ 1` for `m ≥ 1`. -/
theorem theorem52_subseq {π : ℕ → Partition T} {F : Rd d → ℝ}
    {H : Rd d → (Rd d →L[ℝ] Rd d)} {Fm : ℕ → Rd d → ℝ} {φ : ℕ → ℕ} (hφ : StrictMono φ)
    {ω : ℝ → Rd d}
    (h1 : ∀ t ∈ Icc 0 T, Tendsto (fun m => Fm m (ω t)) atTop (𝓝 (F (ω t))))
    (h2 : Tendsto (fun m => occupationSeminorm π ω (fun x => smoothHessian (Fm m) x - H x))
      atTop (𝓝 0)) :
    (∀ m, 1 ≤ m → 1 ≤ φ m) ∧
    (∀ t ∈ Icc 0 T, Tendsto (fun m => Fm (φ m) (ω t)) atTop (𝓝 (F (ω t)))) ∧
    Tendsto (fun m => occupationSeminorm π ω (fun x => smoothHessian (Fm (φ m)) x - H x))
      atTop (𝓝 0) := by
  exact ⟨fun m hm => hm.trans (hφ.id_le m), fun t ht => (h1 t ht).comp hφ.tendsto_atTop,
    h2.comp hφ.tendsto_atTop⟩


/-- **Subgoal** (P53.E, `∇F_m` is globally Lipschitz with constant `‖∇²F_m‖_∞` for
`F_m ∈ C²_b`). -/
theorem lipschitz_gradient_of_contDiffBounded {f : Rd d → ℝ} (hf : ContDiffBounded 2 f) :
    ∃ K : ℝ≥0, LipschitzWith K (gradient f) := by
  obtain ⟨hg1, hgb⟩ := follmer_ito_formula.contDiffBounded_gradient hf
  obtain ⟨C, hC⟩ := hgb 1 le_rfl
  refine ⟨C.toNNReal, lipschitzWith_of_nnnorm_fderiv_le
    (hg1.differentiable (by norm_num)) fun x => ?_⟩
  rw [← NNReal.coe_le_coe, coe_nnnorm, Real.coe_toNNReal', ← norm_iteratedFDeriv_one]
  exact (hC x).trans (le_max_left _ _)

/-- **Subgoal** (P53.E, `E ∫_0^{T∧τ_R} |∇F(B(s))|² ds < ∞`): from the potential bound
(`lintegral_stopped_le_potential`, `d ≥ 1`; trivial for `d = 0`) and
`∫_{B_R} |∇F|² ν(|x - x₀|) dx < ∞` for `x₀ ∉ E_R^2`. -/
theorem lintegral_stopped_sq_lt_top (x₀ : Rd d) {G : Rd d → Rd d} (hGm : Measurable G) (R : ℕ)
    (hpot : ∫⁻ x, (Metric.ball (0 : Rd d) R).indicator (fun y => ‖G y‖ₑ ^ 2) x *
      ENNReal.ofReal (potentialProfile d ‖x - x₀‖) < ∞) :
    ∫⁻ ω, (∫⁻ u in Ioc 0 T,
      ‖stoppedIntegrand (fun u ω => G (CanonicalWienerSpace.path ω u)) R u ω‖ₑ ^ 2)
        ∂CanonicalWienerSpace.P (T := T) x₀ < ∞ := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have h0 : ∀ v : Rd 0, ‖v‖ₑ = 0 := fun v => by rw [Subsingleton.elim v 0, enorm_zero]
    simp [h0]
  obtain ⟨C, hC⟩ := lintegral_stopped_le_potential (T := T) hd x₀ R
  have hfm : Measurable fun y => ‖G y‖ₑ ^ 2 := hGm.enorm.pow_const 2
  have hpt : ∀ u (ω : CanonicalWienerSpace d T),
      ‖stoppedIntegrand (fun u ω => G (CanonicalWienerSpace.path ω u)) R u ω‖ₑ ^ 2
      = if ENNReal.ofReal u ≤ CanonicalWienerSpace.exitTime R ω
        then ‖G (CanonicalWienerSpace.path ω u)‖ₑ ^ 2 else 0 := fun u ω => by
    simp only [stoppedIntegrand]; split_ifs <;> simp
  simp_rw [hpt]
  refine (hC _ hfm).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top ?_)
  rw [← lintegral_indicator measurableSet_ball]
  refine lt_of_le_of_lt (le_of_eq (lintegral_congr fun x => ?_)) hpot
  by_cases hx : x ∈ Metric.ball (0 : Rd d) R <;> simp [hx]


/-- **Subgoal** (P53.E, `∑_m E ∫_0^{T∧τ_R} |∇F_m(B) - ∇F(B)|² ds < ∞`): Tonelli and the potential
bound with `H_R` and `x₀ ∉ E_R^1`. -/
theorem tsum_lintegral_stopped_sub_lt_top (x₀ : Rd d) (g : ℕ → Rd d → Rd d) (G : Rd d → Rd d)
    (hg : ∀ m, Measurable (g m)) (hG : Measurable G) (R : ℕ)
    (hpot : ∫⁻ x, (Metric.ball (0 : Rd d) R).indicator (fun y => ∑' m, ‖g m y - G y‖ₑ ^ 2) x *
      ENNReal.ofReal (potentialProfile d ‖x - x₀‖) < ∞) :
    ∑' m, ∫⁻ ω, (∫⁻ u in Ioc 0 T, ‖stoppedIntegrand (fun u ω =>
      g m (CanonicalWienerSpace.path ω u) - G (CanonicalWienerSpace.path ω u)) R u ω‖ₑ ^ 2)
        ∂CanonicalWienerSpace.P (T := T) x₀ < ∞ := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have h0 : ∀ v : Rd 0, ‖v‖ₑ = 0 := fun v => by rw [Subsingleton.elim v 0, enorm_zero]
    simp [h0]
  obtain ⟨C, hC⟩ := lintegral_stopped_le_potential (T := T) hd x₀ R
  have hfm : Measurable fun y => ∑' m, ‖g m y - G y‖ₑ ^ 2 :=
    Measurable.tsum fun m => ((hg m).sub hG).enorm.pow_const 2
  have hpt : ∀ m u (ω : CanonicalWienerSpace d T), ‖stoppedIntegrand (fun u ω =>
      g m (CanonicalWienerSpace.path ω u) - G (CanonicalWienerSpace.path ω u)) R u ω‖ₑ ^ 2
      = if ENNReal.ofReal u ≤ CanonicalWienerSpace.exitTime R ω
        then ‖g m (CanonicalWienerSpace.path ω u) - G (CanonicalWienerSpace.path ω u)‖ₑ ^ 2
        else 0 := fun m u ω => by
    simp only [stoppedIntegrand]; split_ifs <;> simp
  simp_rw [hpt]
  calc ∑' m, ∫⁻ ω, (∫⁻ u in Ioc 0 T, if ENNReal.ofReal u ≤ CanonicalWienerSpace.exitTime R ω
        then ‖g m (CanonicalWienerSpace.path ω u) - G (CanonicalWienerSpace.path ω u)‖ₑ ^ 2
        else 0) ∂CanonicalWienerSpace.P (T := T) x₀
      ≤ ∫⁻ ω, ∑' m, (∫⁻ u in Ioc 0 T, if ENNReal.ofReal u ≤ CanonicalWienerSpace.exitTime R ω
        then ‖g m (CanonicalWienerSpace.path ω u) - G (CanonicalWienerSpace.path ω u)‖ₑ ^ 2
        else 0) ∂CanonicalWienerSpace.P (T := T) x₀ :=
        lemma_B_2.tsum_lintegral_le_lintegral_tsum _ _
    _ ≤ ∫⁻ ω, (∫⁻ u in Ioc 0 T, if ENNReal.ofReal u ≤ CanonicalWienerSpace.exitTime R ω
        then ∑' m, ‖g m (CanonicalWienerSpace.path ω u) - G (CanonicalWienerSpace.path ω u)‖ₑ ^ 2
        else 0) ∂CanonicalWienerSpace.P (T := T) x₀ := by
        refine lintegral_mono fun ω => ?_
        refine (lemma_B_2.tsum_lintegral_le_lintegral_tsum _ _).trans (le_of_eq ?_)
        refine lintegral_congr fun u => ?_
        split_ifs <;> simp
    _ < ∞ := by
        refine (hC _ hfm).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top ?_)
        rw [← lintegral_indicator measurableSet_ball]
        refine lt_of_le_of_lt (le_of_eq (lintegral_congr fun x => ?_)) hpot
        by_cases hx : x ∈ Metric.ball (0 : Rd d) R <;> simp [hx]


/-- **Subgoal** (P53.E, Brownian paths have quadratic variation along `π`): under Assumption 2,
almost every path has `[B^i]_π(t) = t` and `[B^i + B^j]_π(t) = |e_i + e_j|² t` (directions `e_i`
and `e_i + e_j`; `Rd.coord i y = ⟨y, e_i⟩`). -/
theorem ae_hasQuadraticVariation_path (hT : 0 < T) {π : ℕ → Partition T}
    (h2 : GeometricMeshDecay π) (x : Rd d) :
    ∀ᵐ ω ∂CanonicalWienerSpace.P (T := T) x,
      Nonempty (HasQuadraticVariation π (CanonicalWienerSpace.path ω)) := by
  have hπ := h2.summable_mesh hT
  have hc := ae_all_iff.2 fun i : Fin d =>
    appendix_B.ae_tendsto_discreteQV_inner hT hπ x (Rd.basisVec i)
  have hp := ae_all_iff.2 fun i : Fin d => ae_all_iff.2 fun j : Fin d =>
    appendix_B.ae_tendsto_discreteQV_inner hT hπ x (Rd.basisVec i + Rd.basisVec j)
  filter_upwards [hc, hp] with ω hωc hωp
  have hmk : ∀ (c : ℝ), 0 ≤ c → ∀ (y : ℝ → ℝ),
      (∀ t ∈ Icc 0 T, Tendsto (fun n => discreteQuadraticVariation (π n) y t) atTop
        (𝓝 (c * t))) → HasScalarQuadraticVariation π y := fun c hc y hy =>
    { qv := fun t => c * t
      tendsto := hy
      continuousOn := (continuous_const.mul continuous_id).continuousOn
      monotoneOn := fun a _ b _ hab => mul_le_mul_of_nonneg_left hab hc }
  refine ⟨{ coord := fun i => hmk _ (sq_nonneg _) _ (hωc i)
            pair := fun i j => hmk (‖Rd.basisVec i + Rd.basisVec j‖ ^ 2) (sq_nonneg _) _
              fun t ht => by simpa only [Rd.coord, inner_add_right] using hωp i j t ht }⟩


/-- **Subgoal** (P53.E, `J_m → J` uniformly): with `D_m^R := ∫_0^{·∧τ_R} (g_m(B) - G(B)) dB`
(existing by the `L²` theory), `sup_t |D_m^R| → 0` a.s. for each `R`, `D_m^R = J_m - J` when
`τ_R = ∞`, and every path has `τ_R = ∞` for some `R`. -/
theorem ae_tendsto_sup_J (x₀ : Rd d) (g : ℕ → Rd d → Rd d) (G : Rd d → Rd d)
    (hg : ∀ m, Measurable (g m)) (hG : Measurable G)
    (Jm : ℕ → ℝ → CanonicalWienerSpace d T → ℝ) (J : ℝ → CanonicalWienerSpace d T → ℝ)
    (hJm : ∀ m, ∀ t ∈ Icc 0 T,
      IsL2ItoIntegral x₀ (fun u ω => g m (CanonicalWienerSpace.path ω u)) t (Jm m t))
    (hJmc : ∀ m, ∀ᵐ ω ∂CanonicalWienerSpace.P (T := T) x₀,
      ContinuousOn (fun t => Jm m t ω) (Icc 0 T))
    (hJ : IsLocalItoIntegral x₀ (fun u ω => G (CanonicalWienerSpace.path ω u)) J)
    (hsum : ∀ R : ℕ, 1 ≤ R → ∑' m, ∫⁻ ω, (∫⁻ u in Ioc 0 T, ‖stoppedIntegrand (fun u ω =>
      g m (CanonicalWienerSpace.path ω u) - G (CanonicalWienerSpace.path ω u)) R u ω‖ₑ ^ 2)
        ∂CanonicalWienerSpace.P (T := T) x₀ < ∞) :
    ∀ᵐ ω ∂CanonicalWienerSpace.P (T := T) x₀,
      Tendsto (fun m => ⨆ t ∈ Icc 0 T, ‖Jm m t ω - J t ω‖ₑ) atTop (𝓝 0) := by
  -- the stopped differences `D_m^R(t) = ∫_0^{t ∧ τ_R} (g_m(B) - G(B)) dB`, continuous versions
  have hex : ∀ R m : ℕ, ∃ D : ℝ → CanonicalWienerSpace d T → ℝ, 1 ≤ R →
      (∀ t ∈ Icc 0 T, IsL2ItoIntegral x₀ (stoppedIntegrand (fun u ω =>
        g m (CanonicalWienerSpace.path ω u) - G (CanonicalWienerSpace.path ω u)) R) t (D t)) ∧
      ∀ᵐ ω ∂CanonicalWienerSpace.P (T := T) x₀, ContinuousOn (fun t => D t ω) (Icc 0 T) := by
    intro R m
    by_cases hR : 1 ≤ R
    · obtain ⟨D, h1, h2⟩ := itoL2.exists_continuous_isL2ItoIntegral x₀
        (isProgressive_stoppedIntegrand ((hg m).sub hG) R)
        (lt_of_le_of_lt (ENNReal.le_tsum (f := fun m => ∫⁻ ω, (∫⁻ u in Ioc 0 T,
          ‖stoppedIntegrand (fun u ω => g m (CanonicalWienerSpace.path ω u) -
            G (CanonicalWienerSpace.path ω u)) R u ω‖ₑ ^ 2)
              ∂CanonicalWienerSpace.P (T := T) x₀) m) (hsum R hR))
      exact ⟨D, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨fun _ _ => 0, fun h => absurd h hR⟩
  choose D hD using hex
  have h1 : ∀ᵐ ω ∂CanonicalWienerSpace.P (T := T) x₀, ∀ R : ℕ, 1 ≤ R →
      Tendsto (fun m => ⨆ t ∈ Icc 0 T, ‖D R m t ω‖ₑ) atTop (𝓝 0) := by
    refine ae_all_iff.2 fun R => ?_
    by_cases hR : 1 ≤ R
    · exact (ae_tendsto_sup_stopped x₀ R g G (D R) (fun m => (hD R m hR).1)
        (fun m => (hD R m hR).2) (hsum R hR)).mono fun ω h _ => h
    · exact Eventually.of_forall fun ω h => absurd h hR
  have h2 : ∀ᵐ ω ∂CanonicalWienerSpace.P (T := T) x₀, ∀ R m : ℕ, 1 ≤ R →
      CanonicalWienerSpace.exitTime R ω = ⊤ → ∀ t ∈ Icc 0 T, D R m t ω = Jm m t ω - J t ω := by
    refine ae_all_iff.2 fun R => ae_all_iff.2 fun m => ?_
    by_cases hR : 1 ≤ R
    · exact (ae_stopped_eq_sub x₀ hR (g m) G (D R m) (Jm m) J (hD R m hR).1 (hD R m hR).2
        (hJm m) (hJmc m) hJ).mono fun ω h _ => h
    · exact Eventually.of_forall fun ω h => absurd h hR
  filter_upwards [h1, h2] with ω h1 h2
  obtain ⟨R, hR, hτ⟩ := exists_exitTime_eq_top ω
  refine (h1 R hR).congr fun m => ?_
  exact iSup_congr fun t => iSup_congr fun ht => by rw [h2 R m hR hτ t ht]


/-- **Subgoal** (P53.E, Theorem 5.1 identifies the limit): if the Föllmer integrals of `∇F_m`
converge to `J(t)`, the weak pathwise integral of Theorem 5.1 is `J(t)` (uniqueness of limits in
`theorem_5_1_tendsto`). -/
theorem weakPathwiseIntegral_eq_limit {π : ℕ → Partition T} {ω : ℝ → Rd d}
    (hω : ContinuousOn ω (Icc 0 T)) (hQV : HasQuadraticVariation π ω)
    (hosc : pathOscillation.Vanishes ω π) {F : Rd d → ℝ} (hF : MemW 2 1 F)
    {H : Rd d → (Rd d →L[ℝ] Rd d)} (hH : IsWeakHessian F H)
    (A : ApproximatingSequence π ω F H) {J : ℝ → ℝ}
    (hJ : ∀ t ∈ Icc 0 T,
      Tendsto (fun m => follmerIntegral π (gradient (A.seq m)) ω t) atTop (𝓝 (J t))) :
    ∀ t ∈ Icc 0 T, weakPathwiseIntegral A t = J t := by
  intro t ht
  unfold weakPathwiseIntegral
  exact (hJ t ht).limUnder_eq


/-- **Subgoal** (P53.E, assembly of Proposition 5.3): `E = E_0 ∪ E_1`; for `x₀ ∉ E`, `J` is the
local Itô integral of `∇F(B)`, `J_m → J` uniformly, the Föllmer integrals of `∇F_m` are `J_m`,
so Theorem 5.1 gives `∫ ∇F(B) d^π B = J` and the Itô formula. Same statement as
`proposition_5_3`. -/
theorem proposition_5_3_proof {π : ℕ → Partition T} (hT : 0 < T)
    (h1 : BalancedPartitions π) (h2 : GeometricMeshDecay π) {p : ℝ} (hp : 1 < p)
    {F : Rd d → ℝ} (hF : MemW2Plus p F) (hF1 : MemW 2 1 F) (hFloc : MemWLoc 1 2 F)
    {G : Rd d → Rd d} (hG : IsWeakGradient F G) (hGm : Measurable G)
    (hFrep : ∀ x, IsLebesguePoint F x → F x = preciseRepresentative F x) :
    ∃ H : Rd d → (Rd d →L[ℝ] Rd d), IsWeakHessian F H ∧ ∃ Fm : ℕ → Rd d → ℝ,
      (∀ m, 1 ≤ m → ContDiffBounded 2 (Fm m) ∧ MemW 2 1 (Fm m)) ∧
      ∃ E : Set (Rd d), IsBrownianPolar d T E ∧ ∀ x₀ ∉ E,
        ∃ J : ℝ → CanonicalWienerSpace d T → ℝ,
          IsLocalItoIntegral x₀ (fun u ω => G (CanonicalWienerSpace.path ω u)) J ∧
          ∀ᵐ ω ∂(CanonicalWienerSpace.P (T := T) x₀),
            ∃ A : ApproximatingSequence π (CanonicalWienerSpace.path ω) F H, A.seq = Fm ∧
              ∀ t ∈ Icc 0 T, weakPathwiseIntegral A t = J t ω ∧
                F (CanonicalWienerSpace.path ω t) - F (CanonicalWienerSpace.path ω 0) =
                  J t ω + 1 / 2 * weakCovariation A t := by
  -- Theorem 5.2's deterministic sequence `F_m`, with `∇F_m → ∇F` in `L²_loc`
  obtain ⟨H, hH, F0, hF0, hfin, hL2, E0, hE0, hdet⟩ :=
    theorem_5_2_deterministic_grad hT h1 h2 hp hF hF1 hFloc hG hFrep
  -- a subsequence with `∑_m ‖∇F_m - ∇F‖²_{L²(B_R)} < ∞`, indexed from `φ(1)` so all `F_m ∈ C²_b`
  obtain ⟨φ0, hφ0, hsum0⟩ := exists_subseq_summable_L2_ball (fun m => gradient (F0 m)) G hfin hL2
  set φ : ℕ → ℕ := fun m => φ0 (m + 1) with hφdef
  have hφ : StrictMono φ := fun a b hab => hφ0 (Nat.succ_lt_succ hab)
  set Fm : ℕ → Rd d → ℝ := fun m => F0 (φ m) with hFmdef
  have hFm : ∀ m, ContDiffBounded 2 (Fm m) ∧ MemW 2 1 (Fm m) := fun m =>
    hF0 _ (le_trans (Nat.succ_le_succ (Nat.zero_le m)) (hφ0.id_le (m + 1)))
  set g : ℕ → Rd d → Rd d := fun m => gradient (Fm m) with hgdef
  choose K hK using fun m => lipschitz_gradient_of_contDiffBounded (hFm m).1
  have hg : ∀ m, Measurable (g m) := fun m => (hK m).continuous.measurable
  have hsum : ∀ R : ℕ, 1 ≤ R →
      ∑' m, ∫⁻ y in Metric.ball (0 : Rd d) R, ‖g m y - G y‖ₑ ^ 2 < ∞ := fun R hR =>
    lt_of_le_of_lt (ENNReal.tsum_comp_le_tsum_of_injective Nat.succ_injective
      (fun m => ∫⁻ y in Metric.ball (0 : Rd d) R, ‖gradient (F0 (φ0 m)) y - G y‖ₑ ^ 2))
      (hsum0 R hR)
  -- `H_R`, `G_R` and the polar set `E_1` (Lemma B.1)
  have hHRm : ∀ R : ℕ, Measurable ((Metric.ball (0 : Rd d) R).indicator
      (fun y => ∑' m, ‖g m y - G y‖ₑ ^ 2)) := fun R =>
    (Measurable.tsum fun m => ((hg m).sub hGm).enorm.pow_const 2).indicator measurableSet_ball
  have hGRm : ∀ R : ℕ, Measurable ((Metric.ball (0 : Rd d) R).indicator
      (fun y => ‖G y‖ₑ ^ 2)) := fun R => (hGm.enorm.pow_const 2).indicator measurableSet_ball
  obtain ⟨E1, hE1, hpot⟩ := exists_polar_E1 (T := T)
    (fun R => (Metric.ball (0 : Rd d) R).indicator (fun y => ∑' m, ‖g m y - G y‖ₑ ^ 2))
    (fun R => (Metric.ball (0 : Rd d) R).indicator (fun y => ‖G y‖ₑ ^ 2)) hHRm hGRm
    (fun R hR => by
      rw [lintegral_indicator measurableSet_ball]
      exact lintegral_HR_lt_top g G hg hGm R (hsum R hR))
    (fun R _ => by
      rw [lintegral_indicator measurableSet_ball]
      exact lintegral_GR_lt_top hFloc hG R)
  refine ⟨H, hH, Fm, fun m _ => hFm m, E0 ∪ E1, theorem_5_2.isBrownianPolar_union hE0 hE1,
    fun x₀ hx₀ => ?_⟩
  have hx0 : x₀ ∉ E0 := fun h => hx₀ (Or.inl h)
  have hx1 : x₀ ∉ E1 := fun h => hx₀ (Or.inr h)
  -- the local Itô integral `J` of `∇F(B)` and the `L²` integrals `J_m` of `∇F_m(B)`
  obtain ⟨J, hJ⟩ := exists_isLocalItoIntegral (T := T) x₀ hGm fun R hR =>
    lintegral_stopped_sq_lt_top x₀ hGm R (hpot x₀ hx1 R hR).2
  have hsumS : ∀ R : ℕ, 1 ≤ R → ∑' m, ∫⁻ ω, (∫⁻ u in Ioc 0 T, ‖stoppedIntegrand (fun u ω =>
      g m (CanonicalWienerSpace.path ω u) - G (CanonicalWienerSpace.path ω u)) R u ω‖ₑ ^ 2)
        ∂CanonicalWienerSpace.P (T := T) x₀ < ∞ := fun R hR =>
    tsum_lintegral_stopped_sub_lt_top x₀ g G hg hGm R (hpot x₀ hx1 R hR).1
  choose Jm hJm hJmc using fun m => exists_isL2ItoIntegral_of_lipschitz (T := T) x₀ (hK m)
  refine ⟨J, hJ, ?_⟩
  filter_upwards [ae_tendsto_sup_J x₀ g G hg hGm Jm J hJm hJmc hJ hsumS,
    ae_follmerIntegral_eq (π := π) x₀ g Jm fun m =>
      ae_tendsto_sup_itoRiemannSum_sub hT h2 x₀ (hK m) (Jm m) (hJm m) (hJmc m),
    hdet x₀ hx0, ae_hasQuadraticVariation_path hT h2 x₀] with ω hJJ hfol hd hQV
  obtain ⟨-, hp1, hp2⟩ := theorem52_subseq hφ hd.1 hd.2
  let A : ApproximatingSequence π (CanonicalWienerSpace.path ω) F H :=
    ⟨Fm, fun m _ => (hFm m).1, fun m _ => (hFm m).2, hp1, hp2⟩
  have hlim : ∀ t ∈ Icc 0 T, Tendsto (fun m => follmerIntegral π (gradient (A.seq m))
      (CanonicalWienerSpace.path ω) t) atTop (𝓝 (J t ω)) := by
    intro t ht
    refine Tendsto.congr (fun m => (hfol m t ht).symm) ?_
    rw [tendsto_iff_edist_tendsto_0]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hJJ (fun _ => zero_le)
      fun m => ?_
    rw [edist_eq_enorm_sub]
    exact le_iSup₂ (f := fun t (_ : t ∈ Icc 0 T) => ‖Jm m t ω - J t ω‖ₑ) t ht
  have hQV' := hQV.some
  have hw := weakPathwiseIntegral_eq_limit (theorem_5_2.continuousOn_path ω) hQV'
    (theorem_5_2.vanishes_path hT h2 ω) hF1 hH A hlim
  refine ⟨A, rfl, fun t ht => ⟨hw t ht, ?_⟩⟩
  have hI := theorem_5_1.tendsto_integral (theorem_5_2.continuousOn_path ω) hQV'
    (theorem_5_2.vanishes_path hT h2 ω) hH A ht
  have := tendsto_nhds_unique hI (hlim t ht)
  linarith


end proposition_5_3

end WeakPathwiseIto
