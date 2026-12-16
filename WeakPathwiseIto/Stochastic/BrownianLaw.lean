/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache-2.0 license as described in file LICENSE.
-/
module

public import Mathlib
public import WeakPathwiseIto.Basic.Rd
public import WeakPathwiseIto.Basic.Partition
public import WeakPathwiseIto.Bessel.CanonicalWienerSpace
public import WeakPathwiseIto.Bessel.WienerLawExists

/-! # Law of Brownian increments and Brownian path facts (infrastructure)

Formerly the v2-only parts of `Appendix/NormalizedQuadraticDensity.lean` (Gaussian law of increments,
independence of increments over a partition, coordinates of `B`) and `Main/Theorem52PathSteps.lean`
(`B(0) = x₀`, continuity). Namespace `brownianIto` (was `lemma_A_1` / `theorem_5_2`). Used by
Appendix/BrownianQuadraticVariation, Appendix B, Corollary 5.3 and Proposition 5.5. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal RealInnerProductSpace

namespace WeakPathwiseIto

variable {T : ℝ} {d : ℕ}

namespace brownianIto

open ProbabilityTheory

/-- **Subgoal** (Lemma A.1 proof, step 2a: coordinates of `B`): on `[0, T]` the canonical
process of `ofCoords x W` is `x + ∑_i W^i(t) e_i`. -/
theorem B_ofCoords (x : Rd d) (W : Fin d → ℝ≥0 → ℝ) (hW : ∀ i, Continuous (W i)) {t : ℝ}
    (ht : t ∈ Icc 0 T) :
    CanonicalWienerSpace.B (T := T) t (CanonicalWienerSpace.ofCoords x W hW) =
      x + ∑ i, W i t.toNNReal • Rd.basisVec i := by
  simp [CanonicalWienerSpace.B, ht, CanonicalWienerSpace.ofCoords]

/-- **Subgoal** (Lemma A.1 proof, step 2b: from coordinates to `N(0, I_d)`): independent
standard normal coordinates `Y^1, …, Y^d` give `∑_i Y^i e_i ∼ N(0, I_d)`. -/
theorem hasLaw_sum_smul_basisVec {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω}
    [IsProbabilityMeasure Q] {Y : Fin d → Ω → ℝ} (hind : iIndepFun Y Q)
    (hlaw : ∀ i, HasLaw (Y i) (gaussianReal 0 1) Q) :
    HasLaw (fun ω => ∑ i, Y i ω • Rd.basisVec i) (stdGaussian (Rd d)) Q := by
  have h1 := hind.hasLaw_pi hlaw
  have h2 : HasLaw (fun v : Fin d → ℝ => ∑ i, v i • Rd.basisVec i) (stdGaussian (Rd d))
      (Measure.pi fun _ : Fin d => gaussianReal 0 1) := by
    refine ⟨(continuous_finsetSum _ fun i _ =>
      (continuous_apply i).smul continuous_const).measurable.aemeasurable, ?_⟩
    rw [stdGaussian_eq_map_pi_orthonormalBasis (EuclideanSpace.basisFun (Fin d) ℝ)]
    congr 1
    funext v
    simp [Rd.basisVec, EuclideanSpace.basisFun_apply]
  exact h2.comp h1

/-- **Subgoal** (Lemma A.1 proof, step 2c: `Z_i^n ∼ N(0, I_d)`): for `0 ≤ s < t ≤ T`,
`(t - s)^{-1/2} (B(t) - B(s)) ∼ N(0, I_d)` under `ℙ_x`. -/
theorem hasLaw_increment (x : Rd d) {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) (ht : t ≤ T) :
    HasLaw (fun ω => (t - s) ^ (-(1 / 2 : ℝ)) •
        (CanonicalWienerSpace.B t ω - CanonicalWienerSpace.B s ω))
      (stdGaussian (Rd d)) (CanonicalWienerSpace.P (T := T) x) := by
  obtain ⟨Ω', _, Q, W, hW, hQ, hB, hind, hP⟩ := CanonicalWienerSpace.isLaw_P (T := T) x
  set g : Ω' → CanonicalWienerSpace d T := fun ω' =>
    CanonicalWienerSpace.ofCoords x (fun i t => W i t ω') fun i => hW i ω' with hgdef
  have hg : AEMeasurable g Q := by
    refine CanonicalWienerSpace.aemeasurable_of_aemeasurable_eval fun r => ?_
    simp only [hgdef, CanonicalWienerSpace.ofCoords, ContinuousMap.coe_mk]
    exact aemeasurable_const.add (Finset.aemeasurable_fun_sum _ fun i _ =>
      ((hB i).toIsPreBrownianReal.aemeasurable _).smul_const _)
  have htI : t ∈ Icc 0 T := ⟨hs.trans hst.le, ht⟩
  have hsI : s ∈ Icc 0 T := ⟨hs, hst.le.trans ht⟩
  set c : ℝ := (t - s) ^ (-(1 / 2 : ℝ)) with hc
  have hBm : ∀ r ∈ Icc 0 T, Measurable (CanonicalWienerSpace.B (d := d) (T := T) r) := by
    intro r hr
    have : CanonicalWienerSpace.B (d := d) (T := T) r = fun ω => ω ⟨r, hr⟩ := by
      funext ω; simp [CanonicalWienerSpace.B, hr]
    rw [this]
    exact ContinuousMap.measurable_eval _
  have hF : Measurable fun ω : CanonicalWienerSpace d T =>
      c • (CanonicalWienerSpace.B t ω - CanonicalWienerSpace.B s ω) :=
    ((hBm t htI).sub (hBm s hsI)).const_smul c
  set Y : Fin d → Ω' → ℝ := fun i ω' => c * (W i t.toNNReal ω' - W i s.toNNReal ω') with hY
  have hcomp : (fun ω => c • (CanonicalWienerSpace.B t ω - CanonicalWienerSpace.B s ω)) ∘ g =
      fun ω' => ∑ i, Y i ω' • Rd.basisVec i := by
    funext ω'
    simp only [Function.comp, hgdef]
    rw [B_ofCoords _ _ _ htI, B_ofCoords _ _ _ hsI, add_sub_add_left_eq_sub,
      ← Finset.sum_sub_distrib, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← sub_smul, smul_smul]
  have hYind : iIndepFun Y Q :=
    hind.comp (fun _ (f : ℝ≥0 → ℝ) => c * (f t.toNNReal - f s.toNNReal))
      fun _ => measurable_const.mul ((measurable_pi_apply _).sub (measurable_pi_apply _))
  have hYlaw : ∀ i, HasLaw (Y i) (gaussianReal 0 1) Q := by
    intro i
    have h := gaussianReal_const_mul ((hB i).toIsPreBrownianReal.hasLaw_sub t.toNNReal s.toNNReal) c
    have hv : (NNReal.mk (c ^ 2) (sq_nonneg _)) * nndist (t.toNNReal : ℝ) (s.toNNReal : ℝ) = 1 := by
      ext
      simp only [NNReal.coe_mul, NNReal.coe_mk, coe_nndist, Real.dist_eq,
        Real.coe_toNNReal _ htI.1, Real.coe_toNNReal _ hs, NNReal.coe_one]
      rw [abs_of_pos (by linarith), hc, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
      norm_num
      rw [Real.rpow_neg_one]
      field_simp [show t - s ≠ 0 by linarith]
    rw [mul_zero] at h
    convert h using 2
    exact hv.symm
  have hlaw := hasLaw_sum_smul_basisVec hYind hYlaw
  rw [hP]
  refine ⟨hF.aemeasurable, ?_⟩
  rw [AEMeasurable.map_map_of_aemeasurable hF.aemeasurable hg, hcomp]
  exact hlaw.map_eq

/-- **Subgoal** (Lemma A.1 proof, step 2d-i: jointly Gaussian): for independent real Brownian
motions `W^1, …, W^d` and times `t_0 ≤ ⋯ ≤ t_m`, all coordinate increments
`W^i(t_{k+1}) - W^i(t_k)` are jointly Gaussian. -/
theorem hasGaussianLaw_coordIncrements {Ω' : Type*} [MeasurableSpace Ω'] {Q : Measure Ω'}
    [IsProbabilityMeasure Q] {W : Fin d → ℝ≥0 → Ω' → ℝ} (hB : ∀ i, IsBrownianReal (W i) Q)
    (hind : iIndepFun (fun i ω' t => W i t ω') Q) {m : ℕ} (t : Fin (m + 1) → ℝ≥0) :
    HasGaussianLaw (fun ω' (k : Fin m) (i : Fin d) =>
      W i (t k.succ) ω' - W i (t k.castSucc) ω') Q := by
  have hi : ∀ i, HasGaussianLaw (fun ω' (k : Fin m) =>
      W i (t k.succ) ω' - W i (t k.castSucc) ω') Q := fun i =>
    (hB i).toIsPreBrownianReal.isGaussianProcess.hasGaussianLaw_increments
  have hind' : iIndepFun (fun i ω' (k : Fin m) =>
      W i (t k.succ) ω' - W i (t k.castSucc) ω') Q :=
    hind.comp (fun _ (f : ℝ≥0 → ℝ) (k : Fin m) => f (t k.succ) - f (t k.castSucc))
      fun _ => by fun_prop
  have hJ := hind'.hasGaussianLaw hi
  let L : (Fin d → Fin m → ℝ) →L[ℝ] (Fin m → Fin d → ℝ) :=
    ContinuousLinearMap.pi fun k => ContinuousLinearMap.pi fun i =>
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) k).comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => Fin m → ℝ) i)
  exact hJ.map L

/-- **Subgoal** (Lemma A.1 proof, step 2d-ii: uncorrelated): increments over different cells are
uncorrelated (same coordinate: independent increments; different coordinates: independence). -/
theorem covariance_coordIncrements_eq_zero {Ω' : Type*} [MeasurableSpace Ω'] {Q : Measure Ω'}
    [IsProbabilityMeasure Q] {W : Fin d → ℝ≥0 → Ω' → ℝ} (hB : ∀ i, IsBrownianReal (W i) Q)
    (hind : iIndepFun (fun i ω' t => W i t ω') Q) {m : ℕ} {t : Fin (m + 1) → ℝ≥0}
    (ht : Monotone t) {k l : Fin m} (hkl : k ≠ l) (i j : Fin d) :
    cov[fun ω' => W i (t k.succ) ω' - W i (t k.castSucc) ω',
      fun ω' => W j (t l.succ) ω' - W j (t l.castSucc) ω'; Q] = 0 := by
  have hmem : ∀ (i : Fin d) (a b : ℝ≥0), MemLp (fun ω' => W i a ω' - W i b ω') 2 Q :=
    fun i a b => ((hB i).toIsPreBrownianReal.hasLaw_sub a b).hasGaussianLaw.memLp_two
  by_cases hij : i = j
  · subst hij
    exact (((hB i).toIsPreBrownianReal.hasIndepIncrements m t ht).indepFun hkl).covariance_eq_zero
      (hmem _ _ _) (hmem _ _ _)
  · have h := (hind.indepFun hij).comp
      (φ := fun f : ℝ≥0 → ℝ => f (t k.succ) - f (t k.castSucc))
      (ψ := fun f : ℝ≥0 → ℝ => f (t l.succ) - f (t l.castSucc))
      (by fun_prop) (by fun_prop)
    exact h.covariance_eq_zero (hmem _ _ _) (hmem _ _ _)

/-- **Subgoal** (Lemma A.1 proof, step 2d-iii: transport to `ℙ_x = Q ∘ g⁻¹`): independence of
`f_i ∘ g` under `Q` gives independence of `f_i` under the image measure. -/
theorem iIndepFun_map_of_comp {Ω Ω' ι : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    [Fintype ι] {β : ι → Type*} [∀ i, MeasurableSpace (β i)] {Q : Measure Ω'}
    [IsProbabilityMeasure Q] {g : Ω' → Ω} (hg : AEMeasurable g Q) {f : ∀ i, Ω → β i}
    (hf : ∀ i, Measurable (f i)) (h : iIndepFun (fun i => f i ∘ g) Q) :
    iIndepFun f (Q.map g) := by
  have : IsProbabilityMeasure (Q.map g) := (Measure.isProbabilityMeasure_map_iff hg).2 inferInstance
  rw [iIndepFun_iff_map_fun_eq_pi_map fun i => (hf i).aemeasurable,
    AEMeasurable.map_map_of_aemeasurable (measurable_pi_iff.2 fun i => hf i).aemeasurable hg]
  simp_rw [AEMeasurable.map_map_of_aemeasurable (hf _).aemeasurable hg]
  exact h.map_fun_eq_pi_map fun i => (hf i).comp_aemeasurable hg

/-- **Subgoal** (Lemma A.1 proof, step 2d: the `Z_i^n` are independent): the increments of `B`
over the cells of a partition are independent under `ℙ_x`. -/
theorem iIndepFun_increments (x : Rd d) (π : Partition T) :
    iIndepFun (fun (i : Fin π.m) (ω : CanonicalWienerSpace d T) =>
        CanonicalWienerSpace.path ω (π.right i) - CanonicalWienerSpace.path ω (π.left i))
      (CanonicalWienerSpace.P (T := T) x) := by
  obtain ⟨Ω', _, Q, W, hW, hQ, hB, hind, hP⟩ := CanonicalWienerSpace.isLaw_P (T := T) x
  set g : Ω' → CanonicalWienerSpace d T := fun ω' =>
    CanonicalWienerSpace.ofCoords x (fun i t => W i t ω') fun i => hW i ω' with hgdef
  have hg : AEMeasurable g Q := by
    refine CanonicalWienerSpace.aemeasurable_of_aemeasurable_eval fun r => ?_
    simp only [hgdef, CanonicalWienerSpace.ofCoords, ContinuousMap.coe_mk]
    exact aemeasurable_const.add (Finset.aemeasurable_fun_sum _ fun i _ =>
      ((hB i).toIsPreBrownianReal.aemeasurable _).smul_const _)
  have hBm : ∀ r ∈ Icc 0 T, Measurable (CanonicalWienerSpace.B (d := d) (T := T) r) := by
    intro r hr
    have : CanonicalWienerSpace.B (d := d) (T := T) r = fun ω => ω ⟨r, hr⟩ := by
      funext ω; simp [CanonicalWienerSpace.B, hr]
    rw [this]
    exact ContinuousMap.measurable_eval _
  set t' : Fin (π.m + 1) → ℝ≥0 := fun k => (π.t k).toNNReal with ht'def
  have ht' : Monotone t' := fun a b hab => Real.toNNReal_le_toNNReal (π.strictMono.monotone hab)
  have hX := (hasGaussianLaw_coordIncrements hB hind t').iIndepFun_of_covariance_eval
    fun k l hkl i j => covariance_coordIncrements_eq_zero hB hind ht' hkl i j
  have hY := hX.comp (fun _ (v : Fin d → ℝ) => ∑ i, v i • Rd.basisVec i) fun _ => by fun_prop
  rw [hP]
  refine iIndepFun_map_of_comp hg (fun k => ?_) ?_
  · exact (hBm _ (π.t_mem _)).sub (hBm _ (π.t_mem _))
  · convert hY using 1
    funext k ω'
    simp only [Function.comp, hgdef, CanonicalWienerSpace.path]
    rw [B_ofCoords (t := π.right k) _ _ _ (π.t_mem k.succ),
      B_ofCoords (t := π.left k) _ _ _ (π.t_mem k.castSucc),
      add_sub_add_left_eq_sub,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← sub_smul]
    rfl

end brownianIto

end WeakPathwiseIto


-- ======================================================================
-- Merged from Main/Theorem52PathSteps.lean (v3 dead-code step: only declarations used by v3 results kept)
-- ======================================================================

/-! ### Brownian path facts: `B(0) = x₀` a.s. and continuity of paths (formerly v2 Theorem 5.2 path-side steps) -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal RealInnerProductSpace

namespace WeakPathwiseIto

namespace brownianIto

variable {d : ℕ} {T : ℝ}

/-- **Subgoal** (Corollary 5.3 proof, `B(0) = x₀`, `ℙ_{x₀}`-almost surely). -/
theorem ae_path_zero (hT : 0 ≤ T) (x₀ : Rd d) :
    ∀ᵐ ω ∂(CanonicalWienerSpace.P (T := T) x₀), CanonicalWienerSpace.path ω 0 = x₀ := by
  obtain ⟨Ω', _, Q, W, hW, hQ, hB, -, hP⟩ := CanonicalWienerSpace.isLaw_P (T := T) x₀
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT⟩
  have hmeas : MeasurableSet {ω : CanonicalWienerSpace d T | CanonicalWienerSpace.path ω 0 = x₀} := by
    have : {ω : CanonicalWienerSpace d T | CanonicalWienerSpace.path ω 0 = x₀} =
        (fun ω : CanonicalWienerSpace d T => ω ⟨0, h0⟩) ⁻¹' {x₀} := by
      ext ω
      simp [CanonicalWienerSpace.path, CanonicalWienerSpace.B, h0]
    rw [this]
    exact (continuous_eval_const (⟨0, h0⟩ : Icc (0:ℝ) T)).measurable (measurableSet_singleton x₀)
  have hae : AEMeasurable (fun ω' => CanonicalWienerSpace.ofCoords (T := T) x₀
      (fun i t => W i t ω') fun i => hW i ω') Q := by
    refine CanonicalWienerSpace.aemeasurable_of_aemeasurable_eval fun s => ?_
    simp only [CanonicalWienerSpace.ofCoords, ContinuousMap.coe_mk]
    exact aemeasurable_const.add (Finset.aemeasurable_fun_sum _ fun i _ =>
      ((hB i).toIsPreBrownianReal.aemeasurable _).smul_const _)
  rw [hP, ae_map_iff hae hmeas]
  have hz : ∀ᵐ ω' ∂Q, ∀ i, W i 0 ω' = 0 :=
    ae_all_iff.2 fun i => (hB i).toIsPreBrownianReal.eval_zero_ae_eq_zero
  filter_upwards [hz] with ω' hω'
  simp [CanonicalWienerSpace.path, CanonicalWienerSpace.B, CanonicalWienerSpace.ofCoords, h0, hω']

/-- **Subgoal** (Corollary 5.3 proof, Brownian paths are continuous on `[0, T]`). -/
theorem continuousOn_path (ω : CanonicalWienerSpace d T) :
    ContinuousOn (CanonicalWienerSpace.path ω) (Icc 0 T) := by
  rw [continuousOn_iff_continuous_domRestrict]
  have h : (Icc 0 T).domRestrict (CanonicalWienerSpace.path ω) = ω := by
    funext t
    simp [Set.domRestrict, CanonicalWienerSpace.path, CanonicalWienerSpace.B, t.2]
  rw [h]
  exact ω.continuous

end brownianIto

end WeakPathwiseIto
