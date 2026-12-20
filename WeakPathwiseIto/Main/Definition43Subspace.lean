/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache-2.0 license as described in file LICENSE.
-/
module

public import Mathlib
public import WeakPathwiseIto.Bessel.Theorem26Steps
public import WeakPathwiseIto.Main.Theorem51

/-! # Definition 4.3: `W^2_{ω,π}` is a vector subspace of `W^{2,1}` with finite Hessian seminorm

The paragraph following Definition 4.3 in v3 notes that the precise-value convention (3) respects
linear combinations wherever those values exist. Combined with the triangle inequality of the
Hessian seminorm, this makes `W^2_{ω,π}` a linear subspace of `W^{2,1}(ℝ^d)`, and every function
in it has a Hessian whose `W^0_{ω,π}` seminorm is finite. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal RealInnerProductSpace

namespace WeakPathwiseIto

namespace definition_4_3

variable {T : ℝ} {d : ℕ}

/-- **Subgoal** (Definition 4.3 prose: weak derivatives are additive). -/
theorem isWeakDerivative_add {α : Fin d → ℕ} {f₁ f₂ g₁ g₂ : Rd d → ℝ}
    (h₁ : IsWeakDerivative α f₁ g₁) (h₂ : IsWeakDerivative α f₂ g₂) :
    IsWeakDerivative α (f₁ + f₂) (g₁ + g₂) := by
  refine ⟨h₁.1.add h₂.1, h₁.2.1.add h₂.2.1, fun φ hφ hφc => ?_⟩
  have e1 := h₁.2.2 φ hφ hφc
  have e2 := h₂.2.2 φ hφ hφc
  have i1 := theorem_2_6.integrable_mul_testDeriv h₁.1 α hφ hφc
  have i2 := theorem_2_6.integrable_mul_testDeriv h₂.1 α hφ hφc
  have j1 : Integrable fun x => g₁ x * φ x :=
    (h₁.2.1.integrable_smul_left_of_hasCompactSupport hφ.continuous hφc).congr
      (Eventually.of_forall fun x => by simp [smul_eq_mul, mul_comm])
  have j2 : Integrable fun x => g₂ x * φ x :=
    (h₂.2.1.integrable_smul_left_of_hasCompactSupport hφ.continuous hφc).congr
      (Eventually.of_forall fun x => by simp [smul_eq_mul, mul_comm])
  simp only [Pi.add_apply, add_mul]
  rw [integral_add i1 i2, integral_add j1 j2, e1, e2]
  ring

/-- **Subgoal** (Definition 4.3 prose: weak derivatives are homogeneous). -/
theorem isWeakDerivative_smul {α : Fin d → ℕ} {f g : Rd d → ℝ} (h : IsWeakDerivative α f g)
    (c : ℝ) : IsWeakDerivative α (c • f) (c • g) := by
  refine ⟨h.1.smul c, h.2.1.smul c, fun φ hφ hφc => ?_⟩
  have e := h.2.2 φ hφ hφc
  simp only [Pi.smul_apply, smul_eq_mul, mul_assoc]
  rw [integral_const_mul, integral_const_mul, e]
  ring

/-- **Subgoal** (Definition 4.3 prose: `W^{k,p}` is closed under addition). -/
theorem memW_add {k : ℕ} {p : ℝ≥0∞} {f g : Rd d → ℝ} (hf : MemW k p f) (hg : MemW k p g) :
    MemW k p (f + g) := by
  refine ⟨hf.1.add hg.1, fun α hα => ?_⟩
  obtain ⟨u, hu, hum⟩ := hf.2 α hα
  obtain ⟨v, hv, hvm⟩ := hg.2 α hα
  exact ⟨u + v, isWeakDerivative_add hu hv, hum.add hvm⟩

/-- **Subgoal** (Definition 4.3 prose: `W^{k,p}` is closed under scalar multiplication). -/
theorem memW_smul {k : ℕ} {p : ℝ≥0∞} {f : Rd d → ℝ} (hf : MemW k p f) (c : ℝ) :
    MemW k p (c • f) := by
  refine ⟨hf.1.const_smul c, fun α hα => ?_⟩
  obtain ⟨u, hu, hum⟩ := hf.2 α hα
  exact ⟨c • u, isWeakDerivative_smul hu c, hum.const_smul c⟩

/-- **Subgoal** (Definition 4.3 prose: weak Hessians are additive). -/
theorem isWeakHessian_add {f g : Rd d → ℝ} {H H' : Rd d → (Rd d →L[ℝ] Rd d)}
    (hf : IsWeakHessian f H) (hg : IsWeakHessian g H') :
    IsWeakHessian (f + g) (fun x => H x + H' x) := by
  intro i j
  have h := isWeakDerivative_add (hf i j) (hg i j)
  convert h using 1
  funext x
  simp [Rd.coord, inner_add_left]

/-- **Subgoal** (Definition 4.3 prose: weak Hessians are homogeneous). -/
theorem isWeakHessian_smul {f : Rd d → ℝ} {H : Rd d → (Rd d →L[ℝ] Rd d)}
    (hf : IsWeakHessian f H) (c : ℝ) : IsWeakHessian (c • f) (fun x => c • H x) := by
  intro i j
  have h := isWeakDerivative_smul (hf i j) c
  convert h using 1
  funext x
  simp [Rd.coord, inner_smul_left]

/-- **Subgoal** (Definition 4.3 prose: ball averages of locally integrable functions are
additive). -/
theorem average_ball_add {f g : Rd d → ℝ} (hf : LocallyIntegrable f) (hg : LocallyIntegrable g)
    (x : Rd d) (r : ℝ) :
    ⨍ y in Metric.ball x r, (f + g) y = (⨍ y in Metric.ball x r, f y) + ⨍ y in Metric.ball x r, g y :=
  average_add ((hf.integrableOn_isCompact (isCompact_closedBall x r)).mono_set
    Metric.ball_subset_closedBall)
    ((hg.integrableOn_isCompact (isCompact_closedBall x r)).mono_set Metric.ball_subset_closedBall)

/-- **Subgoal** (Definition 4.3 prose: the precise-value convention (3) respects linear combinations wherever its limits exist;
of existence, additivity). -/
theorem preciseRepresentative_add {f g : Rd d → ℝ} (hf : LocallyIntegrable f)
    (hg : LocallyIntegrable g) {x : Rd d} (hfx : preciseRepresentative.Exists f x)
    (hgx : preciseRepresentative.Exists g x) :
    preciseRepresentative.Exists (f + g) x ∧
      preciseRepresentative (f + g) x = preciseRepresentative f x + preciseRepresentative g x := by
  obtain ⟨a, ha⟩ := hfx
  obtain ⟨b, hb⟩ := hgx
  have h : Tendsto (fun r : ℝ => ⨍ y in Metric.ball x r, (f + g) y) (𝓝[>] 0) (𝓝 (a + b)) :=
    (ha.add hb).congr fun r => (average_ball_add hf hg x r).symm
  refine ⟨⟨a + b, h⟩, ?_⟩
  rw [preciseRepresentative.eq_of_tendsto h, preciseRepresentative.eq_of_tendsto ha,
    preciseRepresentative.eq_of_tendsto hb]

/-- **Subgoal** (Definition 4.3 prose: the precise-value convention (3) respects linear combinations wherever its limits exist;
of existence, homogeneity). -/
theorem preciseRepresentative_smul {f : Rd d → ℝ} {x : Rd d}
    (hfx : preciseRepresentative.Exists f x) (c : ℝ) :
    preciseRepresentative.Exists (c • f) x ∧
      preciseRepresentative (c • f) x = c * preciseRepresentative f x := by
  obtain ⟨a, ha⟩ := hfx
  have h : Tendsto (fun r : ℝ => ⨍ y in Metric.ball x r, (c • f) y) (𝓝[>] 0) (𝓝 (c * a)) :=
    (ha.const_mul c).congr fun r => by
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [show (fun y => c * f y) = fun y => c • f y from rfl, average_const_smul, smul_eq_mul]
  refine ⟨⟨c * a, h⟩, ?_⟩
  rw [preciseRepresentative.eq_of_tendsto h, preciseRepresentative.eq_of_tendsto ha]

/-- **Subgoal** (Definition 4.3 prose: `C^2_b` is closed under addition). -/
theorem contDiffBounded_add {k : ℕ} {f g : Rd d → ℝ} (hf : ContDiffBounded k f)
    (hg : ContDiffBounded k g) : ContDiffBounded k (f + g) := by
  refine ⟨hf.1.add hg.1, fun i hi => ?_⟩
  obtain ⟨C, hC⟩ := hf.2 i hi
  obtain ⟨C', hC'⟩ := hg.2 i hi
  refine ⟨C + C', fun x => ?_⟩
  rw [iteratedFDeriv_add_apply (hf.1.contDiffAt.of_le (by exact_mod_cast hi))
    (hg.1.contDiffAt.of_le (by exact_mod_cast hi))]
  exact (norm_add_le _ _).trans (add_le_add (hC x) (hC' x))

/-- **Subgoal** (Definition 4.3 prose: `C^2_b` is closed under scalar multiplication). -/
theorem contDiffBounded_smul {k : ℕ} {f : Rd d → ℝ} (hf : ContDiffBounded k f) (c : ℝ) :
    ContDiffBounded k (c • f) := by
  refine ⟨hf.1.const_smul c, fun i hi => ?_⟩
  obtain ⟨C, hC⟩ := hf.2 i hi
  refine ⟨‖c‖ * C, fun x => ?_⟩
  rw [iteratedFDeriv_const_smul_apply (hf.1.contDiffAt.of_le (by exact_mod_cast hi)), norm_smul]
  exact mul_le_mul_of_nonneg_left (hC x) (norm_nonneg _)

/-- **Subgoal** (Definition 4.3 prose: gradients of differentiable functions are additive). -/
theorem gradient_add {f g : Rd d → ℝ} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) :
    gradient (f + g) = fun x => gradient f x + gradient g x := by
  funext x
  unfold gradient
  rw [fderiv_add (hf x) (hg x), map_add]

/-- **Subgoal** (Definition 4.3 prose: gradients are homogeneous). -/
theorem gradient_smul {f : Rd d → ℝ} (hf : Differentiable ℝ f) (c : ℝ) :
    gradient (c • f) = fun x => c • gradient f x := by
  funext x
  unfold gradient
  rw [fderiv_const_smul (hf x), map_smul]

/-- **Subgoal** (Definition 4.3 prose: the Hessian of `C^2_b` functions is additive). -/
theorem smoothHessian_add {f g : Rd d → ℝ} (hf : ContDiffBounded 2 f) (hg : ContDiffBounded 2 g)
    (x : Rd d) : smoothHessian (f + g) x = smoothHessian f x + smoothHessian g x := by
  have hf1 := follmer_ito_formula.contDiffBounded_gradient hf
  have hg1 := follmer_ito_formula.contDiffBounded_gradient hg
  unfold smoothHessian
  rw [gradient_add (hf.1.differentiable (by norm_num)) (hg.1.differentiable (by norm_num))]
  exact fderiv_add ((hf1.1.differentiable (by norm_num)) x) ((hg1.1.differentiable (by norm_num)) x)

/-- **Subgoal** (Definition 4.3 prose: the Hessian of `C^2_b` functions is homogeneous). -/
theorem smoothHessian_smul {f : Rd d → ℝ} (hf : ContDiffBounded 2 f) (c : ℝ) (x : Rd d) :
    smoothHessian (c • f) x = c • smoothHessian f x := by
  have hf1 := follmer_ito_formula.contDiffBounded_gradient hf
  unfold smoothHessian
  rw [gradient_smul (hf.1.differentiable (by norm_num))]
  exact fderiv_const_smul ((hf1.1.differentiable (by norm_num)) x) c

/-- **Subgoal** (Definition 4.3 prose: `0 ∈ W^2_{ω,π}`). -/
theorem zero_mem (π : ℕ → Partition T) (ω : ℝ → Rd d) :
    (0 : Rd d → ℝ) ∈ PathwiseSobolevSpace π ω := by
  have hw : ∀ α : Fin d → ℕ, IsWeakDerivative α (0 : Rd d → ℝ) 0 := fun α =>
    ⟨locallyIntegrable_zero, locallyIntegrable_zero, fun φ _ _ => by simp⟩
  have hex : ∀ x : Rd d, Tendsto (fun r : ℝ => ⨍ y in Metric.ball x r, (0 : Rd d → ℝ) y)
      (𝓝[>] 0) (𝓝 0) := fun x => by simp
  have hpr : preciseRepresentative (0 : Rd d → ℝ) = 0 :=
    funext fun x => preciseRepresentative.eq_of_tendsto (hex x)
  have hcd : ContDiffBounded 2 (0 : Rd d → ℝ) :=
    ⟨contDiff_const, fun i _ => ⟨0, fun x => by simp⟩⟩
  have hsh : ∀ x, smoothHessian (0 : Rd d → ℝ) x = 0 := fun x => by
    unfold smoothHessian
    have : gradient (0 : Rd d → ℝ) = fun _ => 0 := by
      funext y; unfold gradient; simp
    rw [this]; simp
  refine ⟨⟨MemLp.zero, fun α _ => ⟨0, hw α, MemLp.zero⟩⟩, fun t _ => ⟨0, hex _⟩, 0,
    fun i j => by
      have h0 := hw (Pi.single i 1 + Pi.single j 1)
      convert h0 using 1
      funext x; simp [Rd.coord], ⟨⟨fun _ => 0, fun _ _ => hcd,
      fun _ _ => ⟨MemLp.zero, fun α _ => ⟨0, hw α, MemLp.zero⟩⟩, fun t _ => ?_, ?_⟩⟩⟩
  · rw [hpr]; exact tendsto_const_nhds
  · simp only [hsh]
    unfold occupationSeminorm
    simp only [Pi.zero_apply, sub_self, enorm_eq_nnnorm, nnnorm_zero, ENNReal.coe_zero, zero_mul,
      lintegral_zero]
    rw [limsup_const (f := (atTop : Filter ℕ)) (0 : ℝ≥0∞)]
    exact tendsto_const_nhds

end definition_4_3

open definition_4_3 in
/-- **Definition 4.3** (subspace). The precise-value convention (3) respects linear combinations
wherever those values exist; combined with the triangle inequality of the Hessian seminorm,
`W^2_{ω,π}` is a linear subspace of `W^{2,1}(ℝ^d)`. -/
theorem definition_4_3_subspace {T : ℝ} {d : ℕ} (π : ℕ → Partition T) (ω : ℝ → Rd d) :
    PathwiseSobolevSpace π ω ⊆ {F | MemW 2 1 F} ∧
    (0 : Rd d → ℝ) ∈ PathwiseSobolevSpace π ω ∧
    (∀ F ∈ PathwiseSobolevSpace π ω, ∀ G ∈ PathwiseSobolevSpace π ω,
      F + G ∈ PathwiseSobolevSpace π ω) ∧
    (∀ (c : ℝ), ∀ F ∈ PathwiseSobolevSpace π ω, c • F ∈ PathwiseSobolevSpace π ω) := by
  refine ⟨fun F hF => hF.1, zero_mem π ω, ?_, ?_⟩
  · rintro F ⟨hF, hFx, H, hH, ⟨A⟩⟩ G ⟨hG, hGx, H', hH', ⟨B⟩⟩
    have hFl : LocallyIntegrable F := (memLp_one_iff_integrable.1 hF.1).locallyIntegrable
    have hGl : LocallyIntegrable G := (memLp_one_iff_integrable.1 hG.1).locallyIntegrable
    have hHm := (theorem_5_1.isWeakHessian_ae hH hH).1
    have hH'm := (theorem_5_1.isWeakHessian_ae hH' hH').1
    refine ⟨memW_add hF hG, fun t ht => (preciseRepresentative_add hFl hGl (hFx t ht)
      (hGx t ht)).1, fun x => H x + H' x, isWeakHessian_add hH hH', ⟨⟨fun m => A.seq m + B.seq m,
      fun m hm => contDiffBounded_add (A.smooth m hm) (B.smooth m hm),
      fun m hm => memW_add (A.sobolev m hm) (B.sobolev m hm), fun t ht => ?_, ?_⟩⟩⟩
    · rw [(preciseRepresentative_add hFl hGl (hFx t ht) (hGx t ht)).2]
      exact (A.tendsto_path t ht).add (B.tendsto_path t ht)
    · have hs := A.tendsto_hessian.add B.tendsto_hessian
      rw [add_zero] at hs
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hs
        (Eventually.of_forall fun _ => bot_le) ?_
      filter_upwards [eventually_ge_atTop 1] with m hm
      have hc := (theorem_5_1.smoothHessian_continuous_bounded (A.smooth m hm)).1
      have hc' := (theorem_5_1.smoothHessian_continuous_bounded (B.smooth m hm)).1
      have he : (fun x => smoothHessian (A.seq m + B.seq m) x - (H x + H' x)) =
          (fun x => smoothHessian (A.seq m) x - H x) + fun x => smoothHessian (B.seq m) x - H' x := by
        funext x
        rw [show A.seq m + B.seq m = A.seq m + B.seq m from rfl,
          smoothHessian_add (A.smooth m hm) (B.smooth m hm)]
        simp only [Pi.add_apply]
        abel
      rw [he]
      exact occupationSeminorm.add_le π ω (hc.aestronglyMeasurable.sub hHm)
        (hc'.aestronglyMeasurable.sub hH'm)
  · rintro c F ⟨hF, hFx, H, hH, ⟨A⟩⟩
    refine ⟨memW_smul hF c, fun t ht => (preciseRepresentative_smul (hFx t ht) c).1,
      fun x => c • H x, isWeakHessian_smul hH c, ⟨⟨fun m => c • A.seq m,
      fun m hm => contDiffBounded_smul (A.smooth m hm) c,
      fun m hm => memW_smul (A.sobolev m hm) c, fun t ht => ?_, ?_⟩⟩⟩
    · rw [(preciseRepresentative_smul (hFx t ht) c).2]
      exact (A.tendsto_path t ht).const_mul c
    · have hs := ENNReal.Tendsto.const_mul A.tendsto_hessian (Or.inr (enorm_ne_top (x := c)))
      rw [mul_zero] at hs
      refine hs.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with m hm
      have he : (fun x => smoothHessian (c • A.seq m) x - c • H x) =
          fun x => c • (smoothHessian (A.seq m) x - H x) := by
        funext x
        rw [smoothHessian_smul (A.smooth m hm), smul_sub]
      rw [he, occupationSeminorm.smul]

/-- **Definition 4.3** (finite Hessian seminorm). Let `ω ∈ Q^π([0,T]; ℝ^d)` satisfy (6). The
weak Hessian of any member of `W^2_{ω,π}` has finite `W^0_{ω,π}` seminorm. -/
theorem definition_4_3_hessian_finite {T : ℝ} {d : ℕ} {π : ℕ → Partition T} {ω : ℝ → Rd d}
    (hω : ContinuousOn ω (Icc 0 T)) (hQV : HasQuadraticVariation π ω)
    (hosc : pathOscillation.Vanishes ω π) {F : Rd d → ℝ} (hF : F ∈ PathwiseSobolevSpace π ω)
    {H : Rd d → (Rd d →L[ℝ] Rd d)} (hH : IsWeakHessian F H) :
    occupationSeminorm π ω H < ⊤ := by
  obtain ⟨-, -, H0, hH0, ⟨A⟩⟩ := id hF
  obtain ⟨Tr, hi, -, -, -, -, hnorm⟩ := theorem_5_1_trace hω hQV hosc hF hH0 A
  rw [occupationSeminorm.congr_ae π ω (theorem_5_1.isWeakHessian_ae hH hH0).2, ← hnorm]
  exact hi.2
