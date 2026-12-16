/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache-2.0 license as described in file LICENSE.
-/
module

public import Mathlib
public import WeakPathwiseIto.Sobolev.WeakDerivativeBasic

/-! # Dimension one: `Rd 1 ≅ ℝ` transfer lemmas (used by Remark 4.5, d = 1)

Formerly `Main/Remark54DimOne.lean` (v2 Remark 5.4, dimension one). Only the transfer lemmas and what
Remark 4.5's left-sum proof needs are kept (v3 dead-code step); namespace `dimOne` (was
`remark_5_4.dim_one`). The v2 route description follows.

Paper (Remark 5.4): "In dimension one, this corresponds to requiring that `F` be locally
absolutely continuous with `F' ∈ L²_loc(ℝ)`."

Route. `Rd 1 ≅ ℝ` through `v ↦ v⁰ = Rd.coord 0 v` (measure preserving, test functions and
first-order test derivatives correspond). (⇐) a locally absolutely continuous `G` satisfies the
integration-by-parts identity `∫ G φ' = -∫ G' φ` against test functions, so `G'` is the weak
derivative and `L²_loc` transfers. (⇒) the weak derivative `g ∈ L²_loc ⊂ L¹_loc` has the
absolutely continuous primitive `P(t) = ∫_0^t g`, with `P' = g` a.e. and weak derivative `g`;
`F - P` has weak derivative `0`, hence is a.e. constant (du Bois-Reymond), so `G := P + c`.

All steps are proved (no `sorry`). -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal RealInnerProductSpace

namespace WeakPathwiseIto

namespace dimOne

/-! ### D1. The identification `Rd 1 ≅ ℝ` -/

/-- **Subgoal** (Remark 5.4 dim one, D1.1: the coordinate `v⁰ = ⟨v, e_0⟩` is `v 0`). -/
theorem coord_zero_apply (v : Rd 1) : Rd.coord 0 v = v 0 := by
  simp [Rd.coord, Rd.basisVec, EuclideanSpace.inner_single_right]

/-- **Subgoal** (Remark 5.4 dim one, D1.2: `(t e_0)⁰ = t`). -/
theorem coord_zero_single (t : ℝ) : Rd.coord 0 (EuclideanSpace.single (0 : Fin 1) t) = t := by
  simp [Rd.coord, Rd.basisVec, EuclideanSpace.inner_single_right]

/-- **Subgoal** (Remark 5.4 dim one, D1.3: `v = v⁰ e_0` in `ℝ¹`). -/
theorem single_coord_zero (v : Rd 1) : EuclideanSpace.single (0 : Fin 1) (Rd.coord 0 v) = v := by
  ext i
  fin_cases i
  simp [Rd.coord, Rd.basisVec, EuclideanSpace.inner_single_right]

/-- **Subgoal** (Remark 5.4 dim one, D1.3a: `v ↦ v⁰` is continuous). -/
theorem continuous_coord_zero : Continuous (Rd.coord (d := 1) 0) := by
  unfold Rd.coord
  exact continuous_id.inner continuous_const

/-- **Subgoal** (Remark 5.4 dim one, D1.3b: `t ↦ t e_0` is continuous). -/
theorem continuous_single_zero : Continuous fun t : ℝ => EuclideanSpace.single (0 : Fin 1) t :=
  (PiLp.continuous_toLp 2 (fun _ : Fin 1 => ℝ)).comp
    (continuous_pi fun j => by rw [Fin.eq_zero j]; simpa using continuous_id')

/-- **Subgoal** (Remark 5.4 dim one, D1.3c: `v ↦ v⁰` is a measurable embedding, as the composite
of the measurable equivalences `ℝ¹ ≃ (Fin 1 → ℝ) ≃ ℝ`). -/
theorem measurableEmbedding_coord_zero : MeasurableEmbedding (Rd.coord (d := 1) 0) := by
  convert ((MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.trans
    (MeasurableEquiv.funUnique (Fin 1) ℝ)).measurableEmbedding using 1
  funext v
  simp [coord_zero_apply, MeasurableEquiv.funUnique]

/-- **Subgoal** (Remark 5.4 dim one, D1.4: `v ↦ v⁰` is measurable). -/
theorem measurable_coord_zero : Measurable (Rd.coord (d := 1) 0) :=
  continuous_coord_zero.measurable

/-- **Subgoal** (Remark 5.4 dim one, D1.5: `v ↦ v⁰` maps Lebesgue measure on `ℝ¹` to Lebesgue
measure on `ℝ`). -/
theorem measurePreserving_coord_zero :
    MeasurePreserving (Rd.coord (d := 1) 0) (volume : Measure (Rd 1)) (volume : Measure ℝ) := by
  have := @measurable_coord_zero
  have := @coord_zero_single
  have := @single_coord_zero
  have e := (volume_preserving_funUnique (Fin 1) ℝ).comp (PiLp.volume_preserving_ofLp (Fin 1))
  convert e using 1
  funext v
  simp [coord_zero_apply]

/-- **Subgoal** (Remark 5.4 dim one, D1.6: change of variables `∫_{ℝ¹} f(v⁰) dv = ∫_ℝ f`). -/
theorem integral_comp_coord_zero (f : ℝ → ℝ) :
    ∫ v : Rd 1, f (Rd.coord 0 v) = ∫ t, f t := by
  have := @measurePreserving_coord_zero
  have hemb := measurableEmbedding_coord_zero
  exact measurePreserving_coord_zero.integral_comp hemb f

/-- **Subgoal** (Remark 5.4 dim one, D1.8: local integrability transfers along `v ↦ v⁰`). -/
theorem locallyIntegrable_comp_coord_zero_iff {u : ℝ → ℝ} :
    LocallyIntegrable (fun v : Rd 1 => u (Rd.coord 0 v)) ↔ LocallyIntegrable u := by
  have := @measurePreserving_coord_zero
  have := @integral_comp_coord_zero
  have hemb := measurableEmbedding_coord_zero
  have hmp := measurePreserving_coord_zero
  rw [locallyIntegrable_iff, locallyIntegrable_iff]
  constructor
  · intro h K hK
    have hK' : IsCompact (Rd.coord (d := 1) 0 ⁻¹' K) :=
      (hK.image continuous_single_zero).of_isClosed_subset
        (hK.isClosed.preimage continuous_coord_zero) fun v hv => ⟨_, hv, single_coord_zero v⟩
    exact (hmp.integrableOn_comp_preimage hemb).1 (h _ hK')
  · intro h K hK
    have hK' := h _ (hK.image continuous_coord_zero)
    exact ((hmp.integrableOn_comp_preimage hemb).2 hK').mono_set (subset_preimage_image _ _)

/-! ### D2. Test functions and multi-indices in dimension one -/

/-- **Subgoal** (Remark 5.4 dim one, D2.1: a test function on `ℝ¹` restricts to a test function
on `ℝ`). -/
theorem test_comp_single {ψ : Rd 1 → ℝ} (hψ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ)
    (hψc : HasCompactSupport ψ) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun t => ψ (EuclideanSpace.single (0 : Fin 1) t)) ∧
      HasCompactSupport (fun t => ψ (EuclideanSpace.single (0 : Fin 1) t)) := by
  have hs : (fun t : ℝ => EuclideanSpace.single (0 : Fin 1) t) = fun t => t • Rd.basisVec 0 := by
    funext t; ext i; fin_cases i; simp [Rd.basisVec]
  have hiso : Isometry (fun t : ℝ => EuclideanSpace.single (0 : Fin 1) t) :=
    Isometry.of_dist_eq fun a b => by
      rw [EuclideanSpace.dist_eq]; simp [Real.dist_eq, Real.sqrt_sq_eq_abs]
  refine ⟨hψ.comp ?_, hψc.comp_isClosedEmbedding hiso.isClosedEmbedding⟩
  have e : (EuclideanSpace.single (0 : Fin 1) : ℝ → Rd 1) =
      ((id : ℝ → ℝ) • fun _ : ℝ => Rd.basisVec (d := 1) 0) := by funext t; exact congrFun hs t
  rw [e]; exact contDiff_id.smul contDiff_const

/-- **Subgoal** (Remark 5.4 dim one, D2.2: a test function on `ℝ` lifts to a test function on
`ℝ¹`). -/
theorem test_comp_coord_zero {φ : ℝ → ℝ} (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ)
    (hφc : HasCompactSupport φ) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun v : Rd 1 => φ (Rd.coord 0 v)) ∧
      HasCompactSupport (fun v : Rd 1 => φ (Rd.coord 0 v)) := by
  have := @single_coord_zero
  refine ⟨?_, ?_⟩
  · unfold Rd.coord
    exact hφ.comp (contDiff_id.inner ℝ contDiff_const)
  · refine HasCompactSupport.intro (hφc.image continuous_single_zero) fun v hv => ?_
    exact image_eq_zero_of_notMem_tsupport fun hmem => hv ⟨_, hmem, single_coord_zero v⟩

/-- **Subgoal** (Remark 5.4 dim one, D2.3: the test derivative `D^{e_0} ψ` is the ordinary
derivative along `ℝ`). -/
theorem testDeriv_single_eq_deriv {ψ : Rd 1 → ℝ} (hψ : ContDiff ℝ 1 ψ) (v : Rd 1) :
    IsWeakDerivative.testDeriv (Pi.single 0 1) ψ v =
      deriv (fun t => ψ (EuclideanSpace.single (0 : Fin 1) t)) (Rd.coord 0 v) := by
  have := @coord_zero_apply
  have := @coord_zero_single
  have hdir : IsWeakDerivative.directions (Pi.single (0 : Fin 1) 1 : Fin 1 → ℕ) =
      [Rd.basisVec 0] := by
    simp [IsWeakDerivative.directions, List.finRange_succ]
  have h1 : IsWeakDerivative.testDeriv (Pi.single 0 1) ψ v = fderiv ℝ ψ v (Rd.basisVec 0) := by
    unfold IsWeakDerivative.testDeriv
    generalize IsWeakDerivative.directions (Pi.single (0 : Fin 1) 1 : Fin 1 → ℕ) = l at hdir ⊢
    subst hdir
    simp [iteratedFDeriv_one_apply]
  rw [h1]
  have hγ : ∀ t : ℝ, HasDerivAt (fun t : ℝ => EuclideanSpace.single (0 : Fin 1) t)
      (Rd.basisVec 0) t := by
    intro t
    have : (fun t : ℝ => EuclideanSpace.single (0 : Fin 1) t) =
        fun t => t • Rd.basisVec (d := 1) 0 := by
      funext t; ext i; fin_cases i; simp [Rd.basisVec]
    rw [this]
    simpa using (hasDerivAt_id t).smul_const (Rd.basisVec (d := 1) 0)
  have hd : DifferentiableAt ℝ ψ v := hψ.differentiable one_ne_zero v
  have hc := hd.hasFDerivAt
  rw [← single_coord_zero v] at hc
  have := hc.comp_hasDerivAt (Rd.coord 0 v) (hγ (Rd.coord 0 v))
  rw [show (fun t => ψ (EuclideanSpace.single (0 : Fin 1) t)) =
      ψ ∘ EuclideanSpace.single 0 from rfl,
    this.deriv, single_coord_zero]

/-- **Subgoal** (Remark 5.4 dim one, D2.5: `|α| = α_0` for `α ∈ ℕ¹`). -/
theorem order_eq_apply_zero (α : Fin 1 → ℕ) : IsWeakDerivative.order α = α 0 := by
  simp [IsWeakDerivative.order]

/-- **Subgoal** (Remark 5.4 dim one, D2.9: the weak derivative `D^{e_0}` on `ℝ¹` is the
one-variable weak derivative on `ℝ`). -/
theorem isWeakDerivative_single_iff {u w : ℝ → ℝ} :
    IsWeakDerivative (Pi.single 0 1) (fun v : Rd 1 => u (Rd.coord 0 v))
        (fun v : Rd 1 => w (Rd.coord 0 v)) ↔
      LocallyIntegrable u ∧ LocallyIntegrable w ∧
        ∀ φ : ℝ → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ → HasCompactSupport φ →
          ∫ t, u t * deriv φ t = -∫ t, w t * φ t := by
  have h1 : (1 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by exact_mod_cast le_top
  constructor
  · rintro ⟨hu, hw, hI⟩
    refine ⟨locallyIntegrable_comp_coord_zero_iff.1 hu,
      locallyIntegrable_comp_coord_zero_iff.1 hw, fun φ hφ hφc => ?_⟩
    obtain ⟨hψ, hψc⟩ := test_comp_coord_zero hφ hφc
    have h := hI _ hψ hψc
    have hT : ∀ v, IsWeakDerivative.testDeriv (Pi.single 0 1)
        (fun v : Rd 1 => φ (Rd.coord 0 v)) v = deriv φ (Rd.coord 0 v) := by
      intro v
      rw [testDeriv_single_eq_deriv (hψ.of_le h1)]
      simp only [coord_zero_single]
    simp only [hT, order_eq_apply_zero, Pi.single_eq_same, pow_one, neg_one_mul] at h
    have e1 := integral_comp_coord_zero (fun t => u t * deriv φ t)
    have e2 := integral_comp_coord_zero (fun t => w t * φ t)
    rw [e1, e2] at h
    exact h
  · rintro ⟨hu, hw, hI⟩
    refine ⟨locallyIntegrable_comp_coord_zero_iff.2 hu,
      locallyIntegrable_comp_coord_zero_iff.2 hw, fun ψ hψ hψc => ?_⟩
    obtain ⟨hφ, hφc⟩ := test_comp_single hψ hψc
    have hψe : ∀ v, ψ v = (fun t => ψ (EuclideanSpace.single (0 : Fin 1) t)) (Rd.coord 0 v) :=
      fun v => by simp only [single_coord_zero]
    have hT : ∀ v, IsWeakDerivative.testDeriv (Pi.single 0 1) ψ v =
        deriv (fun t => ψ (EuclideanSpace.single (0 : Fin 1) t)) (Rd.coord 0 v) :=
      fun v => testDeriv_single_eq_deriv (hψ.of_le h1) v
    simp only [hT, order_eq_apply_zero, Pi.single_eq_same, pow_one, neg_one_mul]
    have e2 : ∫ x, w (Rd.coord 0 x) * ψ x = ∫ x, w (Rd.coord 0 x) *
        (fun t => ψ (EuclideanSpace.single (0 : Fin 1) t)) (Rd.coord 0 x) :=
      integral_congr_ae (Eventually.of_forall fun x => by
        simp only [single_coord_zero])
    have e1 := integral_comp_coord_zero
      (fun t => u t * deriv (fun t => ψ (EuclideanSpace.single (0 : Fin 1) t)) t)
    have e3 := integral_comp_coord_zero
      (fun t => w t * (fun t => ψ (EuclideanSpace.single (0 : Fin 1) t)) t)
    rw [e2, e1, e3]
    exact hI _ hφ hφc

/-! ### D3. Locally absolutely continuous functions (⇐) -/

/-! ### D4. Zero weak derivative (du Bois-Reymond) -/

/-! ### D5. The primitive `P(t) = ∫_0^t g` (⇒) -/

end dimOne

end WeakPathwiseIto
