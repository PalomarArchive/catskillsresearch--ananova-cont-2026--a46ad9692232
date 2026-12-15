/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache-2.0 license as described in file LICENSE.
-/
module

public import Mathlib
public import WeakPathwiseIto.Occupation.Remark45
public import WeakPathwiseIto.Main.Remark54DimOne
public import WeakPathwiseIto.Main.SmoothItoAt
public import WeakPathwiseIto.Sobolev.WeakDerivReal

/-!
# Remark 4.5 (v3), `d = 1`: left sums and covariation sums

For `F ∈ W^2_{ω,π}` on the line, the integral and the covariation of Theorem 5.1 are the usual
limits of the left Riemann sums and of the covariation sums along `π`, formed with the classical
derivative of the continuous representative (`W^{2,1}(ℝ) ⊂ C^1(ℝ)`).

The proof follows the paper: with `H = F - F_m`, each completed increment from `a` to `b`
contributes at most `|b - a| ∫_{a∧b}^{a∨b} |H''|`, which is bounded by the one-dimensional
increment density `|u - a| + |u - b| ≥ |b - a|` integrated against `|H''|`; the single
straddling increment at `t` is bounded by `osc(ω, π_n) ∫_{-R}^{R} |H''|` and vanishes by (6);
then `limsup_n` and `m → ∞` in (8).
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace WeakPathwiseIto

namespace remark_4_5

open remark_5_4.dim_one

variable {T : ℝ}

/-! ### Calculus on the line -/

/-- **Subgoal** (Remark 4.5, `W^{2,1}(ℝ) ⊂ C^1(ℝ)`): a continuous `f` with weak derivative `g`
whose weak derivative is `h` (all locally integrable) is differentiable, with a continuous
derivative `G` satisfying `G(y) - G(x) = ∫_x^y h`. -/
theorem exists_hasDerivAt_of_weak {f g h : ℝ → ℝ} (hfc : Continuous f)
    (hg : LocallyIntegrable g) (hh : LocallyIntegrable h)
    (h1 : ∀ φ : ℝ → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ → HasCompactSupport φ →
      ∫ x, f x * deriv φ x = -∫ x, g x * φ x)
    (h2 : ∀ φ : ℝ → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ → HasCompactSupport φ →
      ∫ x, g x * deriv φ x = -∫ x, h x * φ x) :
    ∃ G : ℝ → ℝ, Continuous G ∧ (∀ u, HasDerivAt f (G u) u) ∧
      ∀ x y, G y - G x = ∫ s in x..y, h s := by
  have hI : ∀ a b, IntervalIntegrable h volume a b := fun a b =>
    (hh.integrableOn_isCompact isCompact_uIcc).intervalIntegrable
  obtain ⟨c, hc⟩ := weakDerivReal.ae_eq_const_add_primitive hg hh h2
  set G : ℝ → ℝ := fun x => c + ∫ s in (0 : ℝ)..x, h s with hG
  have hGc : Continuous G := continuous_const.add (intervalIntegral.continuous_primitive hI 0)
  have h1' : ∀ φ : ℝ → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ → HasCompactSupport φ →
      ∫ x, f x * deriv φ x = -∫ x, G x * φ x := fun φ hφ hφc => by
    rw [h1 φ hφ hφc]
    congr 1
    exact integral_congr_ae (hc.mono fun x hx => by simp only [hx, hG])
  obtain ⟨c', hc'⟩ := weakDerivReal.ae_eq_const_add_primitive hfc.locallyIntegrable
    hGc.locallyIntegrable h1'
  have hfeq : f = fun x => c' + ∫ s in (0 : ℝ)..x, G s :=
    (Continuous.ae_eq_iff_eq volume hfc (continuous_const.add
      (intervalIntegral.continuous_primitive (fun a b => hGc.intervalIntegrable a b) 0))).1 hc'
  refine ⟨G, hGc, fun u => ?_, fun x y => ?_⟩
  · rw [hfeq]
    exact ((hGc.integral_hasStrictDerivAt 0 u).hasDerivAt).const_add c'
  · simp only [hG]
    rw [add_sub_add_left_eq_sub, intervalIntegral.integral_interval_sub_left (hI 0 y) (hI 0 x)]

/-- **Subgoal** (Remark 4.5, first increment estimate): if `G(y) - G(x) = ∫_x^y k` then
`|G(b) - G(a)| ≤ ∫_{a∧b}^{a∨b} |k|`. -/
theorem abs_sub_le_integral {Dp k : ℝ → ℝ} (hk : LocallyIntegrable k)
    (hDp : ∀ x y, Dp y - Dp x = ∫ s in x..y, k s) (a b : ℝ) :
    |Dp b - Dp a| ≤ ∫ s in uIcc a b, ‖k s‖ := by
  rw [hDp a b, ← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_integral_norm_uIoc (f := k)).trans ?_
  exact setIntegral_mono_set (hk.integrableOn_isCompact isCompact_uIcc).norm
    (Eventually.of_forall fun _ => norm_nonneg _) uIoc_subset_uIcc.eventuallyLE

/-- **Subgoal** (Remark 4.5, second increment estimate): if `D' = Dp` is continuous with
`Dp(y) - Dp(x) = ∫_x^y k`, then `|D(b) - D(a) - Dp(a)(b - a)| ≤ |b - a| ∫_{a∧b}^{a∨b} |k|`. -/
theorem abs_taylor_le {D Dp k : ℝ → ℝ} (hD : ∀ u, HasDerivAt D (Dp u) u) (hDpc : Continuous Dp)
    (hk : LocallyIntegrable k) (hDp : ∀ x y, Dp y - Dp x = ∫ s in x..y, k s) (a b : ℝ) :
    |D b - D a - Dp a * (b - a)| ≤ |b - a| * ∫ s in uIcc a b, ‖k s‖ := by
  have hFTC : ∫ s in a..b, Dp s = D b - D a :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hD u) (hDpc.intervalIntegrable a b)
  have heq : D b - D a - Dp a * (b - a) = ∫ s in a..b, (Dp s - Dp a) := by
    rw [intervalIntegral.integral_sub (hDpc.intervalIntegrable a b) intervalIntegrable_const,
      hFTC, intervalIntegral.integral_const, smul_eq_mul]
    ring
  rw [heq, ← Real.norm_eq_abs, mul_comm]
  refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs => ?_
  rw [Real.norm_eq_abs]
  refine (abs_sub_le_integral hk hDp a s).trans ?_
  exact setIntegral_mono_set (hk.integrableOn_isCompact isCompact_uIcc).norm
    (Eventually.of_forall fun _ => norm_nonneg _)
    (uIcc_subset_uIcc left_mem_uIcc (uIoc_subset_uIcc hs)).eventuallyLE

/-! ### `W^{2,1}` on `ℝ^1` -/

/-- **Subgoal** (Remark 4.5, `F'' = (F')'`): if `D^{e_0} F = g` and `D^{2 e_0} F = h` weakly
on `ℝ^1`, then `D^{e_0} g = h` weakly. -/
theorem isWeakDerivative_deriv {F g h : Rd 1 → ℝ} (hg : IsWeakDerivative (Pi.single 0 1) F g)
    (hh : IsWeakDerivative (Pi.single 0 1 + Pi.single 0 1) F h) :
    IsWeakDerivative (Pi.single 0 1) g h := by
  refine ⟨hg.2.1, hh.2.1, fun φ hφ hφc => ?_⟩
  set ψ : Rd 1 → ℝ := fun y => fderiv ℝ φ y (Rd.basisVec 0) with hψdef
  have hψ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ :=
    (hφ.fderiv_right (m := ((⊤ : ℕ∞) : WithTop ℕ∞)) (by simp)).clm_apply contDiff_const
  have hψc : HasCompactSupport ψ := hφc.fderiv_apply (𝕜 := ℝ) _
  have h1 := hg.2.2 ψ hψ hψc
  have h2 := hh.2.2 φ hφ hφc
  have e1 : ∀ x, IsWeakDerivative.testDeriv (Pi.single 0 1) ψ x =
      IsWeakDerivative.testDeriv (Pi.single 0 1 + Pi.single 0 1) φ x := fun x => by
    rw [theorem_2_1_first.testDeriv_single, PathwiseSobolevSpace.testDeriv_single_add_single hφ]
  have e2 : ∀ x, IsWeakDerivative.testDeriv (Pi.single 0 1) φ x = ψ x := fun x =>
    theorem_2_1_first.testDeriv_single φ (0 : Fin 1) x
  have o1 : IsWeakDerivative.order (Pi.single 0 1 : Fin 1 → ℕ) = 1 := by
    simp [IsWeakDerivative.order]
  have o2 : IsWeakDerivative.order (Pi.single 0 1 + Pi.single 0 1 : Fin 1 → ℕ) = 2 := by
    simp [IsWeakDerivative.order]
  simp only [e1, o1] at h1
  simp only [o2] at h2
  simp only [e2, o1]
  rw [h1] at h2
  linarith

/-- **Subgoal** (Remark 4.5, `W^{2,1}(ℝ) ⊂ C^1(ℝ)`): a continuous `F ∈ W^{2,1}(ℝ^1)` with weak
Hessian `H` is differentiable along the line with a continuous derivative `G`,
`G(y) - G(x) = ∫_x^y F''` (so `F'` is absolutely continuous), and `∇F(v) = G(v⁰) e_0`. -/
theorem exists_deriv {F : Rd 1 → ℝ} (hF : MemW 2 1 F) (hFc : Continuous F)
    {H : Rd 1 → (Rd 1 →L[ℝ] Rd 1)} (hH : IsWeakHessian F H) :
    ∃ G : ℝ → ℝ, Continuous G ∧
      (∀ u, HasDerivAt (fun t => F (EuclideanSpace.single 0 t)) (G u) u) ∧
      (∀ x y, G y - G x =
        ∫ s in x..y, Rd.coord 0 (H (EuclideanSpace.single 0 s) (Rd.basisVec 0))) ∧
      LocallyIntegrable (fun s => Rd.coord 0 (H (EuclideanSpace.single 0 s) (Rd.basisVec 0))) ∧
      ∀ v, gradient F v = G (Rd.coord 0 v) • Rd.basisVec 0 := by
  obtain ⟨g, hg, -⟩ := hF.2 (Pi.single 0 1) (by simp [IsWeakDerivative.order])
  have hgh := isWeakDerivative_deriv hg (hH 0 0)
  have hw1 : IsWeakDerivative (Pi.single (0 : Fin 1) 1)
      (fun v => (fun t => F (EuclideanSpace.single (0 : Fin 1) t)) (Rd.coord 0 v))
      (fun v => (fun t => g (EuclideanSpace.single (0 : Fin 1) t)) (Rd.coord 0 v)) := by
    simp only [single_coord_zero]; exact hg
  have hw2 : IsWeakDerivative (Pi.single (0 : Fin 1) 1)
      (fun v => (fun t => g (EuclideanSpace.single (0 : Fin 1) t)) (Rd.coord 0 v))
      (fun v => (fun t => Rd.coord 0 (H (EuclideanSpace.single (0 : Fin 1) t) (Rd.basisVec 0)))
        (Rd.coord 0 v)) := by
    simp only [single_coord_zero]; exact hgh
  obtain ⟨-, hgl, h1⟩ := (isWeakDerivative_single_iff
    (u := fun t => F (EuclideanSpace.single (0 : Fin 1) t))
    (w := fun t => g (EuclideanSpace.single (0 : Fin 1) t))).1 hw1
  obtain ⟨-, hhl, h2⟩ := (isWeakDerivative_single_iff
    (u := fun t => g (EuclideanSpace.single (0 : Fin 1) t))
    (w := fun t => Rd.coord 0 (H (EuclideanSpace.single (0 : Fin 1) t) (Rd.basisVec 0)))).1 hw2
  obtain ⟨G, hGc, hd, hGint⟩ :=
    exists_hasDerivAt_of_weak (hFc.comp continuous_single_zero) hgl hhl h1 h2
  have hfd : ∀ v, HasFDerivAt F (G (Rd.coord 0 v) • innerSL ℝ (Rd.basisVec (d := 1) 0)) v :=
    fun v => by
    have hE : HasFDerivAt (Rd.coord (d := 1) 0) (innerSL ℝ (Rd.basisVec (d := 1) 0)) v := by
      have := (innerSL ℝ (Rd.basisVec (d := 1) 0)).hasFDerivAt (x := v)
      convert this using 1
      funext w
      simp [Rd.coord, real_inner_comm]
    have := (hd (Rd.coord 0 v)).comp_hasFDerivAt v hE
    convert this using 1
    funext w
    simp [single_coord_zero]
  refine ⟨G, hGc, hd, hGint, hhl, fun v => ?_⟩
  refine ext_inner_right ℝ fun w => ?_
  rw [gradient, InnerProductSpace.toDual_symm_apply, (hfd v).fderiv]
  simp [Rd.coord, real_inner_comm]
  rw [real_inner_smul_right]

/-- **Subgoal** (Remark 4.5, `|⟨M e_0, e_0⟩| ≤ ‖M‖`). -/
theorem abs_coord_apply_le (M : Rd 1 →L[ℝ] Rd 1) : |Rd.coord 0 (M (Rd.basisVec 0))| ≤ ‖M‖ := by
  have h1 : ‖Rd.basisVec (d := 1) 0‖ = 1 := by simp [Rd.basisVec]
  calc |Rd.coord 0 (M (Rd.basisVec 0))| ≤ ‖M (Rd.basisVec 0)‖ * ‖Rd.basisVec (d := 1) 0‖ :=
        abs_real_inner_le_norm _ _
    _ ≤ ‖M‖ * ‖Rd.basisVec (d := 1) 0‖ * ‖Rd.basisVec (d := 1) 0‖ := by
        gcongr; exact M.le_opNorm _
    _ = ‖M‖ := by rw [h1, mul_one, mul_one]

/-! ### Sums along a partition in `d = 1` -/

/-- **Subgoal** (Remark 4.5, left sums in `d = 1`): with `∇F(v) = G(v⁰) e_0`, the left sum is
`∑_k G(a_k)(b_k - a_k)`, `a_k = ω(t_k ∧ t)⁰`, `b_k = ω(t_{k+1} ∧ t)⁰`. -/
theorem riemannSum_eq_of_gradient {F : Rd 1 → ℝ} {G : ℝ → ℝ}
    (hgrad : ∀ v, gradient F v = G (Rd.coord 0 v) • Rd.basisVec 0) (p : Partition T)
    (ω : ℝ → Rd 1) (t : ℝ) :
    follmerIntegral.riemannSum p (gradient F) ω t = ∑ k : Fin p.m,
      G (Rd.coord 0 (ω (min (p.left k) t))) *
        (Rd.coord 0 (ω (min (p.right k) t)) - Rd.coord 0 (ω (min (p.left k) t))) := by
  unfold follmerIntegral.riemannSum
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hgrad]
  simp [Rd.coord, inner_sub_right, real_inner_comm, real_inner_smul_right]
  ring

/-- **Subgoal** (Remark 4.5, covariation sums in `d = 1`): with `∇F(v) = G(v⁰) e_0`, the
covariation sum is `∑_k (G(b_k) - G(a_k))(b_k - a_k)`. -/
theorem covSum_eq_of_gradient {F : Rd 1 → ℝ} {G : ℝ → ℝ}
    (hgrad : ∀ v, gradient F v = G (Rd.coord 0 v) • Rd.basisVec 0) (p : Partition T)
    (ω : ℝ → Rd 1) (t : ℝ) :
    pathwiseCovariation.riemannSum p (gradient F) ω t = ∑ k : Fin p.m,
      (G (Rd.coord 0 (ω (min (p.right k) t))) - G (Rd.coord 0 (ω (min (p.left k) t)))) *
        (Rd.coord 0 (ω (min (p.right k) t)) - Rd.coord 0 (ω (min (p.left k) t))) := by
  unfold pathwiseCovariation.riemannSum
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hgrad, hgrad, ← sub_smul]
  simp [Rd.coord, inner_sub_right, real_inner_comm, real_inner_smul_right]
  ring

/-- **Subgoal** (Remark 4.5, the single truncated increment): at most one interval of a partition
straddles `t`. -/
theorem card_straddle_le_one (p : Partition T) (t : ℝ) :
    (Finset.univ.filter (fun k : Fin p.m => p.left k < t ∧ t < p.right k)).card ≤ 1 := by
  refine Finset.card_le_one.2 fun k hk k' hk' => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk hk'
  by_contra hne
  have key : ∀ i j : Fin p.m, i < j → p.right i ≤ p.left j := fun i j hij => by
    simp only [Partition.right, Partition.left]
    refine p.strictMono.monotone ?_
    rw [Fin.le_def]
    simp only [Fin.val_succ, Fin.val_castSucc]
    exact Fin.lt_def.1 hij
  rcases lt_or_gt_of_ne hne with h | h
  · linarith [key _ _ h, hk.2, hk'.1]
  · linarith [key _ _ h, hk.1, hk'.2]

/-- **Subgoal** (Remark 4.5, increment estimate in `L^1` form). -/
theorem enorm_le_lintegral {k : ℝ → ℝ} (hk : LocallyIntegrable k) {φ : ℝ → ℝ → ℝ}
    (hφ : ∀ a b, |φ a b| ≤ |b - a| * ∫ s in uIcc a b, ‖k s‖) (a b : ℝ) :
    ‖φ a b‖ₑ ≤ ENNReal.ofReal |b - a| * ∫⁻ s in uIcc a b, ‖k s‖ₑ := by
  have hint : IntegrableOn k (uIcc a b) := hk.integrableOn_isCompact isCompact_uIcc
  rw [Real.enorm_eq_ofReal_abs, ← ofReal_integral_norm_eq_lintegral_enorm hint,
    ← ENNReal.ofReal_mul (abs_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (hφ a b)

/-- **Subgoal** (Remark 4.5, completed increments): the sum over completed increments is bounded
by `∫ |k(u)| 𝓛^{π_n}_ω(u) du`, since the one-dimensional increment density
`|u - a| + |u - b|` dominates `|b - a|` on `[a ∧ b, a ∨ b]`. -/
theorem sum_completed_le (p : Partition T) (ω : ℝ → Rd 1) {k : ℝ → ℝ} (hk : LocallyIntegrable k)
    {φ : ℝ → ℝ → ℝ} (hφ : ∀ a b, |φ a b| ≤ |b - a| * ∫ s in uIcc a b, ‖k s‖)
    (s : Finset (Fin p.m)) :
    ∑ j ∈ s, ‖φ (Rd.coord 0 (ω (p.left j))) (Rd.coord 0 (ω (p.right j)))‖ₑ ≤
      ∫⁻ x, ‖k x‖ₑ *
        ENNReal.ofReal (discreteOccupationDensity p ω (EuclideanSpace.single 0 x)) := by
  set A : Fin p.m → ℝ := fun j => Rd.coord 0 (ω (p.left j)) with hA
  set B : Fin p.m → ℝ := fun j => Rd.coord 0 (ω (p.right j)) with hB
  set I : Fin p.m → ℝ → ℝ≥0∞ := fun j => (uIcc (A j) (B j)).indicator
    (fun x => ‖k x‖ₑ * ENNReal.ofReal |B j - A j|) with hI
  have h1 : ∀ j, ‖φ (A j) (B j)‖ₑ ≤ ∫⁻ x, I j x := fun j => by
    rw [hI, lintegral_indicator measurableSet_uIcc, lintegral_mul_const' _ _ ENNReal.ofReal_ne_top,
      mul_comm]
    exact enorm_le_lintegral hk hφ _ _
  have hmeas : ∀ j ∈ s, AEMeasurable (I j) volume := fun j _ =>
    (hk.aestronglyMeasurable.enorm.mul_const _).indicator measurableSet_uIcc
  have hpt : ∀ j x, I j x ≤ ‖k x‖ₑ * ENNReal.ofReal
      (discreteOccupationDensity.piece (ω (p.left j)) (ω (p.right j)) (EuclideanSpace.single 0 x)) :=
    fun j x => by
    by_cases hx : x ∈ uIcc (A j) (B j)
    · have hx' : x ∈ Icc (min (A j) (B j)) (max (A j) (B j)) := by
        rw [Set.mem_uIcc] at hx
        rw [mem_Icc, min_le_iff, le_max_iff]
        rcases hx with h | h
        · exact ⟨Or.inl h.1, Or.inr h.2⟩
        · exact ⟨Or.inr h.1, Or.inl h.2⟩
      simp only [hI]
      rw [indicator_of_mem hx, discreteOccupationDensity.piece_one, coord_zero_single,
        indicator_of_mem hx']
      gcongr
      have := abs_sub_le (B j) x (A j)
      rw [abs_sub_comm (B j) x] at this
      simp only [hA, hB] at this ⊢
      linarith
    · simp only [hI]
      rw [indicator_of_notMem hx]
      exact zero_le
  calc ∑ j ∈ s, ‖φ (A j) (B j)‖ₑ ≤ ∑ j ∈ s, ∫⁻ x, I j x := Finset.sum_le_sum fun j _ => h1 j
    _ = ∫⁻ x, ∑ j ∈ s, I j x := (lintegral_finsetSum' s hmeas).symm
    _ ≤ _ := lintegral_mono fun x => by
      calc ∑ j ∈ s, I j x ≤ ∑ j ∈ s, ‖k x‖ₑ * ENNReal.ofReal (discreteOccupationDensity.piece
              (ω (p.left j)) (ω (p.right j)) (EuclideanSpace.single 0 x)) :=
            Finset.sum_le_sum fun j _ => hpt j x
        _ ≤ ∑ j, ‖k x‖ₑ * ENNReal.ofReal (discreteOccupationDensity.piece
              (ω (p.left j)) (ω (p.right j)) (EuclideanSpace.single 0 x)) :=
            Finset.sum_le_sum_of_subset (Finset.subset_univ s)
        _ = _ := by
          rw [← Finset.mul_sum, ← ENNReal.ofReal_sum_of_nonneg
            (fun j _ => discreteOccupationDensity.piece_nonneg _ _ _)]
          rfl

/-- **Subgoal** (Remark 4.5, the truncated increment): the straddling increment at `t` is
bounded by `osc(ω, π_n) ∫_{-R}^{R} |k|`. -/
theorem sum_straddle_le {ω : ℝ → Rd 1} (hω : ContinuousOn ω (Icc 0 T)) (p : Partition T)
    {k : ℝ → ℝ} (hk : LocallyIntegrable k) {R : ℝ}
    (hR : ∀ s ∈ Icc 0 T, |Rd.coord 0 (ω s)| ≤ R)
    {φ : ℝ → ℝ → ℝ} (hφ : ∀ a b, |φ a b| ≤ |b - a| * ∫ s in uIcc a b, ‖k s‖) {t : ℝ}
    (ht : t ∈ Icc 0 T) :
    ∑ j ∈ Finset.univ.filter (fun j : Fin p.m => p.left j < t ∧ t < p.right j),
        ‖φ (Rd.coord 0 (ω (p.left j))) (Rd.coord 0 (ω t))‖ₑ ≤
      ENNReal.ofReal (pathOscillation ω p) * ∫⁻ s in Icc (-R) R, ‖k s‖ₑ := by
  refine (Finset.sum_le_card_nsmul _ _
    (ENNReal.ofReal (pathOscillation ω p) * ∫⁻ s in Icc (-R) R, ‖k s‖ₑ) fun j hj => ?_).trans ?_
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    refine (enorm_le_lintegral hk hφ _ _).trans
      (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) (lintegral_mono_set ?_))
    · have := proposition_3_1.norm_sub_left_le hω p j ⟨hj.1.le, hj.2.le⟩
      rw [Rd.norm_one_eq] at this
      simpa [Rd.coord, inner_sub_left] using this
    · exact Set.uIcc_subset_Icc (abs_le.1 (hR _ (p.t_mem _))) (abs_le.1 (hR t ht))
  · calc _ ≤ 1 • (ENNReal.ofReal (pathOscillation ω p) * ∫⁻ s in Icc (-R) R, ‖k s‖ₑ) :=
          nsmul_le_nsmul_left (zero_le) (card_straddle_le_one p t)
      _ = _ := one_nsmul _

/-- **Subgoal** (Remark 4.5, sum over all increments): for `φ` vanishing on the diagonal and
bounded by `|b - a| ∫_{a∧b}^{a∨b} |k|`, the stopped sum along `p` is bounded by
`∫ |k| 𝓛^p_ω + osc(ω, p) ∫_{-R}^{R} |k|`. -/
theorem enorm_stopped_sum_le {ω : ℝ → Rd 1} (hω : ContinuousOn ω (Icc 0 T)) (p : Partition T)
    {k : ℝ → ℝ} (hk : LocallyIntegrable k) {R : ℝ}
    (hR : ∀ s ∈ Icc 0 T, |Rd.coord 0 (ω s)| ≤ R)
    (φ : ℝ → ℝ → ℝ) (hφ0 : ∀ a, φ a a = 0)
    (hφ : ∀ a b, |φ a b| ≤ |b - a| * ∫ s in uIcc a b, ‖k s‖) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ‖∑ j : Fin p.m,
        φ (Rd.coord 0 (ω (min (p.left j) t))) (Rd.coord 0 (ω (min (p.right j) t)))‖ₑ ≤
      (∫⁻ s, ‖k s‖ₑ *
          ENNReal.ofReal (discreteOccupationDensity p ω (EuclideanSpace.single 0 s))) +
        ENNReal.ofReal (pathOscillation ω p) * ∫⁻ s in Icc (-R) R, ‖k s‖ₑ := by
  have hsplit := theorem_5_1.ito_at.stopped_sum_eq p
    (fun v w => φ (Rd.coord 0 v) (Rd.coord 0 w)) (fun v => hφ0 _) ω t
  rw [hsplit]
  exact (enorm_add_le _ _).trans (add_le_add
    ((enorm_sum_le _ _).trans (sum_completed_le p ω hk hφ _))
    ((enorm_sum_le _ _).trans (sum_straddle_le hω p hk hR hφ ht)))

/-- **Subgoal** (Remark 4.5, from `ℝ` back to `ℝ^1`): if `|f(s)| ≤ ‖M(s e_0)‖` then
`∫_ℝ |f| 𝓛 ≤ ∫_{ℝ^1} ‖M‖ 𝓛`. -/
theorem lintegral_line_le (p : Partition T) (ω : ℝ → Rd 1) {f : ℝ → ℝ}
    {M : Rd 1 → (Rd 1 →L[ℝ] Rd 1)} (hf : ∀ s, |f s| ≤ ‖M (EuclideanSpace.single 0 s)‖) :
    ∫⁻ s, ‖f s‖ₑ * ENNReal.ofReal (discreteOccupationDensity p ω (EuclideanSpace.single 0 s)) ≤
      ∫⁻ x, ‖M x‖ₑ * ENNReal.ofReal (discreteOccupationDensity p ω x) := by
  rw [← measurePreserving_coord_zero.lintegral_comp_emb measurableEmbedding_coord_zero]
  refine lintegral_mono fun x => ?_
  simp only [single_coord_zero]
  gcongr
  rw [enorm_le_iff_norm_le, Real.norm_eq_abs]
  simpa [single_coord_zero] using hf (Rd.coord 0 x)

/-- **Subgoal** (Remark 4.5, the `limsup_n`, then `m → ∞` argument). -/
theorem tendsto_of_approx {x : ℕ → ℝ} {y : ℕ → ℕ → ℝ} {Y c : ℕ → ℝ} {L : ℝ}
    {a b : ℕ → ℕ → ℝ≥0∞}
    (hy : ∀ m, 1 ≤ m → Tendsto (y m) atTop (𝓝 (Y m))) (hY : Tendsto Y atTop (𝓝 L))
    (hc : Tendsto c atTop (𝓝 0))
    (ha : Tendsto (fun m => limsup (a m) atTop) atTop (𝓝 0))
    (hb : ∀ m, 1 ≤ m → Tendsto (b m) atTop (𝓝 0))
    (hxy : ∀ m, 1 ≤ m → ∀ n, ‖x n - y m n - c m‖ₑ ≤ a m n + b m n) :
    Tendsto x atTop (𝓝 L) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  set δ := ε / 5 with hδ
  have hδ0 : 0 < δ := by positivity
  have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal δ := ENNReal.ofReal_pos.2 hδ0
  obtain ⟨m, ⟨⟨hm1, hm2⟩, hm3⟩, hm4⟩ :=
    (((Metric.tendsto_nhds.1 hY δ hδ0).and (Metric.tendsto_nhds.1 hc δ hδ0)).and
      ((ha.eventually (gt_mem_nhds hpos)))).and (eventually_ge_atTop 1) |>.exists
  have e1 : ∀ᶠ n in atTop, a m n < ENNReal.ofReal δ := eventually_lt_of_limsup_lt hm3
  have e2 : ∀ᶠ n in atTop, b m n < ENNReal.ofReal δ := (hb m hm4).eventually (gt_mem_nhds hpos)
  have e3 := Metric.tendsto_nhds.1 (hy m hm4) δ hδ0
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((e1.and e2).and e3)
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨⟨ha', hb'⟩, hy'⟩ := hN n hn
  have hlt : ‖x n - y m n - c m‖ₑ < ENNReal.ofReal (2 * δ) := by
    calc _ ≤ a m n + b m n := hxy m hm4 n
      _ < ENNReal.ofReal δ + ENNReal.ofReal δ := ENNReal.add_lt_add ha' hb'
      _ = ENNReal.ofReal (2 * δ) := by rw [← ENNReal.ofReal_add hδ0.le hδ0.le]; ring_nf
  rw [Real.enorm_eq_ofReal_abs, ENNReal.ofReal_lt_ofReal_iff (by positivity)] at hlt
  rw [Real.dist_eq] at hm1 hm2 hy' ⊢
  rw [sub_zero] at hm2
  rw [abs_lt] at hlt hm1 hm2 hy' ⊢
  constructor <;> linarith

end remark_4_5

variable {T : ℝ} {π : ℕ → Partition T} {ω : ℝ → Rd 1}

open remark_5_4.dim_one in
/-- **Remark 4.5** (one-dimensional case, left sums and covariation sums). For `d = 1` and
`F ∈ W^2_{ω,π}` (continuous representative, `W^{2,1}(ℝ) ⊂ C^1(ℝ)`, so `∇F = F'` is the classical
derivative), the integral and covariation of Theorem 5.1 agree with the usual limits of left sums and
covariation sums along `π`: for `t ∈ [0,T]`,
`∑_k F'(ω(t_k ∧ t))(ω(t_{k+1} ∧ t) - ω(t_k ∧ t)) → ∫_0^t ∇F(ω) d^π ω` and
`∑_k (F'(ω(t_{k+1} ∧ t)) - F'(ω(t_k ∧ t)))(ω(t_{k+1} ∧ t) - ω(t_k ∧ t)) → [∇F(ω), ω]_π(t)`. -/
theorem remark_4_5_left_sums (hω : ContinuousOn ω (Icc 0 T)) (hQV : HasQuadraticVariation π ω)
    (hosc : pathOscillation.Vanishes ω π) {F : Rd 1 → ℝ} (hF : F ∈ PathwiseSobolevSpace π ω)
    (hFc : Continuous F) {H : Rd 1 → (Rd 1 →L[ℝ] Rd 1)} (hH : IsWeakHessian F H)
    (A : ApproximatingSequence π ω (preciseRepresentative F) H) (t : ℝ) (ht : t ∈ Icc 0 T) :
    Tendsto (fun n => follmerIntegral.riemannSum (π n) (gradient F) ω t) atTop
        (𝓝 (weakPathwiseIntegral A t)) ∧
      Tendsto (fun n => pathwiseCovariation.riemannSum (π n) (gradient F) ω t) atTop
        (𝓝 (weakCovariation A t)) := by
  obtain ⟨R, hR⟩ : ∃ R, ∀ s ∈ Icc 0 T, |Rd.coord 0 (ω s)| ≤ R := by
    obtain ⟨C, hC⟩ := (isCompact_Icc.image_of_continuousOn hω).isBounded.exists_norm_le
    exact ⟨C, fun s hs => by rw [← Rd.norm_one_eq]; exact hC _ (mem_image_of_mem ω hs)⟩
  obtain ⟨G, hGc, hGd, hGi, hkl, hGg⟩ := remark_4_5.exists_deriv hF.1 hFc hH
  set S : ℝ → Rd 1 := fun s => EuclideanSpace.single (0 : Fin 1) s with hS
  set M : ℕ → Rd 1 → (Rd 1 →L[ℝ] Rd 1) := fun m x => smoothHessian (A.seq m) x - H x with hM
  set kd : ℕ → ℝ → ℝ := fun m s => -Rd.coord 0 (M m (S s) (Rd.basisVec 0)) with hkd
  set a : ℕ → ℕ → ℝ≥0∞ := fun m n =>
    ∫⁻ x, ‖M m x‖ₑ * ENNReal.ofReal (discreteOccupationDensity (π n) ω x) with ha
  set b : ℕ → ℕ → ℝ≥0∞ := fun m n =>
    ENNReal.ofReal (pathOscillation ω (π n)) * ∫⁻ s in Icc (-R) R, ‖kd m s‖ₑ with hb
  have hdata : ∀ m, 1 ≤ m → ∃ Gm : ℝ → ℝ, Continuous Gm ∧
      (∀ u, HasDerivAt (fun s => A.seq m (S s)) (Gm u) u) ∧
      (∀ x y, (G y - Gm y) - (G x - Gm x) = ∫ s in x..y, kd m s) ∧
      LocallyIntegrable (kd m) ∧ ∀ v, gradient (A.seq m) v = Gm (Rd.coord 0 v) • Rd.basisVec 0 := by
    intro m hm1
    have hsm : ContDiff ℝ 2 (A.seq m) := by exact_mod_cast (A.smooth m hm1).1
    obtain ⟨Gm, hGmc, hGmd, hGmi, hkml, hGmg⟩ := remark_4_5.exists_deriv (A.sobolev m hm1)
      hsm.continuous (PathwiseSobolevSpace.isWeakHessian_smoothHessian hsm)
    have hkeq : kd m = fun s => Rd.coord 0 (H (S s) (Rd.basisVec 0)) -
        Rd.coord 0 (smoothHessian (A.seq m) (S s) (Rd.basisVec 0)) := by
      funext s
      simp [hkd, hM, Rd.coord, inner_sub_left]
    refine ⟨Gm, hGmc, hGmd, fun x y => ?_, ?_, hGmg⟩
    · rw [hkeq, intervalIntegral.integral_sub
        ((hkl.integrableOn_isCompact isCompact_uIcc).intervalIntegrable)
        ((hkml.integrableOn_isCompact isCompact_uIcc).intervalIntegrable), ← hGi x y, ← hGmi x y]
      ring
    · rw [hkeq]; exact hkl.sub hkml
  have hfin : ∀ m, 1 ≤ m → ∫⁻ s in Icc (-R) R, ‖kd m s‖ₑ ≠ ⊤ := fun m hm1 => by
    obtain ⟨-, -, -, -, hkdl, -⟩ := hdata m hm1
    exact ((hkdl.integrableOn_isCompact isCompact_Icc).2).ne
  have hbt : ∀ m, 1 ≤ m → Tendsto (b m) atTop (𝓝 0) := fun m hm1 => by
    have h0 : Tendsto (fun n => ENNReal.ofReal (pathOscillation ω (π n))) atTop (𝓝 0) := by
      simpa using ENNReal.tendsto_ofReal hosc
    simpa using ENNReal.Tendsto.mul_const h0 (Or.inr (hfin m hm1))
  have hat : Tendsto (fun m => limsup (a m) atTop) atTop (𝓝 0) := A.tendsto_hessian
  have hline : ∀ m n, ∫⁻ s, ‖kd m s‖ₑ *
      ENNReal.ofReal (discreteOccupationDensity (π n) ω (EuclideanSpace.single 0 s)) ≤ a m n :=
    fun m n => remark_4_5.lintegral_line_le (π n) ω fun s => by
      rw [hkd, abs_neg]; exact remark_4_5.abs_coord_apply_le _
  have hTh := theorem_5_1_tendsto hω hQV hosc hF hH A t ht
  constructor
  · -- left sums
    refine remark_4_5.tendsto_of_approx (y := fun m n =>
        follmerIntegral.riemannSum (π n) (gradient (A.seq m)) ω t)
      (Y := fun m => follmerIntegral π (gradient (A.seq m)) ω t)
      (c := fun m => (F (ω t) - A.seq m (ω t)) - (F (ω 0) - A.seq m (ω 0))) (a := a) (b := b)
      (fun m hm1 => ?_) hTh.1 ?_ hat hbt ?_
    · have h := theorem_5_1.ito_at hω hQV hosc (A.smooth m hm1) ht
      show Tendsto _ atTop (𝓝 (limUnder atTop _))
      rw [h.limUnder_eq]; exact h
    · have h1 := A.tendsto_path t ht
      have h0 := A.tendsto_path 0 ⟨le_rfl, ht.1.trans ht.2⟩
      rw [preciseRepresentative.eq_of_continuous hFc] at h1 h0
      simpa using ((tendsto_const_nhds (x := F (ω t))).sub h1).sub
        ((tendsto_const_nhds (x := F (ω 0))).sub h0)
    · intro m hm1 n
      obtain ⟨Gm, hGmc, hGmd, hDp, hkdl, hGmg⟩ := hdata m hm1
      set D : ℝ → ℝ := fun s => F (S s) - A.seq m (S s) with hD
      have hDd : ∀ u, HasDerivAt D (G u - Gm u) u := fun u => (hGd u).sub (hGmd u)
      have hφ := remark_4_5.abs_taylor_le hDd (hGc.sub hGmc) hkdl hDp
      have hsum := remark_4_5.enorm_stopped_sum_le hω (π n) hkdl hR
        (fun x y => D y - D x - (G x - Gm x) * (y - x)) (fun _ => by ring) hφ ht
      have htel := theorem_5_1.ito_at.sub_eq_sum_stopped (π n) (fun v => D (Rd.coord 0 v)) ω ht
      simp only [hD, hS, single_coord_zero] at htel
      have heq : follmerIntegral.riemannSum (π n) (gradient F) ω t -
          follmerIntegral.riemannSum (π n) (gradient (A.seq m)) ω t -
          ((F (ω t) - A.seq m (ω t)) - (F (ω 0) - A.seq m (ω 0))) =
          -∑ j : Fin (π n).m, (fun x y => D y - D x - (G x - Gm x) * (y - x))
            (Rd.coord 0 (ω (min ((π n).left j) t))) (Rd.coord 0 (ω (min ((π n).right j) t))) := by
        rw [htel, remark_4_5.riemannSum_eq_of_gradient hGg,
          remark_4_5.riemannSum_eq_of_gradient hGmg, ← Finset.sum_sub_distrib,
          ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [hD, hS, single_coord_zero]
        ring
      simp only at heq ⊢
      rw [heq, enorm_neg]
      have hbm : b m n = ENNReal.ofReal (pathOscillation ω (π n)) *
          ∫⁻ s in Icc (-R) R, ‖kd m s‖ₑ := rfl
      rw [hbm]
      exact hsum.trans (add_le_add (hline m n) le_rfl)
  · -- covariation sums
    refine remark_4_5.tendsto_of_approx (y := fun m n =>
        pathwiseCovariation.riemannSum (π n) (gradient (A.seq m)) ω t)
      (Y := fun m => pathwiseCovariation π (gradient (A.seq m)) ω t)
      (c := fun _ => 0) (a := a) (b := b) (fun m hm1 => ?_) hTh.2 tendsto_const_nhds hat hbt ?_
    · have h := proposition_3_1 hω hQV hosc
        (follmer_ito_formula.contDiffBounded_gradient (A.smooth m hm1)) t ht
      show Tendsto _ atTop (𝓝 (limUnder atTop _))
      rw [h.limUnder_eq]; exact h
    · intro m hm1 n
      obtain ⟨Gm, hGmc, hGmd, hDp, hkdl, hGmg⟩ := hdata m hm1
      have hφ : ∀ x y, |((G y - Gm y) - (G x - Gm x)) * (y - x)| ≤
          |y - x| * ∫ s in uIcc x y, ‖kd m s‖ := fun x y => by
        rw [abs_mul, mul_comm]
        exact mul_le_mul_of_nonneg_left
          (remark_4_5.abs_sub_le_integral (Dp := fun s => G s - Gm s) hkdl hDp x y) (abs_nonneg _)
      have hsum := remark_4_5.enorm_stopped_sum_le hω (π n) hkdl hR
        (fun x y => ((G y - Gm y) - (G x - Gm x)) * (y - x)) (fun _ => by ring) hφ ht
      have heq : pathwiseCovariation.riemannSum (π n) (gradient F) ω t -
          pathwiseCovariation.riemannSum (π n) (gradient (A.seq m)) ω t - 0 =
          ∑ j : Fin (π n).m, (fun x y => ((G y - Gm y) - (G x - Gm x)) * (y - x))
            (Rd.coord 0 (ω (min ((π n).left j) t))) (Rd.coord 0 (ω (min ((π n).right j) t))) := by
        rw [remark_4_5.covSum_eq_of_gradient hGg, remark_4_5.covSum_eq_of_gradient hGmg,
          sub_zero, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        ring
      rw [heq]
      have hbm : b m n = ENNReal.ofReal (pathOscillation ω (π n)) *
          ∫⁻ s in Icc (-R) R, ‖kd m s‖ₑ := rfl
      rw [hbm]
      exact hsum.trans (add_le_add (hline m n) le_rfl)

end WeakPathwiseIto
