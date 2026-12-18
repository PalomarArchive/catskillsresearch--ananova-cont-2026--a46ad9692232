/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache-2.0 license as described in file LICENSE.
-/
module

public import Mathlib
public import WeakPathwiseIto.Main.Proposition55Steps
public import WeakPathwiseIto.Main.Proposition54Steps
public import WeakPathwiseIto.Main.Definition43Subspace
public import WeakPathwiseIto.Smooth.FollmerItoFormula
public import WeakPathwiseIto.Appendix.AppendixBSmooth
public import WeakPathwiseIto.Main.SmoothItoAt

/-!
# Proposition 5.5: the covariation and left Riemann sums (steps, part 2)

Helper results for eq. (direct-covariation) of Proposition 5.5 of arXiv:2608.07365v3:

* linear algebra of weak derivatives for the differences `H_m = F - F_m`;
* the precise representative of `G - φ` for continuous `φ` at Lebesgue points of `G`;
* the smooth part: for `f ∈ C^1_b` the covariation sums over completed intervals converge
  uniformly on `[0, T]` to `[f(B), B]_π` (Proposition 3.1 pointwise, then a monotone (Pólya)
  argument, since `|⟨f(b') - f(b), b' - b⟩| ≤ K |b' - b|^2`).
* eq. (direct-integral) from eq. (direct-covariation): the smooth trapezoid errors vanish
  (`tendsto_sum_abs_trapezoid`), the straddling increment of a continuous `F(B(·))` vanishes
  uniformly (`tendstoUniformlyOn_straddle`), and the deterministic assembly
  `tendstoUniformlyOn_integral_of_trapezoid`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal RealInnerProductSpace

namespace WeakPathwiseIto

namespace proposition_5_5

variable {d : ℕ} {T : ℝ}

/-- **Subgoal** (Proposition 5.5): coordinates of the gradient. -/
theorem coord_gradient (f : Rd d → ℝ) (i : Fin d) (x : Rd d) :
    Rd.coord i (gradient f x) = fderiv ℝ f x (Rd.basisVec i) := by
  unfold Rd.coord gradient
  rw [InnerProductSpace.toDual_symm_apply]

/-- **Subgoal** (Proposition 5.5): coordinates are linear. -/
theorem coord_sub (i : Fin d) (u v : Rd d) : Rd.coord i (u - v) = Rd.coord i u - Rd.coord i v := by
  unfold Rd.coord
  rw [inner_sub_left]

/-- **Subgoal** (Proposition 5.5): expansion in the standard basis. -/
theorem sum_coord_smul (v : Rd d) : ∑ j, Rd.coord j v • Rd.basisVec j = v := by
  have hc : ∀ (i : Fin d) (u : Rd d), Rd.coord i u = u i := fun i u => by
    simp [Rd.coord, Rd.basisVec, EuclideanSpace.inner_single_right]
  ext i
  simp [hc, Rd.basisVec, Pi.single_apply]

/-- **Subgoal** (Proposition 5.5): the classical gradient of a `C^1` function is a weak gradient. -/
theorem isWeakGradient_gradient {f : Rd d → ℝ} (hf : ContDiff ℝ 1 f) :
    IsWeakGradient f (gradient f) := fun i => by
  have h := theorem_2_6.isWeakDerivative_single_of_contDiff hf i
  simp_rw [coord_gradient]
  exact h

/-- **Subgoal** (Proposition 5.5): weak derivatives of a difference. -/
theorem isWeakDerivative_sub {α : Fin d → ℕ} {f₁ f₂ g₁ g₂ : Rd d → ℝ}
    (h₁ : IsWeakDerivative α f₁ g₁) (h₂ : IsWeakDerivative α f₂ g₂) :
    IsWeakDerivative α (fun x => f₁ x - f₂ x) (fun x => g₁ x - g₂ x) := by
  have h := definition_4_3.isWeakDerivative_add h₁ (definition_4_3.isWeakDerivative_smul h₂ (-1))
  convert h using 1 <;> funext x <;> simp [sub_eq_add_neg]

/-- **Subgoal** (Proposition 5.5): `W^{k,p}` is closed under differences. -/
theorem memW_sub {k : ℕ} {p : ℝ≥0∞} {f g : Rd d → ℝ} (hf : MemW k p f) (hg : MemW k p g) :
    MemW k p (fun x => f x - g x) := by
  refine ⟨hf.1.sub hg.1, fun α hα => ?_⟩
  obtain ⟨a, ha, hap⟩ := hf.2 α hα
  obtain ⟨b, hb, hbp⟩ := hg.2 α hα
  exact ⟨fun x => a x - b x, isWeakDerivative_sub ha hb, hap.sub hbp⟩

/-- **Subgoal** (Proposition 5.5): weak gradient of a difference. -/
theorem isWeakGradient_sub {f g : Rd d → ℝ} {G G' : Rd d → Rd d} (hG : IsWeakGradient f G)
    (hG' : IsWeakGradient g G') :
    IsWeakGradient (fun x => f x - g x) (fun x => G x - G' x) := fun i => by
  have h := isWeakDerivative_sub (hG i) (hG' i)
  simp_rw [coord_sub]
  exact h

/-- **Subgoal** (Proposition 5.5): weak Hessian of a difference. -/
theorem isWeakHessian_sub {f g : Rd d → ℝ} {H H' : Rd d → (Rd d →L[ℝ] Rd d)}
    (hH : IsWeakHessian f H) (hH' : IsWeakHessian g H') :
    IsWeakHessian (fun x => f x - g x) (fun x => H x - H' x) := fun i j => by
  have h := isWeakDerivative_sub (hH i j) (hH' i j)
  simp_rw [sub_apply, coord_sub]
  exact h

/-- **Subgoal** (Proposition 5.5): at a Lebesgue point `z` of a locally integrable `g` and for
continuous `φ`, the precise representative of `g - φ` is `g̃(z) - φ(z)`. -/
theorem preciseRepresentative_sub_continuous {g φ : Rd d → ℝ} (hg : LocallyIntegrable g)
    (hφ : Continuous φ) {z : Rd d} (hz : IsLebesguePoint g z) :
    preciseRepresentative (fun w => g w - φ w) z = preciseRepresentative g z - φ z := by
  obtain ⟨c, hc⟩ := hz
  have hgc : preciseRepresentative g z = c := theorem_2_1_first.preciseRepresentative_eq hg hc
  have h1 := preciseRepresentative.tendsto_of_isLebesguePoint hg hc
  have h2 := preciseRepresentative.tendsto_of_isLebesguePoint hφ.locallyIntegrable
    (IsLebesguePoint.tendsto_of_continuous hφ z)
  rw [hgc]
  refine preciseRepresentative.eq_of_tendsto ((h1.sub h2).congr fun r => ?_)
  have hfin : volume (Metric.ball z r) ≠ ⊤ := measure_ball_lt_top.ne
  have hi : IntegrableOn g (Metric.ball z r) :=
    (hg.integrableOn_isCompact (isCompact_closedBall z r)).mono_set Metric.ball_subset_closedBall
  have hi' : IntegrableOn φ (Metric.ball z r) :=
    (hφ.locallyIntegrable.integrableOn_isCompact (isCompact_closedBall z r)).mono_set
      Metric.ball_subset_closedBall
  rw [setAverage_eq, setAverage_eq, setAverage_eq, integral_sub hi hi', smul_sub]

/-- **Subgoal** (Proposition 5.5): vector version of `preciseRepresentative_sub_continuous`. -/
theorem vec_sub_continuous {G φ : Rd d → Rd d}
    (hG : ∀ i, LocallyIntegrable fun w => Rd.coord i (G w)) (hφ : Continuous φ) {z : Rd d}
    (hz : ∀ i, IsLebesguePoint (fun w => Rd.coord i (G w)) z) :
    preciseRepresentative.vec (fun w => G w - φ w) z = preciseRepresentative.vec G z - φ z := by
  have hφi : ∀ i, Continuous fun w => Rd.coord i (φ w) := fun i => by
    unfold Rd.coord; fun_prop
  unfold preciseRepresentative.vec
  simp_rw [coord_sub]
  rw [← sum_coord_smul (φ z)]
  simp_rw [preciseRepresentative_sub_continuous (hG _) (hφi _) (hz _), sub_smul,
    Finset.sum_sub_distrib]


/-- **Subgoal** (Proposition 5.5): sums of nonnegative terms over completed intervals are
monotone in `t`. -/
theorem monotone_sum_right (p : Partition T) {a : Fin p.m → ℝ} (ha : ∀ i, 0 ≤ a i) :
    Monotone fun t => ∑ i ∈ Finset.univ.filter (fun i => p.right i ≤ t), a i := by
  intro s t hst
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (fun i hi => by simp only [Finset.mem_filter] at hi ⊢; exact ⟨hi.1, hi.2.trans hst⟩)
    (fun i _ _ => ha i)

/-- **Subgoal** (Proposition 5.5): a `C^1_b` map is Lipschitz, so
`|⟨f(b) - f(a), b - a⟩| ≤ K |b - a|^2`. -/
theorem exists_abs_inner_le {f : Rd d → Rd d} (hf : ContDiffBounded 1 f) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ a b : Rd d, |⟪f b - f a, b - a⟫| ≤ K * ‖b - a‖ ^ 2 := by
  obtain ⟨C, hC⟩ := hf.2 1 le_rfl
  have hfd : Differentiable ℝ f := hf.1.differentiable (by norm_num)
  refine ⟨max C 0, le_max_right _ _, fun a b => ?_⟩
  have hL : ‖f b - f a‖ ≤ max C 0 * ‖b - a‖ :=
    convex_univ.norm_image_sub_le_of_norm_fderiv_le (fun z _ => hfd z)
      (fun z _ => by rw [← norm_iteratedFDeriv_one]; exact (hC z).trans (le_max_left _ _))
      (mem_univ a) (mem_univ b)
  calc |⟪f b - f a, b - a⟫| ≤ ‖f b - f a‖ * ‖b - a‖ := abs_real_inner_le_norm _ _
    _ ≤ max C 0 * ‖b - a‖ * ‖b - a‖ := by gcongr
    _ = max C 0 * ‖b - a‖ ^ 2 := by ring

/-- **Subgoal** (Proposition 5.5, smooth part): along a Brownian path with `[B]_π(t) = t I_d`, for
`f ∈ C^1_b` the covariation sums over completed intervals converge uniformly on `[0, T]` to
`[f(B), B]_π`. Pointwise convergence is Proposition 3.1; uniformity comes from Pólya's theorem
applied to the monotone sums `∑ (⟨Δf, ΔB⟩ + K |ΔB|^2)` and `K ∑ |ΔB|^2`, whose limits are continuous. -/
theorem tendstoUniformlyOn_cov_smooth {π : ℕ → Partition T} {ω : CanonicalWienerSpace d T}
    (hmesh : Tendsto (fun n => (π n).mesh) atTop (𝓝 0))
    (hQV : HasQuadraticVariation π (CanonicalWienerSpace.path ω))
    (hq1 : ∀ i : Fin d, ∀ t ∈ Icc 0 T, Tendsto (fun n => discreteQuadraticVariation (π n)
        (fun s => ⟪CanonicalWienerSpace.path ω s, Rd.basisVec i⟫) t) atTop
        (𝓝 (‖Rd.basisVec (d := d) i‖ ^ 2 * t)))
    (hq2 : ∀ i j : Fin d, ∀ t ∈ Icc 0 T, Tendsto (fun n => discreteQuadraticVariation (π n)
        (fun s => ⟪CanonicalWienerSpace.path ω s, Rd.basisVec i + Rd.basisVec j⟫) t) atTop
        (𝓝 (‖Rd.basisVec (d := d) i + Rd.basisVec j‖ ^ 2 * t)))
    (hqv : ∀ t ∈ Icc 0 T, Tendsto (fun n => ∑ i ∈ Finset.univ.filter (fun i => (π n).right i ≤ t),
        ‖CanonicalWienerSpace.B ((π n).right i) ω - CanonicalWienerSpace.B ((π n).left i) ω‖ ^ 2)
        atTop (𝓝 (d * t)))
    {f : Rd d → Rd d} (hf : ContDiffBounded 1 f) :
    TendstoUniformlyOn (fun n t => ∑ i ∈ Finset.univ.filter (fun i => (π n).right i ≤ t),
        ⟪f (CanonicalWienerSpace.B ((π n).right i) ω) - f (CanonicalWienerSpace.B ((π n).left i) ω),
          CanonicalWienerSpace.B ((π n).right i) ω - CanonicalWienerSpace.B ((π n).left i) ω⟫)
      (fun t => pathwiseCovariation π f (CanonicalWienerSpace.path ω) t) atTop (Icc 0 T) := by
  have hω := appendix_B.continuousOn_path ω
  have hosc := pathOscillation.vanishes_of_mesh hω hmesh
  set b : ℝ → Rd d := CanonicalWienerSpace.path ω with hb
  have hbB : ∀ s, CanonicalWienerSpace.B s ω = b s := fun s => rfl
  simp_rw [hbB] at hqv ⊢
  obtain ⟨K, hK0, hK⟩ := exists_abs_inner_le hf
  -- pointwise limits
  set L : ℝ → ℝ := fun t => pathwiseCovariation π f b t with hL
  have hpt : ∀ t ∈ Icc 0 T, Tendsto (fun n => ∑ i ∈ Finset.univ.filter (fun i => (π n).right i ≤ t),
      ⟪f (b ((π n).right i)) - f (b ((π n).left i)), b ((π n).right i) - b ((π n).left i)⟫)
      atTop (𝓝 (L t)) := by
    intro t ht
    have h3 := proposition_3_1 hω hQV hosc hf t ht
    have hLt : L t = hQV.matrixIntegral (fun u i j => Rd.coord i (fderiv ℝ f (b u) (Rd.basisVec j))) t :=
      h3.limUnder_eq
    rw [hLt]
    have h4 := h3.sub (proposition_3_1.tendsto_boundary hω hosc hf ht)
    rw [sub_zero] at h4
    refine h4.congr fun n => ?_
    rw [proposition_3_1.riemannSum_eq]
    ring
  -- continuity of the limit
  have hLc : ContinuousOn L (Icc 0 T) := by
    have hfd : Continuous (fderiv ℝ f) := hf.1.continuous_fderiv (by norm_num)
    have hg : ∀ i : Fin d, ContinuousOn (fun u => Rd.coord i (fderiv ℝ f (b u) (Rd.basisVec i)))
        (Icc 0 T) := fun i => by
      have h1 : Continuous fun A : Rd d →L[ℝ] Rd d => Rd.coord i (A (Rd.basisVec i)) := by
        unfold Rd.coord; fun_prop
      exact h1.comp_continuousOn (hfd.comp_continuousOn hω)
    have hT0 : ∀ t ∈ Icc 0 T, L t = ∑ i, ∫ u in (0 : ℝ)..t,
        Rd.coord i (fderiv ℝ f (b u) (Rd.basisVec i)) := by
      intro t ht
      have h3 := proposition_3_1 hω hQV hosc hf t ht
      rw [show L t = _ from h3.limUnder_eq, proposition_5_4.matrixIntegral_eq hQV hq1 hq2 _ ht]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [intervalIntegral.integral_of_le ht.1]
    refine ContinuousOn.congr ?_ hT0
    refine continuousOn_finsetSum _ fun i _ => ?_
    have hT : (0 : ℝ) ≤ T := (π 0).nonneg
    have h := intervalIntegral.continuousOn_primitive_interval (μ := volume)
      (a := 0) (b := T) ((hg i).mono (by rw [min_eq_left hT, max_eq_right hT])).integrableOn_Icc
    · rwa [uIcc_of_le hT] at h
  -- Pólya twice
  have hA : TendstoUniformlyOn (fun n t => ∑ i ∈ Finset.univ.filter (fun i => (π n).right i ≤ t),
      (⟪f (b ((π n).right i)) - f (b ((π n).left i)), b ((π n).right i) - b ((π n).left i)⟫ +
        K * ‖b ((π n).right i) - b ((π n).left i)‖ ^ 2))
      (fun t => L t + K * (d * t)) atTop (Icc 0 T) := by
    refine appendix_B.tendstoUniformlyOn_of_monotoneOn (fun n => (monotone_sum_right (π n)
      (fun i => ?_)).monotoneOn _) (hLc.add (by fun_prop)) fun t ht => ?_
    · have := hK (b ((π n).left i)) (b ((π n).right i))
      have := neg_abs_le ⟪f (b ((π n).right i)) - f (b ((π n).left i)),
        b ((π n).right i) - b ((π n).left i)⟫
      linarith
    · simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      exact (hpt t ht).add ((hqv t ht).const_mul K)
  have hB : TendstoUniformlyOn (fun n t => K * ∑ i ∈ Finset.univ.filter (fun i => (π n).right i ≤ t),
      ‖b ((π n).right i) - b ((π n).left i)‖ ^ 2)
      (fun t => K * (d * t)) atTop (Icc 0 T) := by
    refine appendix_B.tendstoUniformlyOn_of_monotoneOn (fun n => ?_) (by fun_prop)
      fun t ht => (hqv t ht).const_mul K
    exact ((monotone_sum_right (π n) (fun i => sq_nonneg _)).const_mul hK0).monotoneOn _
  refine ((hA.sub hB).congr (Eventually.of_forall fun n t _ => ?_)).congr_right fun t _ => ?_
  · simp only [Pi.sub_apply, Finset.sum_add_distrib, ← Finset.mul_sum]
    ring
  · simp only [Pi.sub_apply, L]
    ring

/-- **Subgoal** (Proposition 5.5): a version of `tendstoUniformlyOn_of_approx` whose comparison
hypotheses only hold for large `j`. -/
theorem tendstoUniformlyOn_of_approx_eventually {s : Set ℝ} {F : ℕ → ℝ → ℝ} {G : ℝ → ℝ}
    {Fj : ℕ → ℕ → ℝ → ℝ} {Gj : ℕ → ℝ → ℝ} (hj : ∀ j, TendstoUniformlyOn (Fj j) (Gj j) atTop s)
    {e c : ℕ → ℝ} (he : Tendsto e atTop (𝓝 0)) (hc : Tendsto c atTop (𝓝 0))
    (hF : ∀ᶠ j in atTop, ∀ η > 0, ∀ᶠ n in atTop, ∀ t ∈ s, |F n t - Fj j n t| ≤ e j + η)
    (hG : ∀ᶠ j in atTop, ∀ t ∈ s, |G t - Gj j t| ≤ c j) :
    TendstoUniformlyOn F G atTop s := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have h4 : 0 < ε / 4 := by positivity
  obtain ⟨j, ⟨⟨hej, hcj⟩, hFj⟩, hGj⟩ :=
    ((((he.eventually (gt_mem_nhds h4)).and (hc.eventually (gt_mem_nhds h4))).and hF).and hG).exists
  have hu := Metric.tendstoUniformlyOn_iff.1 (hj j) (ε / 4) h4
  filter_upwards [hu, hFj (ε / 4) h4] with n hn hFn t ht
  have h1 := hn t ht
  have h2 := hFn t ht
  have h3 := hGj t ht
  rw [Real.dist_eq] at h1 ⊢
  calc |G t - F n t| ≤ |G t - Gj j t| + |Gj j t - Fj j n t| + |Fj j n t - F n t| := by
        have := abs_sub_le (G t) (Gj j t) (F n t)
        have := abs_sub_le (Gj j t) (Fj j n t) (F n t)
        linarith
    _ < ε := by rw [abs_sub_comm (Fj j n t)]; linarith

/-- **Subgoal** (Proposition 5.5, first interval): for `0 < r ≤ 1`,
`r^{-(d-2)} ≤ ν(r)` (the order-two kernel is bounded by the potential profile `ν` of eq. (32)). -/
theorem inv_rpow_le_potentialProfile {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) :
    (ENNReal.ofReal r ^ ((d : ℝ) - 2))⁻¹ ≤ ENNReal.ofReal (potentialProfile d r) := by
  rw [ENNReal.ofReal_rpow_of_pos hr, ← ENNReal.ofReal_inv_of_pos (Real.rpow_pos_of_pos hr _)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [← Real.rpow_neg hr.le, neg_sub]
  unfold potentialProfile
  split_ifs with h1 h2
  · subst h1
    norm_num
    exact hr1
  · subst h2
    norm_num
  · exact le_rfl

/-- **Subgoal** (Proposition 5.5, first interval): Theorem 2.1 (second estimate) with the gradient
evaluated at a point `y` with `M|∇²f|(y) < ∞`, and Lemma 2.2 (Hedberg) at `y`:
`|f(x) - f(y) - ∇f(y)·(x - y)| ≤ C (∫_{B̄(x,|x-y|)} |∇²f(z)| |z-x|^{2-d} dz + M|∇²f|(y) |x-y|^2)`
for every Lebesgue point `x` of `f`. -/
theorem first_taylor_le (hd : 0 < d) : ∃ C : ℝ≥0, ∀ (f : Rd d → ℝ) (G : Rd d → Rd d)
    (H : Rd d → (Rd d →L[ℝ] Rd d)), MemW 2 1 f → IsWeakGradient f G → IsWeakHessian f H →
    ∀ x y : Rd d, IsLebesguePoint f x → localMaximalFunction.full H y ≠ ⊤ →
      ENNReal.ofReal |preciseRepresentative f x - preciseRepresentative f y -
          ⟪preciseRepresentative.vec G y, x - y⟫| ≤
        C * ((∫⁻ z in Metric.closedBall x (dist x y), ‖H z‖ₑ / edist x z ^ ((d : ℝ) - 2)) +
          localMaximalFunction.full H y * edist x y ^ 2) := by
  obtain ⟨C2, hC2⟩ := theorem_2_1_second d
  obtain ⟨Ck2, hCk2⟩ := theorem_2_3.lintegral_kernel_le_maximal (d := d)
    (F := Rd d →L[ℝ] Rd d) (α := 2) (by norm_num)
  obtain ⟨Ck1, hCk1⟩ := theorem_2_3.lintegral_kernel_le_maximal (d := d)
    (F := Rd d →L[ℝ] Rd d) (α := 1) (by norm_num)
  refine ⟨C2 * (1 + Ck2 + Ck1), fun f G H hf hG hH x y hx hy => ?_⟩
  rcases eq_or_ne x y with rfl | hxy
  · simp
  obtain ⟨hQ, hxQ, hyQ, hdiam⟩ := theorem_2_3.closedBall_midpoint hxy
  have hLy := isLebesguePoint_of_full_ne_top hd hf hG hH hy
  have hLGy := isLebesguePoint_coord_of_full_ne_top hd hf hG hH hy
  have hHint : Integrable H := theorem_2_1_second.integrable_hessian hf hH
  have h := hC2 f G H hf hG hH _ hQ y x hyQ hxQ hLy hx hLGy
  have hR : Metric.ediam (Metric.closedBall (midpoint ℝ x y) (dist x y / 2)) ≤ edist x y := hdiam
  have hky2 := hCk2 _ H hQ hHint y hyQ (edist x y) hR
  have hky1 := hCk1 _ H hQ hHint y hyQ (edist x y) hR
  rw [ENNReal.rpow_two] at hky2
  rw [ENNReal.rpow_one] at hky1
  have hMy := localMaximalFunction_le_full (edist x y) H y
  have hsub : Metric.closedBall (midpoint ℝ x y) (dist x y / 2) ⊆ Metric.closedBall x (dist x y) := by
    intro z hz
    rw [Metric.mem_closedBall] at hz ⊢
    have h1 : dist (midpoint ℝ x y) x = dist x y / 2 := by
      rw [dist_comm, dist_left_midpoint (𝕜 := ℝ)]; simp; ring
    linarith [dist_triangle z (midpoint ℝ x y) x]
  have hIx := lintegral_mono_set (μ := volume) (f := fun z => ‖H z‖ₑ / edist x z ^ ((d : ℝ) - 2)) hsub
  set I := ∫⁻ z in Metric.closedBall x (dist x y), ‖H z‖ₑ / edist x z ^ ((d : ℝ) - 2)
  set M := localMaximalFunction.full H y
  set R := edist x y
  refine h.trans ?_
  calc (C2 : ℝ≥0∞) * ((∫⁻ z in Metric.closedBall (midpoint ℝ x y) (dist x y / 2),
            ‖H z‖ₑ / edist y z ^ ((d : ℝ) - 2)) +
          (∫⁻ z in Metric.closedBall (midpoint ℝ x y) (dist x y / 2),
            ‖H z‖ₑ / edist x z ^ ((d : ℝ) - 2)) +
          Metric.ediam (Metric.closedBall (midpoint ℝ x y) (dist x y / 2)) *
            ∫⁻ z in Metric.closedBall (midpoint ℝ x y) (dist x y / 2),
              ‖H z‖ₑ / edist y z ^ ((d : ℝ) - 1))
      ≤ C2 * (Ck2 * R ^ 2 * M + I + R * (Ck1 * R * M)) := by
        gcongr
        · exact hky2.trans (mul_le_mul' le_rfl hMy)
        · exact hky1.trans (mul_le_mul' le_rfl hMy)
    _ = C2 * (I + (Ck2 + Ck1) * (M * R ^ 2)) := by ring
    _ ≤ C2 * ((1 + Ck2 + Ck1) * I + (1 + Ck2 + Ck1) * (M * R ^ 2)) := by
        gcongr
        · exact le_mul_of_one_le_left' (by simp [add_assoc])
        · exact le_add_self
    _ = ((C2 * (1 + Ck2 + Ck1) : ℝ≥0) : ℝ≥0∞) * (I + M * R ^ 2) := by push_cast; ring

/-- **Subgoal** (Proposition 5.5): splitting off the first interval,
`|∑_{t_{i+1} ≤ t} (a_i - c_i)| ≤ |a_0 - c_0| + ∑_{i ≥ 1} |a_i - c_i|`. -/
theorem abs_sum_sub_le (p : Partition T) (hm : 0 < p.m) (t : ℝ) (a c : Fin p.m → ℝ) :
    |∑ i ∈ Finset.univ.filter (fun i => p.right i ≤ t), a i -
        ∑ i ∈ Finset.univ.filter (fun i => p.right i ≤ t), c i| ≤
      |a ⟨0, hm⟩ - c ⟨0, hm⟩| + ∑ i ∈ Finset.univ.filter (fun i : Fin p.m => 1 ≤ i.val), |a i - c i| := by
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ Finset.univ)
    (fun i _ _ => abs_nonneg _)).trans (le_of_eq ?_)
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin p.m => 1 ≤ i.val), add_comm]
  congr 1
  have he : Finset.univ.filter (fun i : Fin p.m => ¬ 1 ≤ i.val) = {⟨0, hm⟩} := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
    omega
  rw [he, Finset.sum_singleton]

/-- **Subgoal** (Proposition 5.5): a deterministic subsequence `m_j` of standard mollifications with
`∑_j ‖M(|∇²F - ∇²F_{m_j}|)‖_p^p < ∞` (the paper's `G = ∑_m g_m ∈ L^p`). -/
theorem exists_subseq_hessian {p : ℝ} (hp : 1 < p) {η : Rd d → ℝ} (hη : IsStandardMollifier η)
    {F : Rd d → ℝ} (hFp : MemW 2 (ENNReal.ofReal p) F) (hF1 : MemW 2 1 F) {G : Rd d → Rd d}
    (hG : IsWeakGradient F G) {H : Rd d → (Rd d →L[ℝ] Rd d)} (hH : IsWeakHessian F H)
    (hHs : StronglyMeasurable H) :
    ∃ m : ℕ → ℕ, (∀ j, 1 ≤ m j) ∧ Tendsto m atTop atTop ∧
      (∀ j, ∫⁻ z, ‖H z - smoothHessian (standardMollification η F (m j)) z‖ₑ ^ p ≠ ∞) ∧
      ∑' j, ∫⁻ z, localMaximalFunction.full
        (fun z => ‖H z - smoothHessian (standardMollification η F (m j)) z‖) z ^ p ≠ ∞ := by
  have : CompleteSpace (Rd d →L[ℝ] Rd d) := FiniteDimensional.complete ℝ _
  have hp0 : (0 : ℝ) < p := by linarith
  have hHp : MemLp H (ENNReal.ofReal p) := corollary_5_3.memLp_of_isWeakHessian hFp hH
  set ψ : ℕ → Rd d → ℝ := fun n => mollifierScale η (n + 1) with hψ
  have h1 : ∀ n : ℕ, 1 ≤ n + 1 := fun n => by omega
  have hconv := corollary_5_3.tendsto_eLpNorm_mollify_sub hp.le hHp (ψ := ψ)
    (fun n => (corollary_5_3.contDiff_scale hη (n + 1)).continuous)
    (fun n x => corollary_5_3.nonneg_scale hη (n + 1) x)
    (fun n => corollary_5_3.integral_scale hη (h1 n))
    (fun n => by
      have := corollary_5_3.support_scale hη (h1 n)
      simpa using this)
  have hsH : ∀ n z, smoothHessian (standardMollification η F (n + 1)) z =
      ∫ y, ψ n (z - y) • H y := fun n z =>
    corollary_5_3.smoothHessian_convolution hG hH (corollary_5_3.contDiff_scale hη (n + 1))
      (corollary_5_3.hasCompactSupport_scale hη (h1 n)) z
  have hcH : ∀ n, Continuous (smoothHessian (standardMollification η F (n + 1))) := fun n =>
    (theorem_5_1.smoothHessian_continuous_bounded
      (corollary_5_3.mollify_mem hF1 (corollary_5_3.contDiff_scale hη (n + 1))
        (corollary_5_3.hasCompactSupport_scale hη (h1 n))).1).1
  set a : ℕ → ℝ≥0∞ := fun n =>
    ∫⁻ z, ‖H z - smoothHessian (standardMollification η F (n + 1)) z‖ₑ ^ p with ha
  have hae : ∀ n, a n = eLpNorm (fun x => (∫ y, ψ n (x - y) • H y) - H x)
      (ENNReal.ofReal p) volume ^ p := fun n => by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.2 hp0).ne' ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hp0.le, ← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one]
    · simp only [ha, hsH, enorm_sub_rev]
    · have e : (fun x => (∫ y, ψ n (x - y) • H y) - H x) =
          fun x => smoothHessian (standardMollification η F (n + 1)) x - H x := by
        funext x; rw [hsH]
      rw [e]
      exact ((hcH n).stronglyMeasurable.sub hHs).aestronglyMeasurable
  have ha0 : Tendsto a atTop (𝓝 0) := by
    have h := (ENNReal.continuous_rpow_const (y := p)).tendsto 0 |>.comp hconv
    rw [ENNReal.zero_rpow_of_pos hp0] at h
    exact h.congr fun n => (hae n).symm
  set K : ℝ≥0∞ := ENNReal.ofReal p * (2 * (2 ^ d) ^ 2) * (2 ^ (p - 1) / ENNReal.ofReal (p - 1))
  have hKne : K ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.mul_ne_top (by simp) (ENNReal.pow_ne_top (ENNReal.pow_ne_top (by simp)))))
      (ENNReal.div_ne_top (ENNReal.rpow_ne_top_of_nonneg (by linarith) (by simp))
        (ENNReal.ofReal_pos.2 (by linarith)).ne')
  set b : ℕ → ℝ≥0∞ := fun n => ∫⁻ z, localMaximalFunction.full
    (fun z => ‖H z - smoothHessian (standardMollification η F (n + 1)) z‖) z ^ p with hb
  have hble : ∀ n, b n ≤ K * a n := fun n => by
    have h := hardyLittlewood.lintegral_rpow_le_full
      (hHs.sub (hcH n).stronglyMeasurable).measurable.norm hp
    simpa [enorm_norm] using h
  have hb0 : Tendsto b atTop (𝓝 0) := by
    have h := ENNReal.Tendsto.const_mul ha0 (Or.inr hKne)
    rw [mul_zero] at h
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun n => by positivity) hble
  have hex : ∀ j : ℕ, ∃ n, j ≤ n ∧ a n ≤ 2⁻¹ ^ j ∧ b n ≤ 2⁻¹ ^ j := fun j => by
    have hpos : (0 : ℝ≥0∞) < 2⁻¹ ^ j := ENNReal.pow_pos (by norm_num) j
    exact ((eventually_ge_atTop j).and ((ha0.eventually (ge_mem_nhds hpos)).and
      (hb0.eventually (ge_mem_nhds hpos)))).exists
  choose φ hφ using hex
  refine ⟨fun j => φ j + 1, fun j => h1 _,
    tendsto_atTop_mono (fun j => (hφ j).1.trans (Nat.le_succ _)) tendsto_id,
    fun j => ne_top_of_le_ne_top (ENNReal.pow_ne_top (by norm_num)) (hφ j).2.1, ?_⟩
  refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum fun j => (hφ j).2.2)
  rw [ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv]
  exact ENNReal.ofNat_ne_top

/-- **Subgoal** (Proposition 5.5, first interval): the second Taylor remainder at the starting
point. If `x` is a Lebesgue point of `f` with `∫ |∇²f(z)| ν(|z - x|) dz < ∞` (Lemma A.1), `y_n → x`,
`M|∇²f|(y_n) < ∞` and `|y_n - x|^2 M|∇²f|(y_n) → 0`, then
`f(x) - f(y_n) - ∇f(y_n)·(x - y_n) → 0`. -/
theorem tendsto_first_taylor (hd : 0 < d) {f : Rd d → ℝ} {G : Rd d → Rd d}
    {H : Rd d → (Rd d →L[ℝ] Rd d)} (hf : MemW 2 1 f) (hG : IsWeakGradient f G)
    (hH : IsWeakHessian f H) {x : Rd d} (hx : IsLebesguePoint f x)
    (hxA : ∫⁻ z, ‖H z‖ₑ * ENNReal.ofReal (potentialProfile d ‖z - x‖) < ⊤)
    {y : ℕ → Rd d} (hy : Tendsto y atTop (𝓝 x)) (hyM : ∀ n, localMaximalFunction.full H (y n) ≠ ⊤)
    (hu : Tendsto (fun n => ‖y n - x‖ ^ 2 * maxFn H (y n)) atTop (𝓝 0)) :
    Tendsto (fun n => preciseRepresentative f x - preciseRepresentative f (y n) -
      ⟪preciseRepresentative.vec G (y n), x - y n⟫) atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := first_taylor_le hd
  have hρ : Tendsto (fun n => dist x (y n)) atTop (𝓝 0) := by
    have := (tendsto_const_nhds (x := x)).dist hy
    simpa using this
  -- the kernel integral over shrinking balls
  set k : Rd d → ℝ≥0∞ := fun z => ‖H z‖ₑ * ENNReal.ofReal (potentialProfile d ‖z - x‖)
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hvol : Tendsto (fun n => volume (Metric.closedBall x (dist x (y n)))) atTop (𝓝 0) := by
    have e : ∀ n, volume (Metric.closedBall x (dist x (y n))) = ENNReal.ofReal (dist x (y n)) ^ d *
        ENNReal.ofReal (Real.sqrt Real.pi ^ d / Real.Gamma (d / 2 + 1)) := fun n => by
      have := EuclideanSpace.volume_closedBall (Fin d) x (dist x (y n))
      simpa [Fintype.card_fin] using this
    simp_rw [e]
    have h1 : Tendsto (fun n => ENNReal.ofReal (dist x (y n))) atTop (𝓝 0) := by
      have := ENNReal.tendsto_ofReal hρ
      simpa using this
    have h2 := ((ENNReal.continuous_pow d).tendsto 0).comp h1
    rw [zero_pow hd.ne'] at h2
    have h3 := ENNReal.Tendsto.mul_const h2 (Or.inr ENNReal.ofReal_ne_top)
      (b := ENNReal.ofReal (Real.sqrt Real.pi ^ d / Real.Gamma (d / 2 + 1)))
    rw [zero_mul] at h3
    exact h3
  have hI0 := tendsto_setLIntegral_zero (f := k) hxA.ne hvol
  have hIle : ∀ᶠ n in atTop, (∫⁻ z in Metric.closedBall x (dist x (y n)),
      ‖H z‖ₑ / edist x z ^ ((d : ℝ) - 2)) ≤ ∫⁻ z in Metric.closedBall x (dist x (y n)), k z := by
    filter_upwards [hρ.eventually (ge_mem_nhds one_pos)] with n hn
    refine setLIntegral_mono_ae' measurableSet_closedBall ?_
    have hne : ∀ᵐ z ∂(volume : Measure (Rd d)), z ≠ x := by
      have : (volume : Measure (Rd d)) {x} = 0 := by
        rw [← Metric.closedBall_zero, EuclideanSpace.volume_closedBall (Fin d) x 0]
        simp [hd.ne']
      exact measure_eq_zero_iff_ae_notMem.1 this |>.mono fun z hz => by simpa using hz
    filter_upwards [hne] with z hz hzB
    rw [div_eq_mul_inv]
    refine mul_le_mul' le_rfl ?_
    have hr : 0 < ‖z - x‖ := norm_pos_iff.2 (sub_ne_zero.2 hz)
    have hr1 : ‖z - x‖ ≤ 1 := by
      rw [Metric.mem_closedBall, dist_eq_norm] at hzB; linarith
    rw [edist_dist, dist_comm, dist_eq_norm]
    exact inv_rpow_le_potentialProfile hr hr1
  -- the maximal term
  have hM : ∀ n, localMaximalFunction.full H (y n) * edist x (y n) ^ 2 =
      ENNReal.ofReal (‖y n - x‖ ^ 2 * maxFn H (y n)) := fun n => by
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (norm_nonneg _), mul_comm,
      maxFn, ENNReal.ofReal_toReal (hyM n), edist_dist, dist_comm, dist_eq_norm]
  have hupper : Tendsto (fun n => (C : ℝ≥0∞) * ((∫⁻ z in Metric.closedBall x (dist x (y n)), k z) +
      ENNReal.ofReal (‖y n - x‖ ^ 2 * maxFn H (y n)))) atTop (𝓝 0) := by
    have h2 := ENNReal.tendsto_ofReal hu
    rw [ENNReal.ofReal_zero] at h2
    have h3 := ENNReal.Tendsto.const_mul (hI0.add h2) (Or.inr ENNReal.coe_ne_top) (a := (C : ℝ≥0∞))
    simpa using h3
  have hle : ∀ᶠ n in atTop, ENNReal.ofReal |preciseRepresentative f x - preciseRepresentative f (y n) -
      ⟪preciseRepresentative.vec G (y n), x - y n⟫| ≤ (C : ℝ≥0∞) * ((∫⁻ z in Metric.closedBall x
        (dist x (y n)), k z) + ENNReal.ofReal (‖y n - x‖ ^ 2 * maxFn H (y n))) := by
    filter_upwards [hIle] with n hn
    refine (hC f G H hf hG hH x (y n) hx (hyM n)).trans ?_
    rw [hM n]
    gcongr
  have hE : Tendsto (fun n => ENNReal.ofReal |preciseRepresentative f x - preciseRepresentative f (y n) -
      ⟪preciseRepresentative.vec G (y n), x - y n⟫|) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
      (Eventually.of_forall fun n => by positivity) hle
  have hR := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hE
  simp only [Function.comp_def, ENNReal.toReal_ofReal (abs_nonneg _), ENNReal.toReal_zero] at hR
  exact (tendsto_zero_iff_abs_tendsto_zero _).2 hR

/-- **Subgoal** (Proposition 5.5): for `T > 0` every partition has at least one interval. -/
theorem m_pos (hT : 0 < T) (p : Partition T) : 0 < p.m := by
  rcases Nat.eq_zero_or_pos p.m with h | h
  · have h1 := p.t_last
    have h0 := p.t_zero
    have e : (Fin.last p.m) = 0 := by ext; simp [h]
    rw [e, h0] at h1
    linarith
  · exact h

/-- **Subgoal** (Proposition 5.5): the first interval starts at `0`. -/
theorem left_first (p : Partition T) (h : 0 < p.m) : p.left ⟨0, h⟩ = 0 := by
  rw [← p.t_zero]
  unfold Partition.left
  congr 1

/-- **Subgoal** (Proposition 5.5): `[f(ω), ω]_π(0) = 0`. -/
theorem pathwiseCovariation_zero (π : ℕ → Partition T) (f : Rd d → Rd d) (ω : ℝ → Rd d) :
    pathwiseCovariation π f ω 0 = 0 := by
  have h : ∀ n, pathwiseCovariation.riemannSum (π n) f ω 0 = 0 := fun n => by
    unfold pathwiseCovariation.riemannSum
    refine Finset.sum_eq_zero fun k _ => ?_
    have h1 : min ((π n).right k) 0 = 0 :=
      min_eq_right ((π n).t_mem k.succ).1
    have h2 : min ((π n).left k) 0 = 0 :=
      min_eq_right ((π n).t_mem k.castSucc).1
    rw [h1, h2, sub_self, sub_self, inner_zero_left]
  unfold pathwiseCovariation
  simp_rw [h]
  exact tendsto_const_nhds.limUnder_eq

/-- **Subgoal** (Proposition 5.5, eq. (direct-integral), smooth part): for `f ∈ C²_b` along a
continuous path with quadratic variation and vanishing oscillation, the total trapezoid error
`∑_k |f(b_k) - f(a_k) - ∇f(a_k)·Δ_k - ½(∇f(b_k) - ∇f(a_k))·Δ_k| → 0`. -/
theorem tendsto_sum_abs_trapezoid {π : ℕ → Partition T} {ω : ℝ → Rd d}
    (hω : ContinuousOn ω (Icc 0 T)) (hQV : HasQuadraticVariation π ω)
    (hosc : pathOscillation.Vanishes ω π) {f : Rd d → ℝ} (hf : ContDiffBounded 2 f) :
    Tendsto (fun n => ∑ k : Fin (π n).m,
      |f (ω ((π n).right k)) - f (ω ((π n).left k)) -
        ⟪gradient f (ω ((π n).left k)), ω ((π n).right k) - ω ((π n).left k)⟫ -
        1 / 2 * ⟪gradient f (ω ((π n).right k)) - gradient f (ω ((π n).left k)),
          ω ((π n).right k) - ω ((π n).left k)⟫|) atTop (𝓝 0) := by
  have hg := follmer_ito_formula.contDiffBounded_gradient hf
  have hHc : Continuous (smoothHessian f) := hg.1.continuous_fderiv (by norm_num)
  obtain ⟨C, hC⟩ := (isCompact_Icc.image_of_continuousOn hω).isBounded.exists_norm_le
  have hωC : ∀ s ∈ Icc 0 T, ‖ω s‖ ≤ C := fun s hs => hC _ (mem_image_of_mem ω hs)
  have hu := Metric.uniformContinuousOn_iff.1
    ((isCompact_closedBall (0 : Rd d) (C + 1)).uniformContinuousOn_of_continuous hHc.continuousOn)
  set M : ℝ := |hQV.trace T| + 1 with hM
  have hM0 : 0 < M := by positivity
  have hevS : ∀ᶠ n in atTop, ∑ k, ‖ω ((π n).right k) - ω ((π n).left k)‖ ^ 2 ≤ M :=
    ((lemma_4_2.tendsto_sum_sq hQV).eventually (gt_mem_nhds
      (show hQV.trace T < M by rw [hM]; linarith [le_abs_self (hQV.trace T)]))).mono
        fun n h => h.le
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  set ε' := ε / (4 * (M + 1)) with hε'
  have hε'0 : 0 < ε' := by positivity
  obtain ⟨δ, hδ, hδD⟩ := hu ε' hε'0
  filter_upwards [hevS, hosc.eventually (gt_mem_nhds (lt_min hδ one_pos))] with n hn hon
  have hterm : ∀ k : Fin (π n).m,
      |f (ω ((π n).right k)) - f (ω ((π n).left k)) -
        ⟪gradient f (ω ((π n).left k)), ω ((π n).right k) - ω ((π n).left k)⟫ -
        1 / 2 * ⟪gradient f (ω ((π n).right k)) - gradient f (ω ((π n).left k)),
          ω ((π n).right k) - ω ((π n).left k)⟫| ≤
        2 * ε' * ‖ω ((π n).right k) - ω ((π n).left k)‖ ^ 2 := by
    intro k
    have hs : (π n).right k ∈ Icc ((π n).left k) ((π n).right k) :=
      ⟨((π n).left_lt_right k).le, le_rfl⟩
    have hΔ := proposition_3_1.norm_sub_left_le hω (π n) k hs
    have hΔ' : ‖ω ((π n).right k) - ω ((π n).left k)‖ < min δ 1 := hΔ.trans_lt hon
    have ha : ‖ω ((π n).left k)‖ ≤ C := hωC _ ((π n).t_mem _)
    have haB : ω ((π n).left k) ∈ Metric.closedBall (0 : Rd d) (C + 1) := by
      rw [Metric.mem_closedBall, dist_zero_right]; linarith
    refine theorem_5_1.ito_at.abs_trapezoid_le hf.1 fun z hz => ?_
    have hz' : z ∈ Metric.closedBall (ω ((π n).left k))
        ‖ω ((π n).right k) - ω ((π n).left k)‖ :=
      (convex_closedBall _ _).segment_subset (Metric.mem_closedBall_self (norm_nonneg _))
        (by rw [Metric.mem_closedBall, dist_eq_norm]) hz
    rw [Metric.mem_closedBall, dist_eq_norm] at hz'
    have hzB : z ∈ Metric.closedBall (0 : Rd d) (C + 1) := by
      rw [Metric.mem_closedBall, dist_zero_right]
      calc ‖z‖ = ‖(z - ω ((π n).left k)) + ω ((π n).left k)‖ := by rw [sub_add_cancel]
        _ ≤ ‖z - ω ((π n).left k)‖ + ‖ω ((π n).left k)‖ := norm_add_le _ _
        _ ≤ C + 1 := by linarith [min_le_right δ 1]
    have := hδD z hzB _ haB (by rw [dist_eq_norm]; linarith [min_le_left δ 1])
    rw [dist_eq_norm] at this
    exact this.le
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)]
  have h4 : ε' * (M + 1) = ε / 4 := by rw [hε']; field_simp
  calc _ ≤ ∑ k : Fin (π n).m, 2 * ε' * ‖ω ((π n).right k) - ω ((π n).left k)‖ ^ 2 :=
        Finset.sum_le_sum fun k _ => hterm k
    _ = 2 * ε' * ∑ k : Fin (π n).m, ‖ω ((π n).right k) - ω ((π n).left k)‖ ^ 2 := by
        rw [Finset.mul_sum]
    _ ≤ 2 * ε' * M := mul_le_mul_of_nonneg_left hn (by positivity)
    _ < ε := by nlinarith

/-- **Subgoal** (Proposition 5.5, eq. (direct-integral)): for `g` continuous on `[0, T]` and
vanishing mesh, the straddling increment `∑_{t_k < t < t_{k+1}} (g(t) - g(t_k))` (at most one
term) tends to zero uniformly on `[0, T]`. -/
theorem tendstoUniformlyOn_straddle {π : ℕ → Partition T}
    (hmesh : Tendsto (fun n => (π n).mesh) atTop (𝓝 0)) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc 0 T)) :
    TendstoUniformlyOn (fun n t => ∑ k ∈ Finset.univ.filter
        (fun k => (π n).left k < t ∧ t < (π n).right k), (g t - g ((π n).left k)))
      (fun _ => 0) atTop (Icc 0 T) := by
  have hu := Metric.uniformContinuousOn_iff.1 (isCompact_Icc.uniformContinuousOn_of_continuous hg)
  refine Metric.tendstoUniformlyOn_iff.2 fun ε hε => ?_
  obtain ⟨δ, hδ, hδD⟩ := hu (ε / 2) (by positivity)
  filter_upwards [hmesh.eventually (gt_mem_nhds hδ)] with n hn t ht
  have hcard : (Finset.univ.filter
      (fun k => (π n).left k < t ∧ t < (π n).right k)).card ≤ 1 := by
    refine Finset.card_le_one.2 fun a ha b hb => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    have key : ∀ a b : Fin (π n).m, a < b → (π n).right a ≤ (π n).left b := fun a b hab =>
      (π n).strictMono.monotone (by rw [Fin.le_def]; simp; omega)
    rcases lt_trichotomy a b with h | h | h
    · exact absurd ((key a b h).trans_lt hb.1) (not_lt.2 ha.2.le)
    · exact h
    · exact absurd ((key b a h).trans_lt ha.1) (not_lt.2 hb.2.le)
  have hb : ∀ k ∈ Finset.univ.filter (fun k => (π n).left k < t ∧ t < (π n).right k),
      |g t - g ((π n).left k)| ≤ ε / 2 := fun k hk => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
    have hgap := (π n).gap_le_mesh k
    have hd : dist t ((π n).left k) < δ := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.2 hk.1)]; linarith
    have := hδD t ht _ ((π n).t_mem _) hd
    rw [Real.dist_eq] at this
    exact this.le
  rw [dist_zero_left, Real.norm_eq_abs]
  calc _ ≤ ∑ k ∈ Finset.univ.filter (fun k => (π n).left k < t ∧ t < (π n).right k),
        |g t - g ((π n).left k)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ (Finset.univ.filter (fun k => (π n).left k < t ∧ t < (π n).right k)).card •
          (ε / 2) := Finset.sum_le_card_nsmul _ _ _ hb
    _ ≤ 1 • (ε / 2) := nsmul_le_nsmul_left (by positivity) hcard
    _ < ε := by rw [one_nsmul]; linarith

/-- **Subgoal** (Proposition 5.5): `∑_k a_k = a_0 + ∑_{k ≥ 1} a_k`. -/
theorem sum_eq_first_add (p : Partition T) (hm : 0 < p.m) (a : Fin p.m → ℝ) :
    ∑ k, a k = a ⟨0, hm⟩ + ∑ i ∈ Finset.univ.filter (fun i : Fin p.m => 1 ≤ i.val), a i := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin p.m => 1 ≤ i.val), add_comm]
  congr 1
  have he : Finset.univ.filter (fun i : Fin p.m => ¬ 1 ≤ i.val) = {⟨0, hm⟩} := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
    omega
  rw [he, Finset.sum_singleton]

/-- **Subgoal** (Proposition 5.5, eq. (direct-integral), deterministic assembly by the trapezoid
decomposition). Along a path `ω`, suppose the Itô identity `f(ω(t)) - f(ω(0)) = I(t) + ½ W(t)`
holds on `[0, T]`, the covariation sums `C_n` converge to `W` uniformly, the straddling
increments of `f(ω(·))` vanish uniformly, and the total trapezoid error
`∑_k |f(b_k) - f(a_k) - G(a_k)·Δ_k - ½(G(b_k) - G(a_k))·Δ_k|` tends to zero. Then the left sums
`S_n(t) = ∑_{t_{k+1} ≤ t} G(a_k)·Δ_k` converge to `I` uniformly on `[0, T]`
(`S_n = f(ω(τ_n t)) - f(ω(0)) - ½ C_n - ∑ (trapezoid errors)`). -/
theorem tendstoUniformlyOn_integral_of_trapezoid {π : ℕ → Partition T} {f : Rd d → ℝ}
    {G : Rd d → Rd d} {ω : ℝ → Rd d} {I W : ℝ → ℝ}
    (hIto : ∀ t ∈ Icc 0 T, f (ω t) - f (ω 0) = I t + 1 / 2 * W t)
    (hcov : TendstoUniformlyOn (fun n t => ∑ i ∈ Finset.univ.filter (fun i => (π n).right i ≤ t),
        ⟪G (ω ((π n).right i)) - G (ω ((π n).left i)), ω ((π n).right i) - ω ((π n).left i)⟫)
      W atTop (Icc 0 T))
    (hstr : TendstoUniformlyOn (fun n t => ∑ k ∈ Finset.univ.filter
        (fun k => (π n).left k < t ∧ t < (π n).right k), (f (ω t) - f (ω ((π n).left k))))
      (fun _ => 0) atTop (Icc 0 T))
    (hE : Tendsto (fun n => ∑ k : Fin (π n).m,
      |f (ω ((π n).right k)) - f (ω ((π n).left k)) -
        ⟪G (ω ((π n).left k)), ω ((π n).right k) - ω ((π n).left k)⟫ -
        1 / 2 * ⟪G (ω ((π n).right k)) - G (ω ((π n).left k)),
          ω ((π n).right k) - ω ((π n).left k)⟫|) atTop (𝓝 0)) :
    TendstoUniformlyOn (fun n t => ∑ i ∈ Finset.univ.filter (fun i => (π n).right i ≤ t),
        ⟪G (ω ((π n).left i)), ω ((π n).right i) - ω ((π n).left i)⟫) I atTop (Icc 0 T) := by
  refine Metric.tendstoUniformlyOn_iff.2 fun ε hε => ?_
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 hcov (ε / 2) (by positivity),
    Metric.tendstoUniformlyOn_iff.1 hstr (ε / 4) (by positivity),
    hE.eventually (gt_mem_nhds (show (0 : ℝ) < ε / 4 by positivity))] with n h1 h2 h3 t ht
  have h1 := h1 t ht
  have h2 := h2 t ht
  rw [Real.dist_eq] at h1
  rw [dist_zero_left, Real.norm_eq_abs] at h2
  set φ : Rd d → Rd d → ℝ := fun a b => f b - f a with hφdef
  have htel : f (ω t) - f (ω 0) =
      ∑ k ∈ Finset.univ.filter (fun k => (π n).right k ≤ t),
        (f (ω ((π n).right k)) - f (ω ((π n).left k))) +
      ∑ k ∈ Finset.univ.filter (fun k => (π n).left k < t ∧ t < (π n).right k),
        (f (ω t) - f (ω ((π n).left k))) := by
    rw [theorem_5_1.ito_at.sub_eq_sum_stopped (π n) f ω ht]
    exact theorem_5_1.ito_at.stopped_sum_eq (π n) φ (fun a => by simp [hφdef]) ω t
  have hsplit : ∑ k ∈ Finset.univ.filter (fun k => (π n).right k ≤ t),
        (f (ω ((π n).right k)) - f (ω ((π n).left k))) =
      ∑ i ∈ Finset.univ.filter (fun i => (π n).right i ≤ t),
        ⟪G (ω ((π n).left i)), ω ((π n).right i) - ω ((π n).left i)⟫ +
      1 / 2 * ∑ i ∈ Finset.univ.filter (fun i => (π n).right i ≤ t),
        ⟪G (ω ((π n).right i)) - G (ω ((π n).left i)), ω ((π n).right i) - ω ((π n).left i)⟫ +
      ∑ k ∈ Finset.univ.filter (fun k => (π n).right k ≤ t),
        (f (ω ((π n).right k)) - f (ω ((π n).left k)) -
          ⟪G (ω ((π n).left k)), ω ((π n).right k) - ω ((π n).left k)⟫ -
          1 / 2 * ⟪G (ω ((π n).right k)) - G (ω ((π n).left k)),
            ω ((π n).right k) - ω ((π n).left k)⟫) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  have hEle : |∑ k ∈ Finset.univ.filter (fun k => (π n).right k ≤ t),
        (f (ω ((π n).right k)) - f (ω ((π n).left k)) -
          ⟪G (ω ((π n).left k)), ω ((π n).right k) - ω ((π n).left k)⟫ -
          1 / 2 * ⟪G (ω ((π n).right k)) - G (ω ((π n).left k)),
            ω ((π n).right k) - ω ((π n).left k)⟫)| < ε / 4 :=
    ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.filter_subset _ _) fun _ _ _ => abs_nonneg _)).trans_lt h3
  have hI := hIto t ht
  rw [Real.dist_eq]
  rw [abs_lt] at h1 h2 hEle ⊢
  constructor <;> linarith


/-- **Subgoal** (Proposition 5.5): `u = x + y - ½ z ⇒ |u| ≤ |x| + |y| + |z|`. -/
theorem abs_le_three {u x y z : ℝ} (h : u = x + y - 1 / 2 * z) : |u| ≤ |x| + |y| + |z| := by
  rw [h, abs_le]
  constructor <;> linarith [le_abs_self x, neg_abs_le x, le_abs_self y, neg_abs_le y,
    le_abs_self z, neg_abs_le z]

/-- **Subgoal** (Proposition 5.5, eq. (direct-integral), splitting a trapezoid error): if
`h = F - f` and `v = G - g` at `a, b`, the trapezoid error of `(F, G)` is at most that of `(f, g)`
plus the Taylor and covariation remainders of `(h, v)`. -/
theorem abs_trapezoid_split {a b : Rd d} {Fa Fb fa fb ha hb : ℝ} {Ga Gb ga gb va vb : Rd d}
    (hFa : ha = Fa - fa) (hFb : hb = Fb - fb) (hva : va = Ga - ga) (hvb : vb = Gb - gb) :
    |Fb - Fa - ⟪Ga, b - a⟫ - 1 / 2 * ⟪Gb - Ga, b - a⟫| ≤
      |fb - fa - ⟪ga, b - a⟫ - 1 / 2 * ⟪gb - ga, b - a⟫| + |hb - ha - ⟪va, b - a⟫| +
        |⟪vb - va, b - a⟫| := by
  refine abs_le_three ?_
  rw [hFa, hFb, hva, hvb]
  simp only [inner_sub_left]
  ring

/-- **Subgoal** (Proposition 5.5, eq. (direct-covariation), under M₂ < ∞ (Remark 5.6) and given
continuity of F(B(·))). Under the hypotheses of Corollary 5.3, with M₂ < ∞ and a finite-valued
representative G of ∇F agreeing with the precise representative at Lebesgue points, there is a
polar set E such that for x ∉ E, P_x-a.s., if t ↦ F(B(t)) is continuous on [0, T] then
C_n → [∇F(B), B]_π and S_n → ∫_0^· ∇F(B) d^π B uniformly on [0, T] (eq. (direct-integral), by
the trapezoid decomposition S_n = F(B(τ_n t)) - F(x) - ½ C_n - ∑ (trapezoid errors), Theorem 5.1
and the continuity of F(B(·))). Continuity of F(B(·)) on [0, T] (supplied by Proposition 5.4) controls both the straddling
interval t_k < t < t_{k+1} uniformly in t (`tendstoUniformlyOn_straddle`) and the function
increment F(b_1^n) → F(x) on the first interval; the right-endpoint gradient term
⟨G(b_1^n), b_1^n - x⟩ in the first trapezoid error is controlled by the right-endpoint Taylor
estimate (`tendsto_first_taylor`), finiteness of the Hessian potential at x (Lemma A.1), and
Theorem 5.2 eq. (20) applied to M|∇²F|. -/
theorem exists_polar_ae_tendstoUniformlyOn_cov (hd : 0 < d) (hT : 0 < T) {p : ℝ} (hp : 1 < p)
    {π : ℕ → Partition T} (hπ : MeshSummable π (min p 2))
    (hM : BddAbove (successiveRatioBound.ratios π)) {η : Rd d → ℝ} (hη : IsStandardMollifier η)
    {F : Rd d → ℝ} (hFp : MemW 2 (ENNReal.ofReal p) F) (hF1 : MemW 2 1 F)
    {G : Rd d → Rd d} (hG : IsWeakGradient F G)
    (hGv : ∀ z, (∀ i, IsLebesguePoint (fun w => Rd.coord i (G w)) z) →
      G z = preciseRepresentative.vec G z)
    {H : Rd d → (Rd d →L[ℝ] Rd d)} (hH : IsWeakHessian F H) (hHs : StronglyMeasurable H) :
    ∃ E : Set (Rd d), IsBrownianPolar d T E ∧ ∀ x ∉ E,
      ∀ᵐ ω ∂CanonicalWienerSpace.P (T := T) x,
        ContinuousOn (fun t => preciseRepresentative F (CanonicalWienerSpace.B t ω)) (Icc 0 T) →
        ∃ S : ApproximatingSequence π (CanonicalWienerSpace.path ω) (preciseRepresentative F) H,
          S.seq = standardMollification η F ∧
          TendstoUniformlyOn (fun n t => ∑ i ∈ Finset.univ.filter (fun i => (π n).right i ≤ t),
              ⟪G (CanonicalWienerSpace.B ((π n).right i) ω) -
                  G (CanonicalWienerSpace.B ((π n).left i) ω),
                CanonicalWienerSpace.B ((π n).right i) ω -
                  CanonicalWienerSpace.B ((π n).left i) ω⟫)
            (weakCovariation S) atTop (Icc 0 T) ∧
          TendstoUniformlyOn (fun n t => ∑ i ∈ Finset.univ.filter (fun i => (π n).right i ≤ t),
              ⟪G (CanonicalWienerSpace.B ((π n).left i) ω),
                CanonicalWienerSpace.B ((π n).right i) ω -
                  CanonicalWienerSpace.B ((π n).left i) ω⟫)
            (weakPathwiseIntegral S) atTop (Icc 0 T) := by
  have hsum := hπ.summable_mesh (lt_min hp one_lt_two) (min_le_right _ _)
  have hmesh := appendix_B.tendsto_mesh_of_meshSummable hπ (lt_min hp one_lt_two) (min_le_right _ _)
  have hp0 : (0 : ℝ) < p := by linarith
  -- the subsequence of mollifications and the differences H_m = F - F_m
  obtain ⟨m, hm1, hmtop, hmfin, hmsum⟩ := exists_subseq_hessian hp hη hFp hF1 hG hH hHs
  set Fm : ℕ → Rd d → ℝ := standardMollification η F with hFm
  have hmem : ∀ k, 1 ≤ k → ContDiffBounded 2 (Fm k) ∧ MemW 2 1 (Fm k) := fun k hk =>
    corollary_5_3.mollify_mem hF1 (corollary_5_3.contDiff_scale hη k)
      (corollary_5_3.hasCompactSupport_scale hη hk)
  have hcH : ∀ k, 1 ≤ k → Continuous (smoothHessian (Fm k)) := fun k hk =>
    (theorem_5_1.smoothHessian_continuous_bounded (hmem k hk).1).1
  have hgr : ∀ k, 1 ≤ k → ContDiffBounded 1 (gradient (Fm k)) := fun k hk =>
    follmer_ito_formula.contDiffBounded_gradient (hmem k hk).1
  set Gd : ℕ → Rd d → Rd d := fun j z => G z - gradient (Fm (m j)) z with hGd
  set Hd : ℕ → Rd d → (Rd d →L[ℝ] Rd d) := fun j z => H z - smoothHessian (Fm (m j)) z with hHd
  have hdW : ∀ j, MemW 2 1 (fun z => F z - Fm (m j) z) := fun j => memW_sub hF1 (hmem _ (hm1 j)).2
  have hdG : ∀ j, IsWeakGradient (fun z => F z - Fm (m j) z) (Gd j) := fun j =>
    isWeakGradient_sub hG (isWeakGradient_gradient ((hmem _ (hm1 j)).1.1.of_le (by norm_num)))
  have hdH : ∀ j, IsWeakHessian (fun z => F z - Fm (m j) z) (Hd j) := fun j =>
    isWeakHessian_sub hH (PathwiseSobolevSpace.isWeakHessian_smoothHessian (hmem _ (hm1 j)).1.1)
  have hdHm : ∀ j, Measurable fun z => ‖Hd j z‖ := fun j =>
    (hHs.sub (hcH _ (hm1 j)).stronglyMeasurable).measurable.norm
  -- the maximal function of the Hessian
  have hHint : Integrable H := theorem_2_1_second.integrable_hessian hF1 hH
  have hHp : ∫⁻ z, ‖H z‖ₑ ^ p ≠ ∞ := by
    have h := appendix_B.lintegral_enorm_rpow_ne_top (by linarith)
      (corollary_5_3.memLp_of_isWeakHessian hFp hH).norm
    simpa [enorm_norm] using h
  have hgfull : ∀ z, localMaximalFunction.full H z =
      localMaximalFunction.full (fun z => ‖H z‖) z := fun z => (full_norm H z).symm
  have hgm : Measurable (maxFn H) := by
    have : maxFn H = fun z => (localMaximalFunction.full (fun z => ‖H z‖) z).toReal := by
      funext z; simp only [maxFn, hgfull]
    rw [this]; exact (localMaximalFunction.measurable_full _).ennreal_toReal
  have hgLp : MemLp (maxFn H) (ENNReal.ofReal p) := by
    rw [memLp_iff, eLpNorm_eq_lintegral_rpow_enorm_toReal
      (by rw [Ne, ENNReal.ofReal_eq_zero, not_le]; exact hp0) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hp0.le]
    rotate_left
    · exact hgm.aestronglyMeasurable
    refine ENNReal.rpow_lt_top_of_nonneg (by positivity) ?_
    have hfin : ∫⁻ z, localMaximalFunction.full (fun z => ‖H z‖) z ^ p ≠ ∞ := by
      refine ne_top_of_le_ne_top ?_ (hardyLittlewood.lintegral_rpow_le_full hHs.measurable.norm hp)
      refine ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (by finiteness)) ?_) (by simpa [enorm_norm] using hHp)
      exact ENNReal.div_ne_top (ENNReal.rpow_ne_top_of_nonneg (by linarith) (by simp))
        (by simp [hp])
    refine ne_top_of_le_ne_top hfin (lintegral_mono fun z => ?_)
    simp only [maxFn, hgfull]
    rw [Real.enorm_eq_ofReal ENNReal.toReal_nonneg]
    exact ENNReal.rpow_le_rpow ENNReal.ofReal_toReal_le hp0.le
  set N := {z | localMaximalFunction.full (fun z => ‖H z‖) z = ⊤}
  have hN : volume N = 0 := volume_full_eq_top hHs.measurable.norm hp (by simpa [enorm_norm] using hHp)
  -- the polar sets
  obtain ⟨E1, hE1, hC53⟩ := corollary_5_3 hd hT hp hπ hη hFp hF1
  have hE2 : IsBrownianPolar d T {x | ¬ IsLebesguePoint F x} := by
    have h29 := theorem_2_9.proof d 2 hp hFp
    rw [Nat.cast_ofNat] at h29
    exact (IsBrownianPolar.iff_isNull hT _).2 (besselCapacity.IsNull.one_two_of_two_p hp h29)
  obtain ⟨E3, hE3, hA1, -⟩ := lemma_A_1 T hHint.norm
  obtain ⟨E4, hE4, h4⟩ := theorem_5_2 hd hT hp hπ (h := fun _ => (1 : ℝ)) measurable_const
    (fun R => memLp_indicator_const _
      (Metric.isClosed_closedBall (x := (0 : Rd d)) (ε := R)).measurableSet.nullMeasurableSet 1
      (Or.inr measure_closedBall_lt_top.ne))
  obtain ⟨E5, hE5, h5⟩ := theorem_5_2 hd hT hp hπ hgm
    (fun R => hgLp.indicator
      (Metric.isClosed_closedBall (x := (0 : Rd d)) (ε := R)).measurableSet.nullMeasurableSet)
  obtain ⟨Cc, hCc0, hCc⟩ := exists_polar_ae_limsup_le hd hT hp hπ hM
  choose E6 hE6 h6 using fun j => hCc _ _ _ (hdW j) (hdG j) (hdH j) (hdHm j) (hmfin j)
  obtain ⟨E7, hE7, h7⟩ := appendix_B.exists_polar_ae_tendsto_timeIntegral_zero hT hp.le
    (f := fun j => localMaximalFunction.full (fun z => ‖Hd j z‖)) (fun j =>
      localMaximalFunction.measurable_full _) hmsum
  refine ⟨E1 ∪ {x | ¬ IsLebesguePoint F x} ∪ E3 ∪ E4 ∪ E5 ∪ (⋃ j, E6 j) ∪ E7,
    appendix_B.isBrownianPolar_union (appendix_B.isBrownianPolar_union
      (appendix_B.isBrownianPolar_union (appendix_B.isBrownianPolar_union
        (appendix_B.isBrownianPolar_union (appendix_B.isBrownianPolar_union hE1 hE2) hE3) hE4) hE5)
      (IsBrownianPolar.iUnion hE6)) hE7, fun x hx => ?_⟩
  simp only [mem_union, mem_iUnion, not_or, not_exists, Set.mem_ofPred_eq, not_not] at hx
  obtain ⟨⟨⟨⟨⟨⟨hx1, hx2⟩, hx3⟩, hx4⟩, hx5⟩, hx6⟩, hx7⟩ := hx
  obtain ⟨A, hAm, hA1', hA, htr⟩ := hC53 x hx1
  have hP := CanonicalWienerSpace.isProbabilityMeasure_P (d := d) (T := T) x
  have hAae : ∀ᵐ ω ∂CanonicalWienerSpace.P (T := T) x, ω ∈ A :=
    (prob_compl_eq_zero_iff hAm).2 hA1'
  have hq1 := ae_all_iff.2 fun i : Fin d =>
    appendix_B.ae_tendsto_discreteQV_inner hT hsum x (Rd.basisVec i)
  have hq2 := ae_all_iff.2 fun i : Fin d => ae_all_iff.2 fun j : Fin d =>
    appendix_B.ae_tendsto_discreteQV_inner hT hsum x (Rd.basisVec i + Rd.basisVec j)
  have h6' := ae_all_iff.2 fun j => h6 j x (hx6 j)
  filter_upwards [hAae, htr H hH hHs, hq1, hq2, appendix_B.ae_hasQuadraticVariation hT hsum x,
    brownianIto.ae_path_zero hT.le x, h4 x hx4, h5 x hx5, h6', h7 x hx7,
    ae_forall_notMem_of_null x π hN] with ω hωA htrω hq1ω hq2ω hQVω h0 h4ω h5ω h6ω h7ω hNω
  intro hcont
  have hω := appendix_B.continuousOn_path ω
  have hosc := pathOscillation.vanishes_of_mesh hω hmesh
  have h0mem : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT.le⟩
  obtain ⟨hQV, -⟩ := hQVω
  obtain ⟨hFS, hS⟩ := hA ω hωA
  obtain ⟨S, hSseq⟩ := hS H hH
  obtain ⟨hint, hlim, -⟩ := htrω hωA hQV
  have hlim' : Tendsto (fun k => ∫⁻ z, ‖smoothHessian (S.seq k) z - H z‖ₑ
      ∂weightedOccupationMeasure hQV) atTop (𝓝 0) := by rw [hSseq]; exact hlim
  obtain ⟨hvar, -, -, -, hW0⟩ := theorem_5_1_covariation hω hQV hosc hFS hH S
    hHs.aestronglyMeasurable hlim'
  refine ⟨S, hSseq, ?_⟩
  rw [hSseq] at hvar
  have hvarm := hvar.comp hmtop
  have hBm : Measurable fun s => CanonicalWienerSpace.B (d := d) (T := T) s ω :=
    (brownianHitting.measurable_B_uncurry (d := d) hT.le).comp (measurable_id.prodMk measurable_const)
  -- quadratic variation sums
  obtain ⟨-, -, -, h20⟩ := h4ω
  have hqv : ∀ t ∈ Icc 0 T, Tendsto (fun n => ∑ i ∈ Finset.univ.filter (fun i => (π n).right i ≤ t),
      ‖CanonicalWienerSpace.B ((π n).right i) ω - CanonicalWienerSpace.B ((π n).left i) ω‖ ^ 2)
      atTop (𝓝 (d * t)) := fun t ht => by
    have := h20.tendsto_at ht
    simpa using this
  -- the first interval
  have hm0 : ∀ n, 0 < (π n).m := fun n => m_pos hT (π n)
  set τ : ℕ → ℝ := fun n => (π n).right ⟨0, hm0 n⟩ with hτdef
  have hτpos : ∀ n, 0 < τ n := fun n => by
    have := (π n).left_lt_right ⟨0, hm0 n⟩
    rw [left_first] at this
    exact this
  have hτ : Tendsto τ atTop (𝓝[Icc 0 T] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => (π n).t_mem _⟩
    refine squeeze_zero (fun n => (hτpos n).le) (fun n => ?_) hmesh
    have := (π n).gap_le_mesh ⟨0, hm0 n⟩
    rw [left_first, sub_zero] at this
    exact this
  have hleft0 : ∀ n, CanonicalWienerSpace.B ((π n).left ⟨0, hm0 n⟩) ω = x := fun n => by
    rw [left_first]; exact h0
  set y : ℕ → Rd d := fun n => CanonicalWienerSpace.B (τ n) ω with hydef
  have hy : Tendsto y atTop (𝓝 x) := by
    have := (hω 0 h0mem).tendsto.comp hτ
    rw [h0] at this
    exact this
  have hyN : ∀ n, y n ∉ N := fun n => hNω n (Fin.succ ⟨0, hm0 n⟩) (hτpos n)
  have hfullne : ∀ z, z ∉ N → localMaximalFunction.full H z ≠ ⊤ := fun z hz => by
    rw [hgfull]; exact hz
  have hLebG : ∀ z, z ∉ N → G z = preciseRepresentative.vec G z := fun z hz =>
    hGv z (isLebesguePoint_coord_of_full_ne_top hd hF1 hG hH (hfullne z hz))
  -- |y_n - x|^2 M|∇²F|(y_n) → 0, from eq. (20) for M|∇²F| at t = t_1^n
  obtain ⟨-, ⟨hIo, -⟩, -, h20M⟩ := h5ω
  have hu : Tendsto (fun n => ‖y n - x‖ ^ 2 * maxFn H (y n)) atTop (𝓝 0) := by
    have hprim : ContinuousOn (fun t => ∫ s in (0 : ℝ)..t, maxFn H (CanonicalWienerSpace.B s ω))
        (Icc 0 T) := by
      have h := intervalIntegral.continuousOn_primitive_interval (μ := volume) (a := 0) (b := T)
        (hIo.mono_set (by rw [uIcc_of_le hT.le]))
      rwa [uIcc_of_le hT.le] at h
    have hc0 : ContinuousWithinAt (fun t => (d : ℝ) * ∫ s in (0 : ℝ)..t,
        maxFn H (CanonicalWienerSpace.B s ω)) (Icc 0 T) 0 :=
      (continuousOn_const.mul hprim) 0 h0mem
    have hS := h20M.tendsto_comp hc0 hτ
    simp only [intervalIntegral.integral_same, mul_zero] at hS
    refine squeeze_zero (fun n => mul_nonneg (by positivity) ENNReal.toReal_nonneg) (fun n => ?_) hS
    have hmem : (⟨0, hm0 n⟩ : Fin (π n).m) ∈
        Finset.univ.filter (fun i => (π n).right i ≤ τ n) := by simp [hτdef]
    have h := Finset.single_le_sum (f := fun i => ‖CanonicalWienerSpace.B ((π n).right i) ω -
        CanonicalWienerSpace.B ((π n).left i) ω‖ ^ 2 * maxFn H (CanonicalWienerSpace.B ((π n).right i) ω))
      (fun i _ => mul_nonneg (by positivity) ENNReal.toReal_nonneg) hmem
    simp only [hleft0] at h
    exact h
  have hxA : ∫⁻ z, ‖H z‖ₑ * ENNReal.ofReal (potentialProfile d ‖z - x‖) < ⊤ := by
    have := hA1 x hx3
    simpa [enorm_norm] using this
  have hR2 := tendsto_first_taylor hd hF1 hG hH hx2 hxA hy (fun n => hfullne _ (hyN n)) hu
  have hFy : Tendsto (fun n => preciseRepresentative F (y n)) atTop
      (𝓝 (preciseRepresentative F x)) := by
    have := (hcont 0 h0mem).tendsto.comp hτ
    have e : CanonicalWienerSpace.B 0 ω = x := h0
    rw [e] at this
    exact this
  have hGx : Tendsto (fun n => ⟪G x, y n - x⟫) atTop (𝓝 0) := by
    have := (tendsto_const_nhds (x := G x)).inner (𝕜 := ℝ) (hy.sub_const x)
    simpa using this
  have hfirstF : Tendsto (fun n => ⟪G (y n) - G x, y n - x⟫) atTop (𝓝 0) := by
    have h := (hR2.add (hFy.sub_const (preciseRepresentative F x))).sub hGx
    simp only [sub_self, add_zero] at h
    refine h.congr fun n => ?_
    rw [hLebG _ (hyN n), inner_sub_left, ← neg_sub (y n) x, inner_neg_right]
    ring
  -- the approximation scheme
  set e : ℕ → ℝ := fun j => Cc * (d * (1 + successiveRatioBound π) *
    ∫ s in (0 : ℝ)..T, maxFn (Hd j) (CanonicalWienerSpace.B s ω)) with hedef
  set c : ℕ → ℝ := fun j => (eVariationOn (fun t => pathwiseCovariation π (gradient (Fm (m j)))
    (CanonicalWienerSpace.path ω) t - weakCovariation S t) (Icc 0 T)).toReal with hcdef
  have hmaxm : ∀ j, Measurable (maxFn (Hd j)) := fun j => by
    have : maxFn (Hd j) = fun z => (localMaximalFunction.full (fun z => ‖Hd j z‖) z).toReal := by
      funext z; simp only [maxFn, full_norm]
    rw [this]; exact (localMaximalFunction.measurable_full _).ennreal_toReal
  have hI : Tendsto (fun j => ∫ s in (0 : ℝ)..T, maxFn (Hd j) (CanonicalWienerSpace.B s ω))
      atTop (𝓝 0) := by
    have hfin := h7ω.eventually (gt_mem_nhds ENNReal.zero_lt_top)
    have hR := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h7ω
    rw [ENNReal.toReal_zero] at hR
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hR
      (Eventually.of_forall fun j => intervalIntegral.integral_nonneg hT.le
        fun s _ => ENNReal.toReal_nonneg) ?_
    filter_upwards [hfin] with j hj
    rw [intervalIntegral.integral_of_le hT.le, Function.comp_apply]
    have hmeas : AEStronglyMeasurable (fun s => maxFn (Hd j) (CanonicalWienerSpace.B s ω))
        (volume.restrict (Ioc 0 T)) := ((hmaxm j).comp hBm).aestronglyMeasurable
    refine (integral_eq_lintegral_of_nonneg_ae (f := fun s => maxFn (Hd j) (CanonicalWienerSpace.B s ω))
      (ae_of_all _ fun s => ENNReal.toReal_nonneg) hmeas).trans_le ?_
    refine ENNReal.toReal_mono hj.ne (lintegral_mono fun s => ?_)
    simp only [maxFn, full_norm]
    exact ENNReal.ofReal_toReal_le
  have he : Tendsto e atTop (𝓝 0) := by
    have := (hI.const_mul ((d : ℝ) * (1 + successiveRatioBound π))).const_mul Cc
    simpa [hedef] using this
  have hc : Tendsto c atTop (𝓝 0) := by
    have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hvarm
    simpa [hcdef, Function.comp_def] using this
  have hcov : TendstoUniformlyOn (fun n t => ∑ i ∈ Finset.univ.filter (fun i => (π n).right i ≤ t),
      ⟪G (CanonicalWienerSpace.B ((π n).right i) ω) -
          G (CanonicalWienerSpace.B ((π n).left i) ω),
        CanonicalWienerSpace.B ((π n).right i) ω -
          CanonicalWienerSpace.B ((π n).left i) ω⟫)
      (weakCovariation S) atTop (Icc 0 T) := by
    refine tendstoUniformlyOn_of_approx_eventually
      (Fj := fun j n t => ∑ i ∈ Finset.univ.filter (fun i => (π n).right i ≤ t),
        ⟪gradient (Fm (m j)) (CanonicalWienerSpace.B ((π n).right i) ω) -
            gradient (Fm (m j)) (CanonicalWienerSpace.B ((π n).left i) ω),
          CanonicalWienerSpace.B ((π n).right i) ω - CanonicalWienerSpace.B ((π n).left i) ω⟫)
      (Gj := fun j t => pathwiseCovariation π (gradient (Fm (m j))) (CanonicalWienerSpace.path ω) t)
      (fun j => tendstoUniformlyOn_cov_smooth hmesh hQV hq1ω hq2ω hqv (hgr _ (hm1 j))) he hc
      (Eventually.of_forall fun j => fun ε hε => ?_) ?_
    · -- the comparison with F_{m_j}
      obtain ⟨K, -, hK⟩ := exists_abs_inner_le (hgr _ (hm1 j))
      have hfirstk : Tendsto (fun n => ⟪gradient (Fm (m j)) (y n) - gradient (Fm (m j)) x, y n - x⟫)
          atTop (𝓝 0) := by
        have hb : Tendsto (fun n => K * ‖y n - x‖ ^ 2) atTop (𝓝 0) := by
          have := ((hy.sub_const x).norm.pow 2).const_mul K
          simpa using this
        exact squeeze_zero_norm (fun n => (hK x (y n)).trans_eq rfl) hb
      obtain ⟨hbdd, hls⟩ := (h6ω j).1
      have hev := eventually_lt_of_limsup_lt (lt_of_le_of_lt hls (by linarith : e j < e j + ε / 2)) hbdd
      have hε4 : 0 < ε / 4 := by positivity
      have hF1' : Tendsto (fun n => |⟪G (y n) - G x, y n - x⟫|) atTop (𝓝 0) := by
        simpa using hfirstF.abs
      have hk1' : Tendsto (fun n => |⟪gradient (Fm (m j)) (y n) - gradient (Fm (m j)) x, y n - x⟫|)
          atTop (𝓝 0) := by
        simpa using hfirstk.abs
      filter_upwards [hev, hF1'.eventually (gt_mem_nhds hε4), hk1'.eventually (gt_mem_nhds hε4)]
        with n hn hn1 hn2 t ht
      have hsplit := abs_sum_sub_le (π n) (hm0 n) t
        (fun i => ⟪G (CanonicalWienerSpace.B ((π n).right i) ω) -
            G (CanonicalWienerSpace.B ((π n).left i) ω),
          CanonicalWienerSpace.B ((π n).right i) ω - CanonicalWienerSpace.B ((π n).left i) ω⟫)
        (fun i => ⟪gradient (Fm (m j)) (CanonicalWienerSpace.B ((π n).right i) ω) -
            gradient (Fm (m j)) (CanonicalWienerSpace.B ((π n).left i) ω),
          CanonicalWienerSpace.B ((π n).right i) ω - CanonicalWienerSpace.B ((π n).left i) ω⟫)
      have hrest : ∑ i ∈ Finset.univ.filter (fun i : Fin (π n).m => 1 ≤ i.val),
          |⟪G (CanonicalWienerSpace.B ((π n).right i) ω) -
            G (CanonicalWienerSpace.B ((π n).left i) ω),
          CanonicalWienerSpace.B ((π n).right i) ω - CanonicalWienerSpace.B ((π n).left i) ω⟫ -
          ⟪gradient (Fm (m j)) (CanonicalWienerSpace.B ((π n).right i) ω) -
            gradient (Fm (m j)) (CanonicalWienerSpace.B ((π n).left i) ω),
          CanonicalWienerSpace.B ((π n).right i) ω - CanonicalWienerSpace.B ((π n).left i) ω⟫| =
          covRemSum (Gd j) (π n) ω := by
        unfold covRemSum
        refine Finset.sum_congr rfl fun i hi => ?_
        have hi1 : 1 ≤ i.val := (Finset.mem_filter.1 hi).2
        have hl := pos_left_of_one_le (π n) i hi1
        have hr := hl.trans ((π n).left_lt_right i)
        have hvec : ∀ z, z ∉ N → preciseRepresentative.vec (Gd j) z = G z - gradient (Fm (m j)) z :=
          fun z hz => by
            rw [hLebG z hz]
            exact vec_sub_continuous (fun i => (hG i).2.1) (hgr _ (hm1 j)).1.continuous
              (isLebesguePoint_coord_of_full_ne_top hd hF1 hG hH (hfullne z hz))
        rw [hvec (CanonicalWienerSpace.B ((π n).left i) ω) (hNω n i.castSucc hl),
          hvec (CanonicalWienerSpace.B ((π n).right i) ω) (hNω n i.succ hr), ← inner_sub_left]
        congr 2
        abel
      have hfirst : |⟪G (CanonicalWienerSpace.B ((π n).right ⟨0, hm0 n⟩) ω) -
            G (CanonicalWienerSpace.B ((π n).left ⟨0, hm0 n⟩) ω),
          CanonicalWienerSpace.B ((π n).right ⟨0, hm0 n⟩) ω -
            CanonicalWienerSpace.B ((π n).left ⟨0, hm0 n⟩) ω⟫ -
          ⟪gradient (Fm (m j)) (CanonicalWienerSpace.B ((π n).right ⟨0, hm0 n⟩) ω) -
            gradient (Fm (m j)) (CanonicalWienerSpace.B ((π n).left ⟨0, hm0 n⟩) ω),
          CanonicalWienerSpace.B ((π n).right ⟨0, hm0 n⟩) ω -
            CanonicalWienerSpace.B ((π n).left ⟨0, hm0 n⟩) ω⟫| < ε / 2 := by
        rw [hleft0]
        have := abs_sub _ _ |>.trans_lt (add_lt_add hn1 hn2)
        linarith
      rw [hrest] at hsplit
      linarith
    · -- the limits
      filter_upwards [hvarm.eventually (gt_mem_nhds ENNReal.zero_lt_top)] with j hj t ht
      have hed := eVariationOn.edist_le (fun t => pathwiseCovariation π (gradient (Fm (m j)))
        (CanonicalWienerSpace.path ω) t - weakCovariation S t) h0mem ht
      simp only [pathwiseCovariation_zero, hW0, sub_zero, edist_dist] at hed
      have h := ENNReal.toReal_mono hj.ne hed
      rw [ENNReal.toReal_ofReal dist_nonneg, dist_zero_left, Real.norm_eq_abs] at h
      rw [abs_sub_comm]
      exact h

  refine ⟨hcov, ?_⟩
  -- eq. (direct-integral), by the trapezoid decomposition of the left sums
  have hIto := theorem_5_1 hω hQV hosc hFS hH S
  have hFloc : LocallyIntegrable F := (memLp_one_iff_integrable.1 hF1.1).locallyIntegrable
  have hE0 : Tendsto (fun n => |preciseRepresentative F (y n) - preciseRepresentative F x -
      ⟪G x, y n - x⟫ - 1 / 2 * ⟪G (y n) - G x, y n - x⟫|) atTop (𝓝 0) := by
    have h := ((hFy.sub_const (preciseRepresentative F x)).sub hGx).sub (hfirstF.const_mul (1 / 2))
    simp only [sub_self, mul_zero] at h
    simpa using h.abs
  have hrest : Tendsto (fun n => ∑ i ∈ Finset.univ.filter (fun i : Fin (π n).m => 1 ≤ i.val),
      |preciseRepresentative F (CanonicalWienerSpace.B ((π n).right i) ω) -
          preciseRepresentative F (CanonicalWienerSpace.B ((π n).left i) ω) -
          ⟪G (CanonicalWienerSpace.B ((π n).left i) ω),
            CanonicalWienerSpace.B ((π n).right i) ω - CanonicalWienerSpace.B ((π n).left i) ω⟫ -
          1 / 2 * ⟪G (CanonicalWienerSpace.B ((π n).right i) ω) -
              G (CanonicalWienerSpace.B ((π n).left i) ω),
            CanonicalWienerSpace.B ((π n).right i) ω - CanonicalWienerSpace.B ((π n).left i) ω⟫|) atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    obtain ⟨j, hj⟩ := (he.eventually (gt_mem_nhds (show (0 : ℝ) < ε / 4 by positivity))).exists
    obtain ⟨hbc, hlc⟩ := (h6ω j).1
    obtain ⟨hbt, hlt⟩ := (h6ω j).2
    have hev1 := eventually_lt_of_limsup_lt
      (lt_of_le_of_lt hlc (by linarith : e j < e j + ε / 8)) hbc
    have hev2 := eventually_lt_of_limsup_lt
      (lt_of_le_of_lt hlt (by linarith : e j < e j + ε / 8)) hbt
    have hsm : Tendsto (fun n => ∑ k : Fin (π n).m,
        |Fm (m j) (CanonicalWienerSpace.B ((π n).right k) ω) -
          Fm (m j) (CanonicalWienerSpace.B ((π n).left k) ω) -
          ⟪gradient (Fm (m j)) (CanonicalWienerSpace.B ((π n).left k) ω),
            CanonicalWienerSpace.B ((π n).right k) ω - CanonicalWienerSpace.B ((π n).left k) ω⟫ -
          1 / 2 * ⟪gradient (Fm (m j)) (CanonicalWienerSpace.B ((π n).right k) ω) -
              gradient (Fm (m j)) (CanonicalWienerSpace.B ((π n).left k) ω),
            CanonicalWienerSpace.B ((π n).right k) ω - CanonicalWienerSpace.B ((π n).left k) ω⟫|) atTop (𝓝 0) :=
      tendsto_sum_abs_trapezoid (ω := CanonicalWienerSpace.path ω) hω hQV hosc (hmem _ (hm1 j)).1
    have hvec : ∀ z, z ∉ N → preciseRepresentative.vec (Gd j) z = G z - gradient (Fm (m j)) z :=
      fun z hz => by
        rw [hLebG z hz]
        exact vec_sub_continuous (fun i => (hG i).2.1) (hgr _ (hm1 j)).1.continuous
          (isLebesguePoint_coord_of_full_ne_top hd hF1 hG hH (hfullne z hz))
    have hpr : ∀ z, z ∉ N → preciseRepresentative (fun w => F w - Fm (m j) w) z =
        preciseRepresentative F z - Fm (m j) z :=
      fun z hz => preciseRepresentative_sub_continuous hFloc (hmem _ (hm1 j)).1.1.continuous
        (isLebesguePoint_of_full_ne_top hd hF1 hG hH (hfullne z hz))
    filter_upwards [hev1, hev2, hsm.eventually (gt_mem_nhds (show (0 : ℝ) < ε / 4 by positivity))]
      with n h1 h2 h3
    beta_reduce at h1 h2 h3
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)]
    have hterm : ∀ i ∈ Finset.univ.filter (fun i : Fin (π n).m => 1 ≤ i.val),
        |preciseRepresentative F (CanonicalWienerSpace.B ((π n).right i) ω) -
          preciseRepresentative F (CanonicalWienerSpace.B ((π n).left i) ω) -
          ⟪G (CanonicalWienerSpace.B ((π n).left i) ω),
            CanonicalWienerSpace.B ((π n).right i) ω - CanonicalWienerSpace.B ((π n).left i) ω⟫ -
          1 / 2 * ⟪G (CanonicalWienerSpace.B ((π n).right i) ω) -
              G (CanonicalWienerSpace.B ((π n).left i) ω),
            CanonicalWienerSpace.B ((π n).right i) ω - CanonicalWienerSpace.B ((π n).left i) ω⟫| ≤
        |Fm (m j) (CanonicalWienerSpace.B ((π n).right i) ω) -
          Fm (m j) (CanonicalWienerSpace.B ((π n).left i) ω) -
          ⟪gradient (Fm (m j)) (CanonicalWienerSpace.B ((π n).left i) ω),
            CanonicalWienerSpace.B ((π n).right i) ω - CanonicalWienerSpace.B ((π n).left i) ω⟫ -
          1 / 2 * ⟪gradient (Fm (m j)) (CanonicalWienerSpace.B ((π n).right i) ω) -
              gradient (Fm (m j)) (CanonicalWienerSpace.B ((π n).left i) ω),
            CanonicalWienerSpace.B ((π n).right i) ω - CanonicalWienerSpace.B ((π n).left i) ω⟫| +
        |preciseRepresentative (fun w => F w - Fm (m j) w) (CanonicalWienerSpace.B ((π n).right i) ω) -
          preciseRepresentative (fun w => F w - Fm (m j) w) (CanonicalWienerSpace.B ((π n).left i) ω) -
          ⟪preciseRepresentative.vec (Gd j) (CanonicalWienerSpace.B ((π n).left i) ω),
            CanonicalWienerSpace.B ((π n).right i) ω - CanonicalWienerSpace.B ((π n).left i) ω⟫| +
        |⟪preciseRepresentative.vec (Gd j) (CanonicalWienerSpace.B ((π n).right i) ω) -
            preciseRepresentative.vec (Gd j) (CanonicalWienerSpace.B ((π n).left i) ω),
          CanonicalWienerSpace.B ((π n).right i) ω - CanonicalWienerSpace.B ((π n).left i) ω⟫| := by
      intro i hi
      have hi1 : 1 ≤ i.val := (Finset.mem_filter.1 hi).2
      have hl := pos_left_of_one_le (π n) i hi1
      have hr := hl.trans ((π n).left_lt_right i)
      exact abs_trapezoid_split (hpr _ (hNω n i.castSucc hl)) (hpr _ (hNω n i.succ hr))
        (hvec _ (hNω n i.castSucc hl)) (hvec _ (hNω n i.succ hr))
    have hsub : ∑ i ∈ Finset.univ.filter (fun i : Fin (π n).m => 1 ≤ i.val),
        |Fm (m j) (CanonicalWienerSpace.B ((π n).right i) ω) -
          Fm (m j) (CanonicalWienerSpace.B ((π n).left i) ω) -
          ⟪gradient (Fm (m j)) (CanonicalWienerSpace.B ((π n).left i) ω),
            CanonicalWienerSpace.B ((π n).right i) ω - CanonicalWienerSpace.B ((π n).left i) ω⟫ -
          1 / 2 * ⟪gradient (Fm (m j)) (CanonicalWienerSpace.B ((π n).right i) ω) -
              gradient (Fm (m j)) (CanonicalWienerSpace.B ((π n).left i) ω),
            CanonicalWienerSpace.B ((π n).right i) ω - CanonicalWienerSpace.B ((π n).left i) ω⟫| ≤ ∑ k : Fin (π n).m, |Fm (m j) (CanonicalWienerSpace.B ((π n).right k) ω) -
          Fm (m j) (CanonicalWienerSpace.B ((π n).left k) ω) -
          ⟪gradient (Fm (m j)) (CanonicalWienerSpace.B ((π n).left k) ω),
            CanonicalWienerSpace.B ((π n).right k) ω - CanonicalWienerSpace.B ((π n).left k) ω⟫ -
          1 / 2 * ⟪gradient (Fm (m j)) (CanonicalWienerSpace.B ((π n).right k) ω) -
              gradient (Fm (m j)) (CanonicalWienerSpace.B ((π n).left k) ω),
            CanonicalWienerSpace.B ((π n).right k) ω - CanonicalWienerSpace.B ((π n).left k) ω⟫| :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => abs_nonneg _
    have hsum := Finset.sum_le_sum hterm
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum
    have ht : ∑ i ∈ Finset.univ.filter (fun i : Fin (π n).m => 1 ≤ i.val), |preciseRepresentative (fun w => F w - Fm (m j) w) (CanonicalWienerSpace.B ((π n).right i) ω) -
          preciseRepresentative (fun w => F w - Fm (m j) w) (CanonicalWienerSpace.B ((π n).left i) ω) -
          ⟪preciseRepresentative.vec (Gd j) (CanonicalWienerSpace.B ((π n).left i) ω),
            CanonicalWienerSpace.B ((π n).right i) ω - CanonicalWienerSpace.B ((π n).left i) ω⟫| =
        taylorRemSum (fun w => F w - Fm (m j) w) (Gd j) (π n) ω := rfl
    have hc : ∑ i ∈ Finset.univ.filter (fun i : Fin (π n).m => 1 ≤ i.val), |⟪preciseRepresentative.vec (Gd j) (CanonicalWienerSpace.B ((π n).right i) ω) -
            preciseRepresentative.vec (Gd j) (CanonicalWienerSpace.B ((π n).left i) ω),
          CanonicalWienerSpace.B ((π n).right i) ω - CanonicalWienerSpace.B ((π n).left i) ω⟫| =
        covRemSum (Gd j) (π n) ω := rfl
    rw [ht, hc] at hsum
    linarith
  have hEall : Tendsto (fun n => ∑ k : Fin (π n).m, |preciseRepresentative F (CanonicalWienerSpace.B ((π n).right k) ω) -
          preciseRepresentative F (CanonicalWienerSpace.B ((π n).left k) ω) -
          ⟪G (CanonicalWienerSpace.B ((π n).left k) ω),
            CanonicalWienerSpace.B ((π n).right k) ω - CanonicalWienerSpace.B ((π n).left k) ω⟫ -
          1 / 2 * ⟪G (CanonicalWienerSpace.B ((π n).right k) ω) -
              G (CanonicalWienerSpace.B ((π n).left k) ω),
            CanonicalWienerSpace.B ((π n).right k) ω - CanonicalWienerSpace.B ((π n).left k) ω⟫|) atTop (𝓝 0) := by
    have h := hE0.add hrest
    rw [zero_add] at h
    refine h.congr' (Eventually.of_forall fun n => ?_)
    beta_reduce
    rw [sum_eq_first_add (π n) (hm0 n)]
    congr 1
    rw [hleft0]
  exact tendstoUniformlyOn_integral_of_trapezoid (ω := CanonicalWienerSpace.path ω)
    (f := preciseRepresentative F) hIto hcov (tendstoUniformlyOn_straddle hmesh hcont) hEall

end proposition_5_5

end WeakPathwiseIto
