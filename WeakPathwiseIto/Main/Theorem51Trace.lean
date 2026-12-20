/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache-2.0 license as described in file LICENSE.
-/
module

public import Mathlib
public import WeakPathwiseIto.Main.Theorem51Steps
public import WeakPathwiseIto.Occupation.WeightedOccupationMeasure
public import WeakPathwiseIto.Occupation.PathwiseSobolevSpace

/-! # Steps of the proof of Theorem 5.1: the trace of the weak Hessian (eqs. (9), (10), (13), (15)) -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal RealInnerProductSpace

namespace WeakPathwiseIto

variable {T : ℝ} {d : ℕ}

namespace theorem_5_1

/-- **Subgoal** (Theorem 5.1 proof, eq. (15): the range `ω([0,T])` is bounded). -/
theorem exists_norm_le {ω : ℝ → Rd d} (hω : ContinuousOn ω (Icc 0 T)) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ t ∈ Icc 0 T, ‖ω t‖ ≤ R := by
  obtain ⟨R, hR⟩ := (isCompact_Icc.image_of_continuousOn hω).isBounded.exists_norm_le
  exact ⟨max R 0, le_max_right _ _, fun t ht => (hR _ (mem_image_of_mem ω ht)).trans (le_max_left _ _)⟩

/-- **Subgoal** (Theorem 5.1 proof, eq. (15): the single-increment densities have supports in a
common compact set). -/
theorem piece_eq_zero_of_lt_norm {a b x : Rd d} {R : ℝ} (ha : ‖a‖ ≤ R) (hb : ‖b‖ ≤ R)
    (hx : 2 * R < ‖x‖) : discreteOccupationDensity.piece a b x = 0 := by
  unfold discreteOccupationDensity.piece
  split_ifs with h
  · rfl
  · apply Set.indicator_of_notMem
    intro hxQ
    simp only [incrementBall, Metric.mem_closedBall] at hxQ
    have h1 : ‖midpoint ℝ a b‖ ≤ R := by
      have hm : midpoint ℝ a b = (2 : ℝ)⁻¹ • (a + b) := by
        rw [midpoint_eq_smul_add, invOf_eq_inv]
      rw [hm, norm_smul, Real.norm_of_nonneg (by norm_num)]
      have := norm_add_le a b
      linarith
    have h2 : dist a b ≤ 2 * R := by
      rw [dist_eq_norm]; exact (norm_sub_le a b).trans (by linarith)
    have h3 := norm_sub_norm_le x (midpoint ℝ a b)
    rw [← dist_eq_norm] at h3
    linarith

/-- **Subgoal** (Theorem 5.1 proof, eq. (15): the discrete densities vanish outside a common
ball). -/
theorem density_eq_zero_of_lt_norm {ω : ℝ → Rd d} {R : ℝ} (hR : ∀ t ∈ Icc 0 T, ‖ω t‖ ≤ R)
    (p : Partition T) {x : Rd d} (hx : 2 * R < ‖x‖) : discreteOccupationDensity p ω x = 0 :=
  Finset.sum_eq_zero fun i _ =>
    piece_eq_zero_of_lt_norm (hR _ (p.t_mem i.castSucc)) (hR _ (p.t_mem i.succ)) hx

/-- **Subgoal** (Theorem 5.1 proof: the weighted occupation measure `μ^T_ω` is finite). -/
theorem isFiniteMeasure_occupation {π : ℕ → Partition T} {ω : ℝ → Rd d}
    (hQV : HasQuadraticVariation π ω) : IsFiniteMeasure (weightedOccupationMeasure hQV) := by
  unfold weightedOccupationMeasure
  have : IsFiniteMeasure (hQV.traceMeasure.restrict (Icc 0 T)) := ⟨by
    rw [Measure.restrict_apply_univ]
    unfold HasQuadraticVariation.traceMeasure
    rw [StieltjesFunction.measure_Icc]
    exact ENNReal.ofReal_lt_top⟩
  infer_instance

/-- **Subgoal** (Theorem 5.1 proof: `μ^T_ω` is carried by the bounded range of `ω`). -/
theorem ae_norm_le {π : ℕ → Partition T} {ω : ℝ → Rd d} (hω : ContinuousOn ω (Icc 0 T))
    (hQV : HasQuadraticVariation π ω) {R : ℝ} (hR : ∀ t ∈ Icc 0 T, ‖ω t‖ ≤ R) :
    ∀ᵐ x ∂weightedOccupationMeasure hQV, ‖x‖ ≤ R := by
  unfold weightedOccupationMeasure
  rw [ae_map_iff (hω.aemeasurable measurableSet_Icc)
    (measurableSet_le continuous_norm.measurable measurable_const)]
  exact (ae_restrict_iff' measurableSet_Icc).2 (Eventually.of_forall fun t ht => hR t ht)

/-- **Subgoal** (Theorem 5.1 proof, eq. (15)): for continuous `h`,
`‖h‖_{W^0_{ω,π}} = ∫ |h| dμ^T_ω`, by Lemma 4.2, since a single compact set contains the
support of every measure `L^{π_n}_ω(z) dz`. -/
theorem occupationSeminorm_eq_lintegral {π : ℕ → Partition T} {ω : ℝ → Rd d}
    (hω : ContinuousOn ω (Icc 0 T)) (hQV : HasQuadraticVariation π ω)
    (hosc : pathOscillation.Vanishes ω π) {E : Type*} [NormedAddCommGroup E] {h : Rd d → E}
    (hh : Continuous h) :
    occupationSeminorm π ω h = ∫⁻ x, ‖h x‖ₑ ∂weightedOccupationMeasure hQV := by
  have := isFiniteMeasure_occupation hQV
  obtain ⟨R, hR0, hR⟩ := exists_norm_le hω
  let χ : ContDiffBump (0 : Rd d) := ⟨2 * R + 1, 2 * R + 2, by linarith, by linarith⟩
  set φ : Rd d → ℝ := fun x => ‖h x‖ * χ x with hφdef
  have hφ : Continuous φ := hh.norm.mul χ.continuous
  have hφc : HasCompactSupport φ := χ.hasCompactSupport.mul_left
  have hφ0 : ∀ x, 0 ≤ φ x := fun x => mul_nonneg (norm_nonneg _) χ.nonneg
  have hχ1 : ∀ x : Rd d, ‖x‖ ≤ 2 * R + 1 → χ x = 1 := fun x hx =>
    χ.one_of_mem_closedBall (by simpa using hx)
  have hkey : ∀ n x, ‖h x‖ * discreteOccupationDensity (π n) ω x =
      φ x * discreteOccupationDensity (π n) ω x := by
    intro n x
    by_cases hx : ‖x‖ ≤ 2 * R
    · rw [hφdef]; dsimp only; rw [hχ1 x (by linarith), mul_one]
    · rw [density_eq_zero_of_lt_norm hR (π n) (not_le.1 hx), mul_zero, mul_zero]
  have hLint : ∀ n, Integrable (discreteOccupationDensity (π n) ω) := fun n =>
    integrable_finsetSum _ fun i _ => discreteOccupationDensity.integrable_piece _ _
  obtain ⟨Cφ, hCφ⟩ := hφc.exists_bound_of_continuous hφ
  have hint : ∀ n, Integrable (fun x => φ x * discreteOccupationDensity (π n) ω x) := fun n =>
    (hLint n).bdd_mul hφ.aestronglyMeasurable (Eventually.of_forall hCφ)
  have hL0 : ∀ n x, 0 ≤ discreteOccupationDensity (π n) ω x := fun n x =>
    Finset.sum_nonneg fun i _ => discreteOccupationDensity.piece_nonneg _ _ _
  have hlin : ∀ n, ∫⁻ x, ‖h x‖ₑ * ENNReal.ofReal (discreteOccupationDensity (π n) ω x) =
      ENNReal.ofReal (∫ x, φ x * discreteOccupationDensity (π n) ω x) := by
    intro n
    rw [ofReal_integral_eq_lintegral_ofReal (hint n)
      (Eventually.of_forall fun x => mul_nonneg (hφ0 x) (hL0 n x))]
    refine lintegral_congr fun x => ?_
    rw [← hkey n x, ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm]
  have hlim := lemma_4_2 hω hQV hosc hφ hφc
  unfold occupationSeminorm
  simp_rw [hlin]
  rw [(ENNReal.tendsto_ofReal hlim).limsup_eq, ofReal_integral_eq_lintegral_ofReal
    (hφ.integrable_of_hasCompactSupport hφc) (Eventually.of_forall hφ0)]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_norm_le hω hQV hR] with x hx
  rw [hφdef]; dsimp only
  rw [hχ1 x (by linarith), mul_one, ofReal_norm]

/-- **Subgoal** (Theorem 5.1 proof: Hessians of `C^2_b` functions are continuous and bounded). -/
theorem smoothHessian_continuous_bounded {F : Rd d → ℝ} (hF : ContDiffBounded 2 F) :
    Continuous (smoothHessian F) ∧ ∃ C : ℝ, ∀ x, ‖smoothHessian F x‖ ≤ C := by
  have hg := follmer_ito_formula.contDiffBounded_gradient hF
  refine ⟨hg.1.continuous_fderiv (by norm_num), ?_⟩
  obtain ⟨C, hC⟩ := hg.2 1 le_rfl
  exact ⟨C, fun x => by rw [smoothHessian, ← norm_iteratedFDeriv_one]; exact hC x⟩

/-- **Subgoal** (Theorem 5.1 proof, eq. (15) applied to differences): for an approximating
sequence, `‖∇²F_m - ∇²F_k‖_{L^1(μ^T_ω)} ≤ ‖∇²F_m - ∇²F‖_{W^0} + ‖∇²F_k - ∇²F‖_{W^0}`; more
generally for two approximating sequences of the same `F`. -/
theorem lintegral_sub_le {π : ℕ → Partition T} {ω : ℝ → Rd d}
    (hω : ContinuousOn ω (Icc 0 T)) (hQV : HasQuadraticVariation π ω)
    (hosc : pathOscillation.Vanishes ω π) {F : Rd d → ℝ} {Fb Fb' : Rd d → ℝ}
    {H H' : Rd d → (Rd d →L[ℝ] Rd d)} (hH : IsWeakHessian F H) (hH' : IsWeakHessian F H')
    (A : ApproximatingSequence π ω Fb H) (A' : ApproximatingSequence π ω Fb' H') {m k : ℕ}
    (hm : 1 ≤ m) (hk : 1 ≤ k) :
    ∫⁻ x, ‖smoothHessian (A.seq m) x - smoothHessian (A'.seq k) x‖ₑ ∂weightedOccupationMeasure hQV ≤
      occupationSeminorm π ω (fun x => smoothHessian (A.seq m) x - H x) +
        occupationSeminorm π ω (fun x => smoothHessian (A'.seq k) x - H' x) := by
  obtain ⟨hHm, hHH'⟩ := isWeakHessian_ae hH hH'
  have hc := (smoothHessian_continuous_bounded (A.smooth m hm)).1
  have hc' := (smoothHessian_continuous_bounded (A'.smooth k hk)).1
  have he := occupationSeminorm_eq_lintegral hω hQV hosc (hc.sub hc')
  simp only [Pi.sub_apply] at he
  rw [← he]
  have hsplit : (smoothHessian (A.seq m) - smoothHessian (A'.seq k)) =ᵐ[volume]
      (fun x => smoothHessian (A.seq m) x - H x) + fun x => -(smoothHessian (A'.seq k) x - H' x) := by
    filter_upwards [hHH'] with x hx
    simp only [Pi.add_apply, Pi.sub_apply, hx]
    abel
  rw [occupationSeminorm.congr_ae π ω hsplit]
  refine (occupationSeminorm.add_le π ω (hc.aestronglyMeasurable.sub hHm)
    ((hc'.aestronglyMeasurable.sub (hHm.congr hHH')).neg)).trans ?_
  exact add_le_add le_rfl (occupationSeminorm.neg π ω (fun x => smoothHessian (A'.seq k) x - H' x)).le

/-- **Subgoal** (Theorem 5.1 proof, eq. (9)): the Hessians of an approximating sequence form a
Cauchy sequence in `L^1(μ^T_ω)`; by completeness they converge to a limit `𝒯_{ω,π}(∇²F)`, which
is symmetric `μ^T_ω`-almost everywhere. -/
theorem exists_trace {π : ℕ → Partition T} {ω : ℝ → Rd d}
    (hω : ContinuousOn ω (Icc 0 T)) (hQV : HasQuadraticVariation π ω)
    (hosc : pathOscillation.Vanishes ω π) {F Fb : Rd d → ℝ} {H : Rd d → (Rd d →L[ℝ] Rd d)}
    (hH : IsWeakHessian F H) (A : ApproximatingSequence π ω Fb H) :
    ∃ Tr : Rd d → (Rd d →L[ℝ] Rd d), Integrable Tr (weightedOccupationMeasure hQV) ∧
      (∀ᵐ x ∂weightedOccupationMeasure hQV, ∀ u v : Rd d, ⟪Tr x u, v⟫ = ⟪u, Tr x v⟫) ∧
      Tendsto (fun m => ∫⁻ x, ‖smoothHessian (A.seq m) x - Tr x‖ₑ ∂weightedOccupationMeasure hQV)
        atTop (𝓝 0) := by
  set μ := weightedOccupationMeasure hQV with hμ
  have := isFiniteMeasure_occupation hQV
  have : CompleteSpace (Rd d →L[ℝ] Rd d) := FiniteDimensional.complete ℝ _
  set g : ℕ → Rd d → (Rd d →L[ℝ] Rd d) := fun m => smoothHessian (A.seq (m + 1)) with hg
  have hmem : ∀ m, MemLp (g m) 1 μ := fun m => by
    obtain ⟨hc, C, hC⟩ := smoothHessian_continuous_bounded (A.smooth (m + 1) (by omega))
    exact MemLp.of_bound hc.aestronglyMeasurable C (Eventually.of_forall hC)
  set s : ℕ → ℝ≥0∞ := fun m => occupationSeminorm π ω (fun x => smoothHessian (A.seq m) x - H x)
    with hs
  have hs0 : Tendsto s atTop (𝓝 0) := A.tendsto_hessian
  set u : ℕ → Lp (Rd d →L[ℝ] Rd d) 1 μ := fun m => (hmem m).toLp (g m) with hu
  have hcau : CauchySeq u := by
    rw [EMetric.cauchySeq_iff']
    intro ε hε
    have h2 : (0 : ℝ≥0∞) < ε / 2 := ENNReal.half_pos hε.ne'
    obtain ⟨N, hN⟩ := (eventually_atTop.1 (hs0.eventually (gt_mem_nhds h2)))
    refine ⟨N, fun n hn => ?_⟩
    rw [hu, Lp.edist_toLp_toLp, eLpNorm_one_eq_lintegral_enorm ((hmem n).aestronglyMeasurable.sub (hmem N).aestronglyMeasurable)]
    calc ∫⁻ x, ‖(g n - g N) x‖ₑ ∂μ
        ≤ s (n + 1) + s (N + 1) := lintegral_sub_le hω hQV hosc hH hH A A (by omega) (by omega)
      _ < ε / 2 + ε / 2 := ENNReal.add_lt_add (hN _ (by omega)) (hN _ (by omega))
      _ = ε := ENNReal.add_halves ε
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hcau
  have hL' := (Lp.tendsto_Lp_iff_tendsto_eLpNorm' (f := u) (f_lim := L)).1 hL
  have htend : Tendsto (fun m => ∫⁻ x, ‖g m x - L x‖ₑ ∂μ) atTop (𝓝 0) := by
    refine hL'.congr fun m => ?_
    rw [eLpNorm_one_eq_lintegral_enorm ((Lp.aestronglyMeasurable (u m)).sub (Lp.aestronglyMeasurable L))]
    refine lintegral_congr_ae ?_
    filter_upwards [(hmem m).coeFn_toLp] with x hx
    simp only [hu, Pi.sub_apply, hx]
  refine ⟨L, L1.integrable_coeFn L, ?_, ?_⟩
  · have hin : TendstoInMeasure μ g atTop L := by
      refine tendstoInMeasure_of_tendsto_eLpNorm (p := 1) one_ne_zero ?_
      refine htend.congr fun m => ?_
      rw [eLpNorm_one_eq_lintegral_enorm ((hmem m).aestronglyMeasurable.sub (Lp.aestronglyMeasurable L))]
      rfl
    obtain ⟨ns, -, hns⟩ := hin.exists_seq_tendsto_ae
    filter_upwards [hns] with x hx u' v'
    have h1 : Tendsto (fun k => ⟪g (ns k) x u', v'⟫) atTop (𝓝 ⟪L x u', v'⟫) :=
      (((ContinuousLinearMap.apply ℝ (Rd d) u').continuous.tendsto _).comp hx).inner tendsto_const_nhds
    have h2 : Tendsto (fun k => ⟪u', g (ns k) x v'⟫) atTop (𝓝 ⟪u', L x v'⟫) :=
      tendsto_const_nhds.inner (((ContinuousLinearMap.apply ℝ (Rd d) v').continuous.tendsto _).comp hx)
    refine tendsto_nhds_unique h1 (h2.congr fun k => ?_)
    exact (follmer_ito_formula.hessian_symm (A.smooth (ns k + 1) (by omega)).1 x u' v').symm
  · exact (tendsto_add_atTop_iff_nat 1).1 htend

/-- **Subgoal** (Theorem 5.1 proof, eq. (13): comparison of Stieltjes measures): if `f` and `g`
are continuous and monotone with `g - f` monotone, then `df ≤ dg`. -/
theorem stieltjesMeasure_le {f g : ℝ → ℝ} (hf : Monotone f) (hg : Monotone g) (hfc : Continuous f)
    (hgc : Continuous g) (hgf : Monotone (g - f)) :
    hf.stieltjesFunction.measure ≤ hg.stieltjesFunction.measure := by
  have hcoe : ∀ {k : ℝ → ℝ} (hk : Monotone k), Continuous k → ∀ x, hk.stieltjesFunction x = k x :=
    fun hk hkc x => by
      rw [Monotone.stieltjesFunction_eq]
      exact (hk.continuousWithinAt_Ioi_iff_rightLim_eq).1 hkc.continuousWithinAt
  have hsum : hf.stieltjesFunction + hgf.stieltjesFunction = hg.stieltjesFunction := by
    ext x
    rw [StieltjesFunction.add_apply, hcoe hf hfc, hcoe hgf (hgc.sub hfc), hcoe hg hgc, Pi.sub_apply]
    ring
  rw [← hsum, StieltjesFunction.measure_add]
  exact Measure.le_add_right le_rfl

/-- **Subgoal** (Theorem 5.1 proof, eq. (13)): the clamped quadratic variations are continuous. -/
theorem continuous_qvExt {π : ℕ → Partition T} {x : ℝ → ℝ} (h : HasScalarQuadraticVariation π x) :
    Continuous h.qvExt := by
  have hT : 0 ≤ T := (π 0).nonneg
  unfold HasScalarQuadraticVariation.qvExt
  exact h.continuousOn.comp_continuous (by fun_prop : Continuous fun t : ℝ => max 0 (min t T))
    (fun t => ⟨le_max_left _ _, max_le hT (min_le_right _ _)⟩)

open scoped Classical in
/-- **Subgoal** (Theorem 5.1 proof, eq. (13)): increments of discrete quadratic variations over
`(s, t]` are sums over the completed intervals in `(s, t]`. -/
theorem discreteQV_sub (p : Partition T) (x : ℝ → ℝ) {s t : ℝ} (hst : s ≤ t) :
    discreteQuadraticVariation p x t - discreteQuadraticVariation p x s =
      ∑ i ∈ Finset.univ.filter (fun i => s < p.right i ∧ p.right i ≤ t),
        (x (p.right i) - x (p.left i)) ^ 2 := by
  unfold discreteQuadraticVariation
  have hsub : Finset.univ.filter (fun i => p.right i ≤ s) ⊆
      Finset.univ.filter (fun i => p.right i ≤ t) := fun i hi => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; linarith
  rw [← Finset.sum_sdiff hsub, add_sub_cancel_right]
  congr 1
  ext i
  simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and, not_le]
  tauto

/-- **Subgoal** (Theorem 5.1 proof, eq. (13)): `[x + y]_π(t) - [x + y]_π(s) ≤
2([x]_π(t) - [x]_π(s)) + 2([y]_π(t) - [y]_π(s))` for `0 ≤ s ≤ t ≤ T`. -/
theorem qv_add_increment_le {π : ℕ → Partition T} {x y : ℝ → ℝ}
    (hx : HasScalarQuadraticVariation π x) (hy : HasScalarQuadraticVariation π y)
    (hxy : HasScalarQuadraticVariation π (fun t => x t + y t)) {s t : ℝ} (hs : s ∈ Icc 0 T)
    (ht : t ∈ Icc 0 T) (hst : s ≤ t) :
    hxy.qv t - hxy.qv s ≤ 2 * (hx.qv t - hx.qv s) + 2 * (hy.qv t - hy.qv s) := by
  refine le_of_tendsto_of_tendsto' ((hxy.tendsto t ht).sub (hxy.tendsto s hs))
    ((((hx.tendsto t ht).sub (hx.tendsto s hs)).const_mul 2).add
      (((hy.tendsto t ht).sub (hy.tendsto s hs)).const_mul 2)) fun n => ?_
  classical
  rw [discreteQV_sub _ _ hst, discreteQV_sub _ _ hst, discreteQV_sub _ _ hst, Finset.mul_sum,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  nlinarith [sq_nonneg ((x ((π n).right i) - x ((π n).left i)) - (y ((π n).right i) - y ((π n).left i)))]

/-- **Subgoal** (Theorem 5.1 proof, eq. (13)): every measure `d[ω^i]_π` and `d[ω^i + ω^j]_π`
entering the polarization formula is dominated by `4 d tr[ω]_π`. -/
theorem stieltjesMeasure_le_four_trace {π : ℕ → Partition T} {ω : ℝ → Rd d}
    (hQV : HasQuadraticVariation π ω) (i j : Fin d) :
    (hQV.pair i j).stieltjesMeasure ≤ (4 : ℝ≥0) • hQV.traceMeasure ∧
      (hQV.coord i).stieltjesMeasure ≤ (4 : ℝ≥0) • hQV.traceMeasure := by
  have hT : 0 ≤ T := (π 0).nonneg
  have hclamp : ∀ t : ℝ, max 0 (min t T) ∈ Icc 0 T := fun t =>
    ⟨le_max_left _ _, max_le hT (min_le_right _ _)⟩
  have hcm : Monotone fun t : ℝ => max 0 (min t T) := fun a b hab =>
    max_le_max le_rfl (min_le_min hab le_rfl)
  have hcl : ∀ k, Continuous (hQV.coord k).qvExt := fun k => continuous_qvExt _
  have htc : Continuous hQV.traceExt := continuous_finsetSum _ fun k _ => hcl k
  have h4m : Monotone (fun t => (4 : ℝ) * hQV.traceExt t) := fun a b hab =>
    mul_le_mul_of_nonneg_left (hQV.traceExt_monotone hab) (by norm_num)
  have hcoe : ∀ {k : ℝ → ℝ} (hk : Monotone k), Continuous k → ∀ x, hk.stieltjesFunction x = k x :=
    fun hk hkc x => by
      rw [Monotone.stieltjesFunction_eq]
      exact (hk.continuousWithinAt_Ioi_iff_rightLim_eq).1 hkc.continuousWithinAt
  have h4 : h4m.stieltjesFunction.measure = (4 : ℝ≥0) • hQV.traceMeasure := by
    have : h4m.stieltjesFunction = (4 : ℝ≥0) • hQV.traceExt_monotone.stieltjesFunction := by
      ext x
      change _ = ((4 : ℝ≥0) : ℝ) * _
      rw [hcoe h4m (continuous_const.mul htc), hcoe hQV.traceExt_monotone htc]
      norm_num
    rw [this, StieltjesFunction.measure_smul]
    rfl
  -- monotonicity of the clamped increments
  have hinc_i : ∀ k {a b : ℝ}, a ≤ b → (hQV.coord k).qvExt b - (hQV.coord k).qvExt a ≤
      hQV.traceExt b - hQV.traceExt a := by
    intro k a b hab
    unfold HasQuadraticVariation.traceExt
    rw [← Finset.sum_sub_distrib]
    refine Finset.single_le_sum (f := fun l => (hQV.coord l).qvExt b - (hQV.coord l).qvExt a)
      (fun l _ => sub_nonneg.2 ((hQV.coord l).qvExt_monotone hab)) (Finset.mem_univ k)
  have hmono : ∀ {f g : ℝ → ℝ}, (∀ a b, a ≤ b → f b - f a ≤ g b - g a) → Monotone (g - f) :=
    fun h a b hab => by simp only [Pi.sub_apply]; linarith [h a b hab]
  have htr0 : ∀ {a b : ℝ}, a ≤ b → 0 ≤ hQV.traceExt b - hQV.traceExt a := fun hab =>
    sub_nonneg.2 (hQV.traceExt_monotone hab)
  constructor
  · rw [← h4]
    refine stieltjesMeasure_le (hQV.pair i j).qvExt_monotone h4m (continuous_qvExt _)
      (continuous_const.mul htc) (hmono fun a b hab => ?_)
    have hp := qv_add_increment_le (hQV.coord i) (hQV.coord j) (hQV.pair i j) (hclamp a) (hclamp b)
      (hcm hab)
    have hi := hinc_i i hab
    have hj := hinc_i j hab
    unfold HasScalarQuadraticVariation.qvExt at hi hj ⊢
    linarith
  · rw [← h4]
    refine stieltjesMeasure_le (hQV.coord i).qvExt_monotone h4m (continuous_qvExt _)
      (continuous_const.mul htc) (hmono fun a b hab => ?_)
    linarith [hinc_i i hab, htr0 hab]

/-- **Subgoal** (Theorem 5.1 proof: additivity of the lower integral of norms). -/
theorem lintegral_enorm_add {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E] {μ : Measure α}
    {f : α → E} (hf : AEStronglyMeasurable f μ) (g : α → ℝ≥0∞) :
    ∫⁻ x, ‖f x‖ₑ + g x ∂μ = ∫⁻ x, ‖f x‖ₑ ∂μ + ∫⁻ x, g x ∂μ :=
  lintegral_add_left' hf.enorm g

/-- **Subgoal** (Theorem 5.1 proof, eq. (9)): the trace may be chosen strongly measurable. -/
theorem exists_trace_stronglyMeasurable {π : ℕ → Partition T} {ω : ℝ → Rd d}
    (hω : ContinuousOn ω (Icc 0 T)) (hQV : HasQuadraticVariation π ω)
    (hosc : pathOscillation.Vanishes ω π) {F Fb : Rd d → ℝ} {H : Rd d → (Rd d →L[ℝ] Rd d)}
    (hH : IsWeakHessian F H) (A : ApproximatingSequence π ω Fb H) :
    ∃ Tr : Rd d → (Rd d →L[ℝ] Rd d), StronglyMeasurable Tr ∧
      Integrable Tr (weightedOccupationMeasure hQV) ∧
      (∀ᵐ x ∂weightedOccupationMeasure hQV, ∀ u v : Rd d, ⟪Tr x u, v⟫ = ⟪u, Tr x v⟫) ∧
      Tendsto (fun m => ∫⁻ x, ‖smoothHessian (A.seq m) x - Tr x‖ₑ ∂weightedOccupationMeasure hQV)
        atTop (𝓝 0) := by
  obtain ⟨Tr, hi, hs, ht⟩ := exists_trace hω hQV hosc hH A
  have he := hi.aestronglyMeasurable.ae_eq_mk
  refine ⟨hi.aestronglyMeasurable.mk Tr, hi.aestronglyMeasurable.stronglyMeasurable_mk,
    hi.congr he, ?_, ?_⟩
  · filter_upwards [hs, he] with x hx hex
    rw [← hex]
    exact hx
  · refine ht.congr fun m => lintegral_congr_ae ?_
    filter_upwards [he] with x hex
    rw [hex]

/-- **Subgoal** (Theorem 5.1 proof: independence of the trace): limits in `L^1(μ^T_ω)` of the
Hessians of two approximating sequences of the same `F` coincide `μ^T_ω`-almost everywhere. -/
theorem trace_ae_eq {π : ℕ → Partition T} {ω : ℝ → Rd d}
    (hω : ContinuousOn ω (Icc 0 T)) (hQV : HasQuadraticVariation π ω)
    (hosc : pathOscillation.Vanishes ω π) {F Fb Fb' : Rd d → ℝ}
    {H H' : Rd d → (Rd d →L[ℝ] Rd d)} (hH : IsWeakHessian F H) (hH' : IsWeakHessian F H')
    (A : ApproximatingSequence π ω Fb H) (A' : ApproximatingSequence π ω Fb' H')
    {Tr Tr' : Rd d → (Rd d →L[ℝ] Rd d)}
    (hTr : AEStronglyMeasurable Tr (weightedOccupationMeasure hQV))
    (hTr' : AEStronglyMeasurable Tr' (weightedOccupationMeasure hQV))
    (h : Tendsto (fun m => ∫⁻ x, ‖smoothHessian (A.seq m) x - Tr x‖ₑ ∂weightedOccupationMeasure hQV)
      atTop (𝓝 0))
    (h' : Tendsto (fun m => ∫⁻ x, ‖smoothHessian (A'.seq m) x - Tr' x‖ₑ
      ∂weightedOccupationMeasure hQV) atTop (𝓝 0)) :
    Tr =ᵐ[weightedOccupationMeasure hQV] Tr' := by
  set μ := weightedOccupationMeasure hQV with hμ
  set s : ℕ → ℝ≥0∞ := fun m =>
    occupationSeminorm π ω (fun x => smoothHessian (A.seq m) x - H x) with hs
  set s' : ℕ → ℝ≥0∞ := fun m =>
    occupationSeminorm π ω (fun x => smoothHessian (A'.seq m) x - H' x) with hs'
  have hbound : ∀ m, 1 ≤ m → ∫⁻ x, ‖Tr x - Tr' x‖ₑ ∂μ ≤
      ∫⁻ x, ‖smoothHessian (A.seq m) x - Tr x‖ₑ ∂μ + (s m + s' m) +
        ∫⁻ x, ‖smoothHessian (A'.seq m) x - Tr' x‖ₑ ∂μ := by
    intro m hm
    have hc := (smoothHessian_continuous_bounded (A.smooth m hm)).1
    have hc' := (smoothHessian_continuous_bounded (A'.smooth m hm)).1
    calc ∫⁻ x, ‖Tr x - Tr' x‖ₑ ∂μ ≤ ∫⁻ x, (‖smoothHessian (A.seq m) x - Tr x‖ₑ +
          ‖smoothHessian (A.seq m) x - smoothHessian (A'.seq m) x‖ₑ) +
          ‖smoothHessian (A'.seq m) x - Tr' x‖ₑ ∂μ := by
          refine lintegral_mono fun x => ?_
          have e : Tr x - Tr' x = (-(smoothHessian (A.seq m) x - Tr x) +
              (smoothHessian (A.seq m) x - smoothHessian (A'.seq m) x)) +
              (smoothHessian (A'.seq m) x - Tr' x) := by abel
          have h1 := enorm_add_le (-(smoothHessian (A.seq m) x - Tr x))
            (smoothHessian (A.seq m) x - smoothHessian (A'.seq m) x)
          have h2 := enorm_add_le (-(smoothHessian (A.seq m) x - Tr x) +
            (smoothHessian (A.seq m) x - smoothHessian (A'.seq m) x))
            (smoothHessian (A'.seq m) x - Tr' x)
          rw [enorm_neg] at h1
          rw [e]
          exact h2.trans (add_le_add h1 le_rfl)
      _ = ∫⁻ x, ‖smoothHessian (A.seq m) x - Tr x‖ₑ ∂μ +
          ∫⁻ x, ‖smoothHessian (A.seq m) x - smoothHessian (A'.seq m) x‖ₑ ∂μ +
          ∫⁻ x, ‖smoothHessian (A'.seq m) x - Tr' x‖ₑ ∂μ := by
          rw [lintegral_add_left' (f := fun x => ‖smoothHessian (A.seq m) x - Tr x‖ₑ +
              ‖smoothHessian (A.seq m) x - smoothHessian (A'.seq m) x‖ₑ)
            (((hc.aestronglyMeasurable.sub hTr).enorm).add
              (hc.aestronglyMeasurable.sub hc'.aestronglyMeasurable).enorm),
            lintegral_enorm_add (f := fun x => smoothHessian (A.seq m) x - Tr x)
              (hc.aestronglyMeasurable.sub hTr)]
      _ ≤ _ := add_le_add (add_le_add le_rfl
          (lintegral_sub_le hω hQV hosc hH hH' A A' hm hm)) le_rfl
  have hlim : Tendsto (fun m => ∫⁻ x, ‖smoothHessian (A.seq m) x - Tr x‖ₑ ∂μ + (s m + s' m) +
      ∫⁻ x, ‖smoothHessian (A'.seq m) x - Tr' x‖ₑ ∂μ) atTop (𝓝 0) := by
    simpa using (h.add (A.tendsto_hessian.add A'.tendsto_hessian)).add h'
  have h0 : ∫⁻ x, ‖Tr x - Tr' x‖ₑ ∂μ ≤ 0 :=
    ge_of_tendsto hlim (eventually_atTop.2 ⟨1, hbound⟩)
  have h0' := (lintegral_eq_zero_iff' (hTr.sub hTr').enorm).1 (le_antisymm h0 bot_le)
  filter_upwards [h0'] with x hx
  have hx' : ‖Tr x - Tr' x‖ₑ = 0 := hx
  rw [enorm_eq_nnnorm, ENNReal.coe_eq_zero, nnnorm_eq_zero, sub_eq_zero] at hx'
  exact hx'

/-- **Subgoal** (Theorem 5.1 proof, eq. (10)): `‖𝒯_{ω,π}(∇²F)‖_{L^1(μ^T_ω)} = ‖∇²F‖_{W^0_{ω,π}}`,
by eq. (15) and the reverse triangle inequality for the seminorm. -/
theorem lintegral_trace_eq {π : ℕ → Partition T} {ω : ℝ → Rd d}
    (hω : ContinuousOn ω (Icc 0 T)) (hQV : HasQuadraticVariation π ω)
    (hosc : pathOscillation.Vanishes ω π) {F Fb : Rd d → ℝ} {H : Rd d → (Rd d →L[ℝ] Rd d)}
    (hH : IsWeakHessian F H) (A : ApproximatingSequence π ω Fb H)
    {Tr : Rd d → (Rd d →L[ℝ] Rd d)} (hTr : AEStronglyMeasurable Tr (weightedOccupationMeasure hQV))
    (h : Tendsto (fun m => ∫⁻ x, ‖smoothHessian (A.seq m) x - Tr x‖ₑ ∂weightedOccupationMeasure hQV)
      atTop (𝓝 0)) :
    ∫⁻ x, ‖Tr x‖ₑ ∂weightedOccupationMeasure hQV = occupationSeminorm π ω H := by
  set μ := weightedOccupationMeasure hQV with hμ
  obtain ⟨hHm, -⟩ := isWeakHessian_ae hH hH
  set a : ℕ → ℝ≥0∞ := fun m => ∫⁻ x, ‖smoothHessian (A.seq m) x - Tr x‖ₑ ∂μ with ha
  set s : ℕ → ℝ≥0∞ := fun m =>
    occupationSeminorm π ω (fun x => smoothHessian (A.seq m) x - H x) with hs
  have hg : ∀ m, 1 ≤ m → ∫⁻ x, ‖smoothHessian (A.seq m) x‖ₑ ∂μ =
      occupationSeminorm π ω (smoothHessian (A.seq m)) := fun m hm =>
    (occupationSeminorm_eq_lintegral hω hQV hosc
      (smoothHessian_continuous_bounded (A.smooth m hm)).1).symm
  have hle1 : ∀ m, 1 ≤ m → ∫⁻ x, ‖Tr x‖ₑ ∂μ ≤ a m + (s m + occupationSeminorm π ω H) := by
    intro m hm
    have hc := (smoothHessian_continuous_bounded (A.smooth m hm)).1
    calc ∫⁻ x, ‖Tr x‖ₑ ∂μ ≤ ∫⁻ x, ‖smoothHessian (A.seq m) x - Tr x‖ₑ +
          ‖smoothHessian (A.seq m) x‖ₑ ∂μ := by
          refine lintegral_mono fun x => ?_
          have e : Tr x = -(smoothHessian (A.seq m) x - Tr x) + smoothHessian (A.seq m) x := by abel
          have h1 := enorm_add_le (-(smoothHessian (A.seq m) x - Tr x)) (smoothHessian (A.seq m) x)
          rw [enorm_neg, ← e] at h1
          exact h1
      _ = a m + occupationSeminorm π ω (smoothHessian (A.seq m)) := by
          rw [lintegral_enorm_add (f := fun x => smoothHessian (A.seq m) x - Tr x)
            (hc.aestronglyMeasurable.sub hTr), hg m hm]
      _ ≤ a m + (s m + occupationSeminorm π ω H) := by
          refine add_le_add le_rfl ?_
          have hsplit : smoothHessian (A.seq m) = (fun x => smoothHessian (A.seq m) x - H x) + H := by
            funext x; simp
          calc occupationSeminorm π ω (smoothHessian (A.seq m)) =
                occupationSeminorm π ω ((fun x => smoothHessian (A.seq m) x - H x) + H) :=
                congrArg _ hsplit
            _ ≤ _ := occupationSeminorm.add_le π ω (hc.aestronglyMeasurable.sub hHm) hHm
  have hle2 : ∀ m, 1 ≤ m → occupationSeminorm π ω H ≤ s m + (a m + ∫⁻ x, ‖Tr x‖ₑ ∂μ) := by
    intro m hm
    have hc := (smoothHessian_continuous_bounded (A.smooth m hm)).1
    have hsplit : H = (-(fun x => smoothHessian (A.seq m) x - H x)) + smoothHessian (A.seq m) := by
      funext x; simp
    calc occupationSeminorm π ω H =
          occupationSeminorm π ω ((-(fun x => smoothHessian (A.seq m) x - H x)) +
            smoothHessian (A.seq m)) := congrArg _ hsplit
      _ ≤ occupationSeminorm π ω (-(fun x => smoothHessian (A.seq m) x - H x)) +
            occupationSeminorm π ω (smoothHessian (A.seq m)) :=
          occupationSeminorm.add_le π ω (hc.aestronglyMeasurable.sub hHm).neg hc.aestronglyMeasurable
      _ = s m + ∫⁻ x, ‖smoothHessian (A.seq m) x‖ₑ ∂μ := by
          rw [show occupationSeminorm π ω (-fun x => smoothHessian (A.seq m) x - H x) = s m from
            occupationSeminorm.neg π ω _, hg m hm]
      _ ≤ s m + (a m + ∫⁻ x, ‖Tr x‖ₑ ∂μ) := by
          refine add_le_add le_rfl ?_
          calc ∫⁻ x, ‖smoothHessian (A.seq m) x‖ₑ ∂μ ≤ ∫⁻ x, ‖smoothHessian (A.seq m) x - Tr x‖ₑ +
                ‖Tr x‖ₑ ∂μ := by
                refine lintegral_mono fun x => ?_
                have h1 := enorm_add_le (smoothHessian (A.seq m) x - Tr x) (Tr x)
                rw [sub_add_cancel] at h1
                exact h1
            _ = _ := lintegral_enorm_add (f := fun x => smoothHessian (A.seq m) x - Tr x)
                (hc.aestronglyMeasurable.sub hTr) _
  refine le_antisymm ?_ ?_
  · have hlim : Tendsto (fun m => a m + (s m + occupationSeminorm π ω H)) atTop
        (𝓝 (occupationSeminorm π ω H)) := by
      simpa using h.add (A.tendsto_hessian.add (tendsto_const_nhds (x := occupationSeminorm π ω H)))
    exact ge_of_tendsto hlim (eventually_atTop.2 ⟨1, hle1⟩)
  · have hlim : Tendsto (fun m => s m + (a m + ∫⁻ x, ‖Tr x‖ₑ ∂μ)) atTop
        (𝓝 (∫⁻ x, ‖Tr x‖ₑ ∂μ)) := by
      simpa using A.tendsto_hessian.add (h.add (tendsto_const_nhds (x := ∫⁻ x, ‖Tr x‖ₑ ∂μ)))
    exact ge_of_tendsto hlim (eventually_atTop.2 ⟨1, hle2⟩)

/-- **Subgoal** (Theorem 5.1 proof, eq. (13)): the matrix entries satisfy `|L_{ij}| ≤ ‖L‖`. -/
theorem abs_coord_apply_basisVec_le (L : Rd d →L[ℝ] Rd d) (i j : Fin d) :
    |Rd.coord i (L (Rd.basisVec j))| ≤ ‖L‖ := by
  have hb : ∀ k : Fin d, ‖Rd.basisVec (d := d) k‖ = 1 := fun k => by simp [Rd.basisVec]
  calc |Rd.coord i (L (Rd.basisVec j))| ≤ ‖L (Rd.basisVec j)‖ * ‖Rd.basisVec (d := d) i‖ := by
        unfold Rd.coord; exact abs_real_inner_le_norm _ _
    _ ≤ ‖L‖ * ‖Rd.basisVec (d := d) j‖ := by rw [hb i, mul_one]; exact L.le_opNorm _
    _ = ‖L‖ := by rw [hb j, mul_one]

/-- **Subgoal** (Theorem 5.1 proof, eq. (13)): integrals against a measure dominated by
`4 d tr[ω]_π`. -/
theorem lintegral_Ioc_le_four {π : ℕ → Partition T} {ω : ℝ → Rd d}
    (hQV : HasQuadraticVariation π ω) {ν : Measure ℝ} (hν : ν ≤ (4 : ℝ≥0) • hQV.traceMeasure)
    (g : ℝ → ℝ≥0∞) (a b : ℝ) :
    ∫⁻ u in Ioc a b, g u ∂ν ≤ 4 * ∫⁻ u in Ioc a b, g u ∂hQV.traceMeasure := by
  calc ∫⁻ u in Ioc a b, g u ∂ν ≤ ∫⁻ u in Ioc a b, g u ∂((4 : ℝ≥0) • hQV.traceMeasure) :=
        lintegral_mono' (Measure.restrict_mono subset_rfl hν) le_rfl
    _ = 4 * ∫⁻ u in Ioc a b, g u ∂hQV.traceMeasure := by
        rw [Measure.restrict_smul, lintegral_smul_measure]
        simp [ENNReal.smul_def]

/-- **Subgoal** (Theorem 5.1 proof, eq. (13)): `∫_{(a,b]} |M(ω(u))| d tr[ω]_π(u) ≤
∫ |M| dμ^T_ω` for `0 ≤ a`, `b ≤ T`. -/
theorem lintegral_Ioc_trace_le {π : ℕ → Partition T} {ω : ℝ → Rd d}
    (hω : ContinuousOn ω (Icc 0 T)) (hQV : HasQuadraticVariation π ω)
    {M : Rd d → (Rd d →L[ℝ] Rd d)} (hM : StronglyMeasurable M) {a b : ℝ} (ha : 0 ≤ a)
    (hb : b ≤ T) :
    ∫⁻ u in Ioc a b, ‖M (ω u)‖ₑ ∂hQV.traceMeasure ≤
      ∫⁻ x, ‖M x‖ₑ ∂weightedOccupationMeasure hQV := by
  have hsub : Ioc a b ⊆ Icc 0 T := fun u hu => ⟨ha.trans hu.1.le, hu.2.trans hb⟩
  rw [weightedOccupationMeasure, lintegral_map' hM.aestronglyMeasurable.enorm
    (hω.aemeasurable measurableSet_Icc)]
  exact lintegral_mono_set hsub

/-- **Subgoal** (Theorem 5.1 proof, eq. (13)): for `M ∈ L^1(μ^T_ω)`, the entries
`u ↦ M(ω(u))_{ij}` are integrable on `(0,T]` with respect to every measure dominated by
`4 d tr[ω]_π`. -/
theorem integrableOn_coord {π : ℕ → Partition T} {ω : ℝ → Rd d}
    (hω : ContinuousOn ω (Icc 0 T)) (hQV : HasQuadraticVariation π ω) {ν : Measure ℝ}
    (hν : ν ≤ (4 : ℝ≥0) • hQV.traceMeasure) {M : Rd d → (Rd d →L[ℝ] Rd d)}
    (hM : StronglyMeasurable M) (hfin : ∫⁻ x, ‖M x‖ₑ ∂weightedOccupationMeasure hQV ≠ ⊤)
    (i j : Fin d) :
    IntegrableOn (fun u => Rd.coord i (M (ω u) (Rd.basisVec j))) (Ioc 0 T) ν := by
  have hcont : Continuous fun L : Rd d →L[ℝ] Rd d => Rd.coord i (L (Rd.basisVec j)) := by
    unfold Rd.coord; fun_prop
  refine ⟨(hcont.comp_stronglyMeasurable hM).aestronglyMeasurable.comp_aemeasurable
    ((hω.mono Ioc_subset_Icc_self).aemeasurable measurableSet_Ioc), ?_⟩
  refine lt_of_le_of_lt ?_ (ENNReal.mul_lt_top (by norm_num : (4 : ℝ≥0∞) < ⊤) hfin.lt_top)
  calc ∫⁻ u in Ioc 0 T, ‖Rd.coord i (M (ω u) (Rd.basisVec j))‖ₑ ∂ν ≤
        ∫⁻ u in Ioc 0 T, ‖M (ω u)‖ₑ ∂ν := by
        refine lintegral_mono fun u => ?_
        rw [← ofReal_norm, ← ofReal_norm, Real.norm_eq_abs]
        exact ENNReal.ofReal_le_ofReal (abs_coord_apply_basisVec_le _ i j)
    _ ≤ 4 * ∫⁻ u in Ioc 0 T, ‖M (ω u)‖ₑ ∂hQV.traceMeasure := lintegral_Ioc_le_four hQV hν _ _ _
    _ ≤ 4 * ∫⁻ x, ‖M x‖ₑ ∂weightedOccupationMeasure hQV := by
        gcongr
        exact lintegral_Ioc_trace_le hω hQV hM le_rfl le_rfl

/-- **Subgoal** (Theorem 5.1 proof, eq. (13)): increments of the indefinite integral
`t ↦ ∫_{(0,t]} g dν`. -/
theorem setIntegral_Ioc_sub {ν : Measure ℝ} {g : ℝ → ℝ} (hg : IntegrableOn g (Ioc 0 T) ν)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T) :
    ∫ u in Ioc 0 b, g u ∂ν - ∫ u in Ioc 0 a, g u ∂ν = ∫ u in Ioc a b, g u ∂ν := by
  have hdisj : Disjoint (Ioc 0 a) (Ioc a b) :=
    Set.disjoint_left.2 fun x h1 h2 => absurd h2.1 (not_lt.2 h1.2)
  rw [← Ioc_union_Ioc_eq_Ioc ha hab, setIntegral_union hdisj measurableSet_Ioc
    (hg.mono_set (Ioc_subset_Ioc le_rfl (hab.trans hb))) (hg.mono_set (Ioc_subset_Ioc ha hb))]
  ring

/-- **Subgoal** (Theorem 5.1 proof: `d[x]_π` has no atoms, since `[x]_π` is continuous). -/
theorem nullSingletonClass_stieltjesMeasure {π : ℕ → Partition T} {x : ℝ → ℝ}
    (h : HasScalarQuadraticVariation π x) : NullSingletonClass h.stieltjesMeasure := by
  constructor
  intro a
  have hc := continuous_qvExt h
  set S := h.qvExt_monotone.stieltjesFunction with hS
  have hSx : ∀ y, S y = h.qvExt y := fun y => by
    rw [hS, Monotone.stieltjesFunction_eq]
    exact (h.qvExt_monotone.continuousWithinAt_Ioi_iff_rightLim_eq).1 hc.continuousWithinAt
  have hSc : Continuous S := by
    have : (S : ℝ → ℝ) = h.qvExt := funext hSx
    rw [this]; exact hc
  show S.measure {a} = 0
  rw [StieltjesFunction.measure_singleton,
    (S.mono.continuousWithinAt_Iio_iff_leftLim_eq).1 hSc.continuousWithinAt, sub_self,
    ENNReal.ofReal_zero]

/-- **Subgoal** (Theorem 5.1 proof: continuity of the generalized covariation): the indefinite
Stieltjes integral `t ↦ ∫_0^t g d[x]_π` is continuous on `[0,T]`. -/
theorem continuousOn_integral {π : ℕ → Partition T} {x : ℝ → ℝ}
    (h : HasScalarQuadraticVariation π x) {g : ℝ → ℝ}
    (hg : IntegrableOn g (Ioc 0 T) h.stieltjesMeasure) :
    ContinuousOn (h.integral g) (Icc 0 T) := by
  have hT : 0 ≤ T := (π 0).nonneg
  have := nullSingletonClass_stieltjesMeasure h
  have hg' : IntegrableOn g (uIcc 0 T) h.stieltjesMeasure := by
    rw [uIcc_of_le hT, integrableOn_Icc_iff_integrableOn_Ioc]
    exact hg
  have hc := intervalIntegral.continuousOn_primitive_interval hg'
  rw [uIcc_of_le hT] at hc
  refine hc.congr fun t ht => ?_
  unfold HasScalarQuadraticVariation.integral
  exact (intervalIntegral.integral_of_le ht.1).symm

/-- **Subgoal** (Theorem 5.1 proof, eq. (13): total variation of an indefinite integral): if
`|φ(b) - φ(a)| ≤ ρ((a,b])` for `0 ≤ a ≤ b ≤ T`, then the variation of `φ` on `[0,T]` is at most
`ρ((0,T])`. -/
theorem eVariationOn_le_measure {φ : ℝ → ℝ} {ρ : Measure ℝ}
    (h : ∀ a b, 0 ≤ a → a ≤ b → b ≤ T → edist (φ b) (φ a) ≤ ρ (Ioc a b)) :
    eVariationOn φ (Icc 0 T) ≤ ρ (Ioc 0 T) := by
  refine iSup_le fun p => ?_
  obtain ⟨n, u, hu, hus⟩ := p
  calc ∑ i ∈ Finset.range n, edist (φ (u (i + 1))) (φ (u i))
      ≤ ∑ i ∈ Finset.range n, ρ (Ioc (u i) (u (i + 1))) :=
        Finset.sum_le_sum fun i _ => h _ _ (hus i).1 (hu (Nat.le_succ i)) (hus (i + 1)).2
    _ = ρ (⋃ i ∈ Finset.range n, Ioc (u i) (u (i + 1))) := by
        rw [measure_biUnion_finset ?_ fun i _ => measurableSet_Ioc]
        intro i _ j _ hij
        refine Set.disjoint_left.2 fun y hyi hyj => ?_
        rcases lt_or_gt_of_ne hij with hlt | hlt
        · exact absurd (hyi.2.trans (hu (Nat.succ_le_of_lt hlt))) (not_le.2 hyj.1)
        · exact absurd (hyj.2.trans (hu (Nat.succ_le_of_lt hlt))) (not_le.2 hyi.1)
    _ ≤ ρ (Ioc 0 T) := measure_mono (Set.iUnion₂_subset fun i _ =>
        Ioc_subset_Ioc (hus i).1 (hus (i + 1)).2)

/-- **Subgoal** (Theorem 5.1 proof, eq. (13)): the increments of
`t ↦ ∫_0^t ⟨M(ω(s)), d[ω]_π(s)⟩` over `(a, b]` are bounded by
`6 d² ∫_{(a,b]} |M(ω(s))| d tr[ω]_π(s)`. -/
theorem edist_matrixIntegral_le {π : ℕ → Partition T} {ω : ℝ → Rd d}
    (hω : ContinuousOn ω (Icc 0 T)) (hQV : HasQuadraticVariation π ω)
    {M : Rd d → (Rd d →L[ℝ] Rd d)} (hM : StronglyMeasurable M)
    (hfin : ∫⁻ x, ‖M x‖ₑ ∂weightedOccupationMeasure hQV ≠ ⊤) {a b : ℝ} (ha : 0 ≤ a)
    (hab : a ≤ b) (hb : b ≤ T) :
    edist (hQV.matrixIntegral (fun u i j => Rd.coord i (M (ω u) (Rd.basisVec j))) b)
      (hQV.matrixIntegral (fun u i j => Rd.coord i (M (ω u) (Rd.basisVec j))) a) ≤
      6 * (d : ℝ≥0∞) ^ 2 * ∫⁻ u in Ioc a b, ‖M (ω u)‖ₑ ∂hQV.traceMeasure := by
  set J := ∫⁻ u in Ioc a b, ‖M (ω u)‖ₑ ∂hQV.traceMeasure with hJ
  have hJfin : J ≠ ⊤ := ne_top_of_le_ne_top hfin (lintegral_Ioc_trace_le hω hQV hM ha hb)
  have hone : ∀ {y : ℝ → ℝ} (hy : HasScalarQuadraticVariation π y),
      hy.stieltjesMeasure ≤ (4 : ℝ≥0) • hQV.traceMeasure → ∀ i j,
      |hy.integral (fun u => Rd.coord i (M (ω u) (Rd.basisVec j))) b -
        hy.integral (fun u => Rd.coord i (M (ω u) (Rd.basisVec j))) a| ≤ 4 * J.toReal := by
    intro y hy hν i j
    have hint := integrableOn_coord hω hQV hν hM hfin i j
    unfold HasScalarQuadraticVariation.integral
    rw [setIntegral_Ioc_sub hint ha hab hb]
    have h1 : ENNReal.ofReal |∫ u in Ioc a b, Rd.coord i (M (ω u) (Rd.basisVec j))
        ∂hy.stieltjesMeasure| ≤ 4 * J := by
      rw [← Real.norm_eq_abs, ofReal_norm]
      refine (enorm_integral_le_lintegral_enorm _).trans ?_
      refine le_trans ?_ (lintegral_Ioc_le_four hQV hν (fun u => ‖M (ω u)‖ₑ) a b)
      refine lintegral_mono fun u => ?_
      rw [← ofReal_norm, ← ofReal_norm, Real.norm_eq_abs]
      exact ENNReal.ofReal_le_ofReal (abs_coord_apply_basisVec_le _ i j)
    have h4 : (4 : ℝ≥0∞) * J ≠ ⊤ := ENNReal.mul_ne_top (by norm_num) hJfin
    have := (ENNReal.ofReal_le_iff_le_toReal h4).1 h1
    rwa [ENNReal.toReal_mul, show ((4 : ℝ≥0∞)).toReal = 4 by norm_num] at this
  set X : ℝ → Fin d → Fin d → ℝ := fun t i j =>
    ((hQV.pair i j).integral (fun u => Rd.coord i (M (ω u) (Rd.basisVec j))) t -
      (hQV.coord i).integral (fun u => Rd.coord i (M (ω u) (Rd.basisVec j))) t -
      (hQV.coord j).integral (fun u => Rd.coord i (M (ω u) (Rd.basisVec j))) t) / 2 with hX
  have hMI : ∀ t, hQV.matrixIntegral (fun u i j => Rd.coord i (M (ω u) (Rd.basisVec j))) t =
      ∑ i, ∑ j, X t i j := fun t => rfl
  have key : ∀ i j, |X b i j - X a i j| ≤ 6 * J.toReal := by
    intro i j
    have hp := hone (hQV.pair i j) (stieltjesMeasure_le_four_trace hQV i j).1 i j
    have hi := hone (hQV.coord i) (stieltjesMeasure_le_four_trace hQV i j).2 i j
    have hj := hone (hQV.coord j) (stieltjesMeasure_le_four_trace hQV j i).2 i j
    rw [abs_le] at hp hi hj ⊢
    simp only [hX]
    constructor <;> linarith [hp.1, hp.2, hi.1, hi.2, hj.1, hj.2]
  have hreal : |∑ i, ∑ j, X b i j - ∑ i, ∑ j, X a i j| ≤ 6 * (d : ℝ) ^ 2 * J.toReal := by
    calc |∑ i, ∑ j, X b i j - ∑ i, ∑ j, X a i j| = |∑ i, ∑ j, (X b i j - X a i j)| := by
          simp only [Finset.sum_sub_distrib]
      _ ≤ ∑ i, ∑ j, |X b i j - X a i j| := (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ _i : Fin d, ∑ _j : Fin d, 6 * J.toReal :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => key i j
      _ = 6 * (d : ℝ) ^ 2 * J.toReal := by simp [Finset.sum_const]; ring
  rw [hMI, hMI, edist_dist, Real.dist_eq]
  calc ENNReal.ofReal |∑ i, ∑ j, X b i j - ∑ i, ∑ j, X a i j| ≤
        ENNReal.ofReal (6 * (d : ℝ) ^ 2 * J.toReal) := ENNReal.ofReal_le_ofReal hreal
    _ = 6 * (d : ℝ≥0∞) ^ 2 * J := by
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal hJfin,
          ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_pow (Nat.cast_nonneg _),
          ENNReal.ofReal_natCast]
        norm_num

/-- **Subgoal** (Theorem 5.1 proof, eq. (13)): the total variation on `[0,T]` of
`t ↦ ∫_0^t ⟨M(ω(s)), d[ω]_π(s)⟩` is at most `6 d² ‖M‖_{L^1(μ^T_ω)}`. -/
theorem eVariationOn_matrixIntegral_le {π : ℕ → Partition T} {ω : ℝ → Rd d}
    (hω : ContinuousOn ω (Icc 0 T)) (hQV : HasQuadraticVariation π ω)
    {M : Rd d → (Rd d →L[ℝ] Rd d)} (hM : StronglyMeasurable M)
    (hfin : ∫⁻ x, ‖M x‖ₑ ∂weightedOccupationMeasure hQV ≠ ⊤) :
    eVariationOn (hQV.matrixIntegral (fun u i j => Rd.coord i (M (ω u) (Rd.basisVec j))))
      (Icc 0 T) ≤ 6 * (d : ℝ≥0∞) ^ 2 * ∫⁻ x, ‖M x‖ₑ ∂weightedOccupationMeasure hQV := by
  have h := eVariationOn_le_measure (T := T)
    (φ := hQV.matrixIntegral (fun u i j => Rd.coord i (M (ω u) (Rd.basisVec j))))
    (ρ := (6 * (d : ℝ≥0∞) ^ 2) • hQV.traceMeasure.withDensity (fun u => ‖M (ω u)‖ₑ))
    (fun a b ha hab hb => by
      rw [Measure.smul_apply, withDensity_apply _ measurableSet_Ioc, smul_eq_mul]
      exact edist_matrixIntegral_le hω hQV hM hfin ha hab hb)
  refine h.trans ?_
  rw [Measure.smul_apply, withDensity_apply _ measurableSet_Ioc, smul_eq_mul]
  gcongr
  exact lintegral_Ioc_trace_le hω hQV hM le_rfl le_rfl

/-- **Subgoal** (Theorem 5.1 proof, eq. (13)): linearity of
`M ↦ ∫_0^t ⟨M(ω(s)), d[ω]_π(s)⟩` on `L^1(μ^T_ω)`. -/
theorem matrixIntegral_sub {π : ℕ → Partition T} {ω : ℝ → Rd d}
    (hω : ContinuousOn ω (Icc 0 T)) (hQV : HasQuadraticVariation π ω)
    {M M' : Rd d → (Rd d →L[ℝ] Rd d)} (hM : StronglyMeasurable M) (hM' : StronglyMeasurable M')
    (hfin : ∫⁻ x, ‖M x‖ₑ ∂weightedOccupationMeasure hQV ≠ ⊤)
    (hfin' : ∫⁻ x, ‖M' x‖ₑ ∂weightedOccupationMeasure hQV ≠ ⊤) {t : ℝ} (ht : t ∈ Icc 0 T) :
    hQV.matrixIntegral (fun u i j => Rd.coord i (M (ω u) (Rd.basisVec j))) t -
        hQV.matrixIntegral (fun u i j => Rd.coord i (M' (ω u) (Rd.basisVec j))) t =
      hQV.matrixIntegral (fun u i j => Rd.coord i ((M (ω u) - M' (ω u)) (Rd.basisVec j))) t := by
  have hsub : ∀ {y : ℝ → ℝ} (hy : HasScalarQuadraticVariation π y),
      hy.stieltjesMeasure ≤ (4 : ℝ≥0) • hQV.traceMeasure → ∀ i j,
      hy.integral (fun u => Rd.coord i (M (ω u) (Rd.basisVec j))) t -
        hy.integral (fun u => Rd.coord i (M' (ω u) (Rd.basisVec j))) t =
      hy.integral (fun u => Rd.coord i ((M (ω u) - M' (ω u)) (Rd.basisVec j))) t := by
    intro y hy hν i j
    have h1 := (integrableOn_coord hω hQV hν hM hfin i j).mono_set (Ioc_subset_Ioc le_rfl ht.2)
    have h2 := (integrableOn_coord hω hQV hν hM' hfin' i j).mono_set (Ioc_subset_Ioc le_rfl ht.2)
    unfold HasScalarQuadraticVariation.integral
    rw [← integral_sub h1 h2]
    refine setIntegral_congr_fun measurableSet_Ioc fun u _ => ?_
    simp [Rd.coord, inner_sub_left]
  unfold HasQuadraticVariation.matrixIntegral
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hp := hsub (hQV.pair i j) (stieltjesMeasure_le_four_trace hQV i j).1 i j
  have hi := hsub (hQV.coord i) (stieltjesMeasure_le_four_trace hQV i j).2 i j
  have hj := hsub (hQV.coord j) (stieltjesMeasure_le_four_trace hQV j i).2 i j
  beta_reduce
  linarith

/-- **Subgoal** (Theorem 5.1 proof, eq. (13) for smooth functions, Proposition 3.1): for
`F_m ∈ C^2_b`, `[∇F_m(ω), ω]_π(t) = ∫_0^t ⟨∇²F_m(ω(s)), d[ω]_π(s)⟩`. -/
theorem pathwiseCovariation_eq_matrixIntegral {π : ℕ → Partition T} {ω : ℝ → Rd d}
    (hω : ContinuousOn ω (Icc 0 T)) (hQV : HasQuadraticVariation π ω)
    (hosc : pathOscillation.Vanishes ω π) {Fm : Rd d → ℝ} (hF : ContDiffBounded 2 Fm) {t : ℝ}
    (ht : t ∈ Icc 0 T) :
    pathwiseCovariation π (gradient Fm) ω t =
      hQV.matrixIntegral (fun u i j => Rd.coord i (smoothHessian Fm (ω u) (Rd.basisVec j))) t :=
  (proposition_3_1 hω hQV hosc (follmer_ito_formula.contDiffBounded_gradient hF) t ht).limUnder_eq

/-- **Subgoal** (Theorem 5.1 proof, eq. (13)): `t ↦ ∫_0^t ⟨M(ω(s)), d[ω]_π(s)⟩` is continuous on
`[0,T]`, since `d tr[ω]_π` has no atoms. -/
theorem continuousOn_matrixIntegral {π : ℕ → Partition T} {ω : ℝ → Rd d}
    (hω : ContinuousOn ω (Icc 0 T)) (hQV : HasQuadraticVariation π ω)
    {M : Rd d → (Rd d →L[ℝ] Rd d)} (hM : StronglyMeasurable M)
    (hfin : ∫⁻ x, ‖M x‖ₑ ∂weightedOccupationMeasure hQV ≠ ⊤) :
    ContinuousOn (hQV.matrixIntegral (fun u i j => Rd.coord i (M (ω u) (Rd.basisVec j))))
      (Icc 0 T) := by
  have h : hQV.matrixIntegral (fun u i j => Rd.coord i (M (ω u) (Rd.basisVec j))) = fun t =>
      ∑ i, ∑ j, ((hQV.pair i j).integral (fun u => Rd.coord i (M (ω u) (Rd.basisVec j))) t -
        (hQV.coord i).integral (fun u => Rd.coord i (M (ω u) (Rd.basisVec j))) t -
        (hQV.coord j).integral (fun u => Rd.coord i (M (ω u) (Rd.basisVec j))) t) / 2 := rfl
  rw [h]
  refine continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ => ?_
  refine (((continuousOn_integral _ ?_).sub (continuousOn_integral _ ?_)).sub
    (continuousOn_integral _ ?_)).div_const 2
  · exact integrableOn_coord hω hQV (stieltjesMeasure_le_four_trace hQV i j).1 hM hfin i j
  · exact integrableOn_coord hω hQV (stieltjesMeasure_le_four_trace hQV i j).2 hM hfin i j
  · exact integrableOn_coord hω hQV (stieltjesMeasure_le_four_trace hQV j i).2 hM hfin i j

/-- **Subgoal** (Theorem 5.1 proof: the generalized covariation vanishes at zero). -/
theorem matrixIntegral_zero {π : ℕ → Partition T} {ω : ℝ → Rd d}
    (hQV : HasQuadraticVariation π ω) (G : ℝ → Fin d → Fin d → ℝ) : hQV.matrixIntegral G 0 = 0 := by
  simp [HasQuadraticVariation.matrixIntegral, HasScalarQuadraticVariation.integral]

/-- **Subgoal** (Theorem 5.1 proof): Hessians of `C^2_b` functions are `μ^T_ω`-integrable. -/
theorem integrable_smoothHessian {π : ℕ → Partition T} {ω : ℝ → Rd d}
    (hQV : HasQuadraticVariation π ω) {Fm : Rd d → ℝ} (hF : ContDiffBounded 2 Fm) :
    Integrable (smoothHessian Fm) (weightedOccupationMeasure hQV) := by
  have := isFiniteMeasure_occupation hQV
  obtain ⟨hc, C, hC⟩ := smoothHessian_continuous_bounded hF
  exact Integrable.of_bound hc.aestronglyMeasurable C (Eventually.of_forall hC)

/-- **Subgoal** (Theorem 5.1 proof, eq. (13)): the right-hand side of (13) is independent of
the `μ^T_ω`-representative of the integrand. -/
theorem matrixIntegral_congr_ae {π : ℕ → Partition T} {ω : ℝ → Rd d}
    (hω : ContinuousOn ω (Icc 0 T)) (hQV : HasQuadraticVariation π ω)
    {M M' : Rd d → (Rd d →L[ℝ] Rd d)} (h : M =ᵐ[weightedOccupationMeasure hQV] M') {t : ℝ}
    (ht : t ≤ T) :
    hQV.matrixIntegral (fun u i j => Rd.coord i (M (ω u) (Rd.basisVec j))) t =
      hQV.matrixIntegral (fun u i j => Rd.coord i (M' (ω u) (Rd.basisVec j))) t := by
  have hpath : ∀ᵐ u ∂hQV.traceMeasure.restrict (Icc 0 T), M (ω u) = M' (ω u) :=
    ae_of_ae_map (hω.aemeasurable measurableSet_Icc) h
  have hone : ∀ {y : ℝ → ℝ} (hy : HasScalarQuadraticVariation π y),
      hy.stieltjesMeasure ≤ (4 : ℝ≥0) • hQV.traceMeasure → ∀ i j,
      hy.integral (fun u => Rd.coord i (M (ω u) (Rd.basisVec j))) t =
        hy.integral (fun u => Rd.coord i (M' (ω u) (Rd.basisVec j))) t := by
    intro y hy hν i j
    have hac : hy.stieltjesMeasure.restrict (Icc 0 T) ≪ hQV.traceMeasure.restrict (Icc 0 T) := by
      refine Measure.absolutelyContinuous_of_le_smul (c := ((4 : ℝ≥0) : ℝ≥0∞)) ?_
      calc hy.stieltjesMeasure.restrict (Icc 0 T) ≤
            ((4 : ℝ≥0) • hQV.traceMeasure).restrict (Icc 0 T) := Measure.restrict_mono subset_rfl hν
        _ = ((4 : ℝ≥0) : ℝ≥0∞) • hQV.traceMeasure.restrict (Icc 0 T) := by
          rw [Measure.restrict_smul]; rfl
    have h1 : ∀ᵐ u ∂hy.stieltjesMeasure.restrict (Ioc 0 t), M (ω u) = M' (ω u) := by
      have h2 := hac.ae_le hpath
      exact ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Icc_self.trans (Icc_subset_Icc le_rfl ht)) h2
    unfold HasScalarQuadraticVariation.integral
    refine integral_congr_ae ?_
    filter_upwards [h1] with u hu
    rw [hu]
  unfold HasQuadraticVariation.matrixIntegral
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [hone (hQV.pair i j) (stieltjesMeasure_le_four_trace hQV i j).1 i j,
    hone (hQV.coord i) (stieltjesMeasure_le_four_trace hQV i j).2 i j,
    hone (hQV.coord j) (stieltjesMeasure_le_four_trace hQV j i).2 i j]

/-- **Subgoal** (Theorem 5.1 proof, eqs. (12) and (13)): for a strongly measurable
representative `𝒯` of the trace, the covariations `[∇F_m(ω), ω]_π` converge in total variation on
`[0,T]` to `t ↦ ∫_0^t ⟨𝒯(ω(s)), d[ω]_π(s)⟩`, which therefore equals `[∇F(ω), ω]_π` on `[0,T]`;
it is continuous, of finite variation, and vanishes at `0`. -/
theorem covariation_trace {π : ℕ → Partition T} {ω : ℝ → Rd d}
    (hω : ContinuousOn ω (Icc 0 T)) (hQV : HasQuadraticVariation π ω)
    (hosc : pathOscillation.Vanishes ω π) {F Fb : Rd d → ℝ} {H : Rd d → (Rd d →L[ℝ] Rd d)}
    (hH : IsWeakHessian F H) (A : ApproximatingSequence π ω Fb H)
    {Tr : Rd d → (Rd d →L[ℝ] Rd d)} (hTr : StronglyMeasurable Tr)
    (hTri : Integrable Tr (weightedOccupationMeasure hQV))
    (h : Tendsto (fun m => ∫⁻ x, ‖smoothHessian (A.seq m) x - Tr x‖ₑ ∂weightedOccupationMeasure hQV)
      atTop (𝓝 0)) :
    (∀ t ∈ Icc 0 T, weakCovariation A t =
      hQV.matrixIntegral (fun u i j => Rd.coord i (Tr (ω u) (Rd.basisVec j))) t) ∧
    Tendsto (fun m => eVariationOn (fun t => pathwiseCovariation π (gradient (A.seq m)) ω t -
      weakCovariation A t) (Icc 0 T)) atTop (𝓝 0) ∧
    ContinuousOn (weakCovariation A) (Icc 0 T) ∧
    BoundedVariationOn (weakCovariation A) (Icc 0 T) ∧
    weakCovariation A 0 = 0 := by
  set μ := weightedOccupationMeasure hQV with hμ
  have hT : 0 ≤ T := (π 0).nonneg
  have hTfin : ∫⁻ x, ‖Tr x‖ₑ ∂μ ≠ ⊤ := hTri.2.ne
  have hD : ∀ m, 1 ≤ m → StronglyMeasurable (fun x => smoothHessian (A.seq m) x - Tr x) :=
    fun m hm => (smoothHessian_continuous_bounded (A.smooth m hm)).1.stronglyMeasurable.sub hTr
  have hDfin : ∀ m, 1 ≤ m → ∫⁻ x, ‖smoothHessian (A.seq m) x - Tr x‖ₑ ∂μ ≠ ⊤ :=
    fun m hm => ((integrable_smoothHessian hQV (A.smooth m hm)).sub hTri).2.ne
  have heq : ∀ m, 1 ≤ m → ∀ t ∈ Icc 0 T, pathwiseCovariation π (gradient (A.seq m)) ω t -
      hQV.matrixIntegral (fun u i j => Rd.coord i (Tr (ω u) (Rd.basisVec j))) t =
      hQV.matrixIntegral (fun u i j => Rd.coord i
        ((fun x => smoothHessian (A.seq m) x - Tr x) (ω u) (Rd.basisVec j))) t := by
    intro m hm t ht
    rw [pathwiseCovariation_eq_matrixIntegral hω hQV hosc (A.smooth m hm) ht]
    exact matrixIntegral_sub hω hQV
      (smoothHessian_continuous_bounded (A.smooth m hm)).1.stronglyMeasurable hTr
      (integrable_smoothHessian hQV (A.smooth m hm)).2.ne hTfin ht
  have hc6 : (6 * (d : ℝ≥0∞) ^ 2) ≠ ⊤ :=
    ENNReal.mul_ne_top (by norm_num) (ENNReal.pow_ne_top (ENNReal.natCast_ne_top d))
  have hb : Tendsto (fun m => 6 * (d : ℝ≥0∞) ^ 2 *
      ∫⁻ x, ‖smoothHessian (A.seq m) x - Tr x‖ₑ ∂μ) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul h (Or.inr hc6)
  have hi : ∀ t ∈ Icc 0 T, weakCovariation A t =
      hQV.matrixIntegral (fun u i j => Rd.coord i (Tr (ω u) (Rd.basisVec j))) t := by
    intro t ht
    refine tendsto_nhds_unique (theorem_5_1.tendsto_covariation hω hQV hosc hH A ht) ?_
    rw [tendsto_iff_edist_tendsto_0]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hb
      (Eventually.of_forall fun _ => bot_le) ?_
    filter_upwards [eventually_ge_atTop 1] with m hm
    have e1 : edist (pathwiseCovariation π (gradient (A.seq m)) ω t)
        (hQV.matrixIntegral (fun u i j => Rd.coord i (Tr (ω u) (Rd.basisVec j))) t) =
        edist (hQV.matrixIntegral (fun u i j => Rd.coord i
          ((fun x => smoothHessian (A.seq m) x - Tr x) (ω u) (Rd.basisVec j))) t)
        (hQV.matrixIntegral (fun u i j => Rd.coord i
          ((fun x => smoothHessian (A.seq m) x - Tr x) (ω u) (Rd.basisVec j))) 0) := by
      rw [edist_dist, edist_dist, Real.dist_eq, Real.dist_eq, heq m hm t ht, matrixIntegral_zero,
        sub_zero]
    rw [e1]
    refine (edist_matrixIntegral_le hω hQV (hD m hm) (hDfin m hm) le_rfl ht.1 ht.2).trans ?_
    gcongr
    exact lintegral_Ioc_trace_le hω hQV (hD m hm) le_rfl ht.2
  have hvar : eVariationOn (weakCovariation A) (Icc 0 T) =
      eVariationOn (hQV.matrixIntegral (fun u i j => Rd.coord i (Tr (ω u) (Rd.basisVec j))))
        (Icc 0 T) :=
    eVariationOn.eq_of_edist_zero_on fun t ht => by rw [hi t ht, edist_self]
  refine ⟨hi, ?_, ?_, ?_, ?_⟩
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hb
      (Eventually.of_forall fun _ => bot_le) ?_
    filter_upwards [eventually_ge_atTop 1] with m hm
    have e : eVariationOn (fun t => pathwiseCovariation π (gradient (A.seq m)) ω t -
        weakCovariation A t) (Icc 0 T) = eVariationOn (hQV.matrixIntegral (fun u i j => Rd.coord i
          ((fun x => smoothHessian (A.seq m) x - Tr x) (ω u) (Rd.basisVec j)))) (Icc 0 T) :=
      eVariationOn.eq_of_edist_zero_on fun t ht => by rw [hi t ht, heq m hm t ht, edist_self]
    rw [e]
    have hv := eVariationOn_matrixIntegral_le hω hQV (hD m hm) (hDfin m hm)
    beta_reduce
    exact hv
  · have hcont := continuousOn_matrixIntegral hω hQV hTr hTfin
    refine hcont.congr ?_
    intro t ht
    exact hi t ht
  · have hle := eVariationOn_matrixIntegral_le hω hQV hTr hTfin
    rw [← hvar] at hle
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top hc6 hTfin) hle
  · rw [hi 0 ⟨le_rfl, hT⟩, matrixIntegral_zero]

end theorem_5_1

end WeakPathwiseIto
