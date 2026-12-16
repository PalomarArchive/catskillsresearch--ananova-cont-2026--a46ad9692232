/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache-2.0 license as described in file LICENSE.
-/
module

public import Mathlib
public import WeakPathwiseIto.Main.Proposition54Steps
public import WeakPathwiseIto.Main.Proposition53Proof
public import WeakPathwiseIto.Main.Proposition53Assembly
public import WeakPathwiseIto.Stochastic.ItoLimit
public import WeakPathwiseIto.Appendix.AppendixBLr
public import WeakPathwiseIto.Appendix.AppendixBDomination

/-!
# Proposition 5.4: the stochastic part

Helper results for Proposition 5.4 of arXiv:2608.07365v3 (relation with the Föllmer–Protter
formula): the smooth Itô martingales `J_m(t) = ∫_0^t ∇F_m(B(s)) dB(s)` of the standard
mollifications `F_m = η_m * F`, the `L¹(ℙ_x)` Cauchy property of `J_m(T)` (classical Itô formula
for `F_m` + domination by a single `L^p` function + Lemma A.1), the `ds ⊗ dℙ_x`-a.e. convergence
`∇F_m(B(s)) → ∇F(B(s))`, and the identification of the limit with the pathwise integral of
Theorem 5.1.

ROUTE NOTE: the paper identifies the `L¹` limit `Y` of `J_m(T)` through Doob's weak-`L¹` maximal
inequality and the Brownian martingale representation theorem. Here the limit is constructed
directly as a general local Itô integral of `∇F(B)` (`itoLimit.exists_isGeneralLocalItoIntegral_limit`),
without the martingale representation theorem.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal RealInnerProductSpace

namespace WeakPathwiseIto

namespace proposition_5_4

variable {d : ℕ} {T : ℝ}

/-- **Subgoal** (Proposition 5.4, smooth integrals `J_m` along `π`): if `∑_n |π_n| < ∞`, the Itô
Riemann sums of a Lipschitz `g` along `π_n` converge to the `L²` integral `∫ g(B) dB` uniformly on
`[0, T]`, almost surely (BDG bound + Tonelli; same proof as the v2 lemma under Assumption 2). -/
theorem ae_tendsto_sup_itoRiemannSum_sub_of_summable (hT : 0 < T) {π : ℕ → Partition T}
    (hs0 : Summable fun n => (π n).mesh) (x : Rd d) {g : Rd d → Rd d} {K : ℝ≥0}
    (hg : LipschitzWith K g)
    (J : ℝ → CanonicalWienerSpace d T → ℝ)
    (hJ : ∀ t ∈ Icc 0 T, IsL2ItoIntegral x (fun u ω => g (CanonicalWienerSpace.path ω u)) t (J t))
    (hJc : ∀ᵐ ω ∂CanonicalWienerSpace.P (T := T) x, ContinuousOn (fun t => J t ω) (Icc 0 T)) :
    ∀ᵐ ω ∂CanonicalWienerSpace.P (T := T) x,
      Tendsto (fun n => ⨆ t ∈ Icc 0 T, ‖itoRiemannSum (π n) g t ω - J t ω‖ₑ) atTop (𝓝 0) := by
  set P := CanonicalWienerSpace.P (T := T) x with hPdef
  obtain ⟨C, hC⟩ := proposition_5_3.lintegral_sup_itoRiemannSum_sub_le (d := d) (T := T)
  set X : ℕ → CanonicalWienerSpace d T → ℝ≥0∞ := fun n ω =>
    ⨆ t ∈ Icc 0 T, ‖itoRiemannSum (π n) g t ω - J t ω‖ₑ ^ 2 with hXdef
  have hXm : ∀ n, AEMeasurable (X n) P := by
    intro n
    classical
    set D' : ℝ → CanonicalWienerSpace d T → ℝ := fun t ω =>
      if t ∈ Icc 0 T then itoRiemannSum (π n) g t ω - J t ω else 0 with hD'
    have h1 : ∀ t, AEMeasurable (D' t) P := by
      intro t
      by_cases ht : t ∈ Icc 0 T
      · simp only [hD', ht, ite_true]
        exact ((proposition_5_3.isL2ItoIntegral_itoRiemannSum_of_lipschitz x (π n) hg ht).2.1.sub
          (hJ t ht).2.1).aestronglyMeasurable.aemeasurable
      · simp only [hD', ht, ite_false]
        exact aemeasurable_const
    have h2' : ∀ᵐ ω ∂P, ContinuousOn (fun t => D' t ω) (Icc 0 T) := by
      filter_upwards [hJc] with ω hω
      exact ((proposition_5_3.continuousOn_itoRiemannSum (π n) g ω).sub hω).congr fun t ht => by
        simp only [hD', ht, ite_true, Pi.sub_apply]
    refine (proposition_5_3.aemeasurable_iSup_Icc h1 h2').congr (Eventually.of_forall fun ω => ?_)
    exact iSup_congr fun t => iSup_congr fun ht => by simp only [hD', ht, ite_true]
  have hs : Summable fun n => (d : ℝ) * T * (π n).mesh := hs0.mul_left _
  have hsum : ∑' n, ∫⁻ ω, X n ω ∂P < ∞ := by
    refine lt_of_le_of_lt (ENNReal.tsum_le_tsum fun n => hC x (π n) g K hg J hJ hJc) ?_
    rw [ENNReal.tsum_mul_left, ← ENNReal.ofReal_tsum_of_nonneg
      (fun n => mul_nonneg (mul_nonneg (Nat.cast_nonneg d) hT.le) (π n).mesh_nonneg) hs]
    exact ENNReal.mul_lt_top (by simp [ENNReal.mul_lt_top]) ENNReal.ofReal_lt_top
  filter_upwards [appendix_B.ae_tendsto_zero_of_tsum_lintegral_lt_top hXm hsum] with ω hω
  exact proposition_5_3.tendsto_iSup_of_tendsto_iSup_sq
    (f := fun n t => itoRiemannSum (π n) g t ω - J t ω) hω

/-- **Subgoal** (Proposition 5.4): the gradient of a mollification is the mollified weak
gradient, `∇(u ⋆ ψ)(x) = ∫ ψ(x - y) G(y) dy`. -/
theorem gradient_mollify_eq {u : Rd d → ℝ} {G : Rd d → Rd d}
    (hG : IsWeakGradient u G) (hGl : LocallyIntegrable G) {ψ : Rd d → ℝ}
    (hψ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ) (hψc : HasCompactSupport ψ) (x : Rd d) :
    gradient (fun x => ∫ y, u y * ψ (x - y)) x = ∫ y, ψ (x - y) • G y := by
  rw [(theorem_2_1_first.contDiff_convolution hG hψ hψc).2 x]
  have hI : Integrable (fun y => ψ (x - y) • G y) :=
    hGl.integrable_smul_left_of_hasCompactSupport
      (hψ.continuous.comp (continuous_sub_left x)) (hψc.comp_homeomorph (Homeomorph.subLeft x))
  have hexp := (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr' (∫ y, ψ (x - y) • G y)
  rw [← hexp]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hb : (EuclideanSpace.basisFun (Fin d) ℝ) i = Rd.basisVec i := by
    simp [Rd.basisVec]
  rw [hb, ← integral_inner hI]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only [Rd.coord, inner_smul_right, real_inner_comm]
  ring

/-- **Subgoal** (Proposition 5.4): a weak gradient is locally integrable (its coordinates are). -/
theorem locallyIntegrable_of_isWeakGradient {u : Rd d → ℝ} {G : Rd d → Rd d}
    (hG : IsWeakGradient u G) : LocallyIntegrable G := by
  have hexp : G = fun z => ∑ i, Rd.coord i (G z) • Rd.basisVec i := by
    funext z
    conv_lhs => rw [← (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr' (G z)]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Rd.coord, Rd.basisVec, EuclideanSpace.basisFun_apply]
    rw [real_inner_comm]
  rw [hexp, locallyIntegrable_iff]
  intro K hK
  exact integrable_finsetSum _ fun i _ => ((hG i).2.1.integrableOn_isCompact hK).smul_const _

/-- **Subgoal** (Proposition 5.4): `c M f + k |f| ∈ L^p` for `f ∈ L^p`, `p > 1` (Hardy–Littlewood
maximal inequality). -/
theorem lintegral_dom_rpow_ne_top {f : Rd d → ℝ} (hf : Measurable f) {p : ℝ} (hp : 1 < p)
    (hfp : ∫⁻ z, ‖f z‖ₑ ^ p ≠ ∞) {c k : ℝ≥0∞} (hc : c ≠ ∞) (hk : k ≠ ∞) :
    ∫⁻ z, (c * localMaximalFunction.full f z + k * ‖f z‖ₑ) ^ p ≠ ∞ := by
  have hMp : ∫⁻ z, localMaximalFunction.full f z ^ p ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ (hardyLittlewood.lintegral_rpow_le_full hf hp)
    have hK : ENNReal.ofReal p * (2 * (2 ^ d) ^ 2) * (2 ^ (p - 1) / ENNReal.ofReal (p - 1)) ≠ ∞ :=
      ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (ENNReal.mul_ne_top (by simp) (ENNReal.pow_ne_top (ENNReal.pow_ne_top (by simp)))))
        (ENNReal.div_ne_top (ENNReal.rpow_ne_top_of_nonneg (by linarith) (by simp))
          (ENNReal.ofReal_pos.2 (by linarith)).ne')
    exact ENNReal.mul_ne_top hK hfp
  have hb : ∀ z, (c * localMaximalFunction.full f z + k * ‖f z‖ₑ) ^ p ≤
      2 ^ (p - 1) * ((c * localMaximalFunction.full f z) ^ p + (k * ‖f z‖ₑ) ^ p) := fun z =>
    ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ hp.le
  refine ne_top_of_le_ne_top ?_ (lintegral_mono hb)
  rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (by linarith) (by simp)),
    lintegral_add_right _ ((hf.enorm.const_mul k).pow_const p)]
  refine ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by linarith) (by simp))
    (ENNReal.add_ne_top.2 ⟨?_, ?_⟩)
  · simp_rw [ENNReal.mul_rpow_of_nonneg _ _ (by linarith : (0 : ℝ) ≤ p)]
    rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (by linarith) hc)]
    exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by linarith) hc) hMp
  · simp_rw [ENNReal.mul_rpow_of_nonneg _ _ (by linarith : (0 : ℝ) ≤ p)]
    rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (by linarith) hk)]
    exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by linarith) hk) hfp

/-- **Subgoal** (Proposition 5.4): `a ≤ 1 + a^p` for `p ≥ 1`. -/
theorem le_one_add_rpow (a : ℝ≥0∞) {p : ℝ} (hp : 1 ≤ p) : a ≤ 1 + a ^ p := by
  rcases le_total a 1 with h | h
  · exact h.trans le_self_add
  · refine le_trans ?_ le_add_self
    calc a = a ^ (1 : ℝ) := (ENNReal.rpow_one a).symm
      _ ≤ a ^ p := ENNReal.rpow_le_rpow_of_exponent_le h hp

/-- **Subgoal** (Proposition 5.4, `F_m(B(T))` is dominated in `L¹(ℙ_x)`): the transition density
at time `T > 0` is bounded, so `E_x g(B(T)) ≤ 1 + (2πT)^{-d/2} ∫ g^p`. -/
theorem lintegral_B_le (hT : 0 < T) (x : Rd d) {g : Rd d → ℝ≥0∞} (hg : Measurable g) {p : ℝ}
    (hp : 1 ≤ p) :
    ∫⁻ ω, g (CanonicalWienerSpace.B T ω) ∂CanonicalWienerSpace.P (T := T) x ≤
      1 + ENNReal.ofReal ((2 * Real.pi * T) ^ (-(d : ℝ) / 2)) * ∫⁻ z, g z ^ p := by
  have hP := CanonicalWienerSpace.isProbabilityMeasure_P (d := d) (T := T) x
  calc ∫⁻ ω, g (CanonicalWienerSpace.B T ω) ∂CanonicalWienerSpace.P (T := T) x
      ≤ ∫⁻ ω, (1 + g (CanonicalWienerSpace.B T ω) ^ p) ∂CanonicalWienerSpace.P (T := T) x :=
        lintegral_mono fun ω => le_one_add_rpow _ hp
    _ = 1 + ∫⁻ ω, g (CanonicalWienerSpace.B T ω) ^ p ∂CanonicalWienerSpace.P (T := T) x := by
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
    _ = 1 + brownianHitting.heatSemigroup d T (fun z => g z ^ p) x := by
        rw [brownianHitting.lintegral_B_eq_heatSemigroup hT le_rfl (hg.pow_const p) x]
    _ ≤ _ := by
        gcongr
        unfold brownianHitting.heatSemigroup
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_mono fun z => mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
        exact brownianHitting.heatKernel_le hT le_rfl _

/-- **Subgoal** (Proposition 5.4, Lemma A.1 in expectation): for `G^p` integrable (`p ≥ 1`),
`E_x ∫_0^T G(B(s)) ds < ∞` outside a polar set. -/
theorem exists_polar_lintegral_timeIntegral_lt_top (hT : 0 < T) {p : ℝ} (hp : 1 ≤ p)
    {G : Rd d → ℝ≥0∞} (hG : Measurable G) (hfin : ∫⁻ z, G z ^ p ≠ ∞) :
    ∃ E : Set (Rd d), IsBrownianPolar d T E ∧ ∀ x ∉ E,
      ∫⁻ ω, (∫⁻ s in Ioc 0 T, G (CanonicalWienerSpace.B s ω)) ∂CanonicalWienerSpace.P (T := T) x
        < ∞ := by
  obtain ⟨E, hE, hU⟩ := appendix_B.exists_polar_setLIntegral_heatSemigroup_lt_top T
    (hG.pow_const p) hfin
  refine ⟨E, hE, fun x hx => ?_⟩
  have hP := CanonicalWienerSpace.isProbabilityMeasure_P (d := d) (T := T) x
  have hBu := brownianHitting.measurable_B_uncurry (d := d) hT.le
  have hm2 : Measurable fun ω : CanonicalWienerSpace d T =>
      ∫⁻ s in Ioc 0 T, G (CanonicalWienerSpace.B s ω) ^ p := by
    have : Measurable fun q : CanonicalWienerSpace d T × ℝ =>
        G (CanonicalWienerSpace.B q.2 q.1) ^ p :=
      (hG.pow_const p).comp (hBu.comp (measurable_snd.prodMk measurable_fst))
    exact this.lintegral_prod_right'
  calc ∫⁻ ω, (∫⁻ s in Ioc 0 T, G (CanonicalWienerSpace.B s ω)) ∂CanonicalWienerSpace.P (T := T) x
      ≤ ∫⁻ ω, (ENNReal.ofReal T + ∫⁻ s in Ioc 0 T, G (CanonicalWienerSpace.B s ω) ^ p)
          ∂CanonicalWienerSpace.P (T := T) x := by
        refine lintegral_mono fun ω => ?_
        calc ∫⁻ s in Ioc 0 T, G (CanonicalWienerSpace.B s ω)
            ≤ ∫⁻ s in Ioc 0 T, (1 + G (CanonicalWienerSpace.B s ω) ^ p) :=
              lintegral_mono fun s => le_one_add_rpow _ hp
          _ ≤ _ := by
              rw [lintegral_add_left measurable_const, setLIntegral_const, Real.volume_Ioc,
                one_mul, sub_zero]
    _ = ENNReal.ofReal T + ∫⁻ s in Ioc 0 T,
          brownianHitting.heatSemigroup d s (fun z => G z ^ p) x := by
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
          appendix_B.lintegral_timeIntegral_eq x hT.le (hG.pow_const p)]
    _ < ∞ := ENNReal.add_lt_top.2 ⟨ENNReal.ofReal_lt_top, hU T hT x hx⟩

/-- **Subgoal** (Proposition 5.4, the Hessian dominator of Corollary 5.3): a Borel version `H₀`
of the weak Hessian and a single `G ∈ L^p` with `|∇²F_m - H₀| ≤ G` for all `m ≥ 1`, and
`∇²F_m → H₀` almost everywhere. -/
theorem exists_hessian_dominator {η : Rd d → ℝ} (hη : IsStandardMollifier η) {p : ℝ} (hp : 1 < p)
    {F : Rd d → ℝ} (hFp : MemW 2 (ENNReal.ofReal p) F) (hF1 : MemW 2 1 F) :
    ∃ H₀ : Rd d → (Rd d →L[ℝ] Rd d), StronglyMeasurable H₀ ∧
      (∀ H : Rd d → (Rd d →L[ℝ] Rd d), IsWeakHessian F H → H =ᵐ[volume] H₀) ∧
      ∃ Gd : Rd d → ℝ≥0∞, Measurable Gd ∧ ∫⁻ z, Gd z ^ p ≠ ∞ ∧ (∀ z, ‖H₀ z‖ₑ ≤ Gd z) ∧
        (∀ m, 1 ≤ m → ∀ z,
          ‖smoothHessian (standardMollification η F m) z - H₀ z‖ₑ ≤ Gd z) ∧
        ∀ᵐ z, Tendsto (fun m => ‖smoothHessian (standardMollification η F m) z - H₀ z‖ₑ)
          atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := corollary_5_3.exists_bound hη
  set c : ℝ≥0∞ := ENNReal.ofReal C * volume (Metric.ball (0 : Rd d) 1) with hc
  have hcne : c ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_ball_lt_top.ne
  obtain ⟨H₁, hH₁⟩ := theorem_5_2.exists_isWeakHessian hF1
  obtain ⟨G₁, hG₁⟩ := theorem_5_2.exists_isWeakGradient (k := 2) (by norm_num) hF1
  have hH₁m : AEStronglyMeasurable H₁ volume := (theorem_5_1.isWeakHessian_ae hH₁ hH₁).1
  set H₀ := hH₁m.mk H₁ with hH₀
  have hH₀s : StronglyMeasurable H₀ := hH₁m.stronglyMeasurable_mk
  have hH₀e : H₁ =ᵐ[volume] H₀ := hH₁m.ae_eq_mk
  have hH₀i : Integrable H₀ := (theorem_2_1_second.integrable_hessian hF1 hH₁).congr hH₀e
  have hH₀p : MemLp H₀ (ENNReal.ofReal p) :=
    (theorem_5_2.memLp_of_isWeakHessian hFp hH₁).ae_eq hH₀e
  set Fm : ℕ → Rd d → ℝ := standardMollification η F with hFm
  have hhess : ∀ m, 1 ≤ m → ∀ z,
      smoothHessian (Fm m) z = ∫ y, mollifierScale η m (z - y) • H₀ y := by
    intro m hm z
    have h := theorem_5_2.smoothHessian_convolution hG₁ hH₁ (corollary_5_3.contDiff_scale hη m)
      (corollary_5_3.hasCompactSupport_scale hη hm) z
    refine h.trans (integral_congr_ae ?_)
    filter_upwards [hH₀e] with y hy
    rw [hy]
  set M : Rd d → ℝ≥0∞ := localMaximalFunction.full (fun z => ‖H₀ z‖) with hM
  set Gd : Rd d → ℝ≥0∞ := fun z => c * M z + 1 * ‖‖H₀ z‖‖ₑ with hGd
  have hMeq : ∀ z, localMaximalFunction.full H₀ z = M z := fun z => by
    simp only [hM, localMaximalFunction.full, localMaximalFunction, enorm_norm]
  have hle : ∀ m, 1 ≤ m → ∀ z, ‖smoothHessian (Fm m) z - H₀ z‖ₑ ≤ Gd z := fun m hm z => by
    simp only [hGd, hhess m hm z, one_mul, enorm_norm]
    rw [← hMeq]
    exact corollary_5_3.enorm_conv_sub_le hη hC hm H₀ z
  have : CompleteSpace (Rd d →L[ℝ] Rd d) := FiniteDimensional.complete ℝ _
  have hconv : ∀ᵐ z, Tendsto (fun m => ‖smoothHessian (Fm m) z - H₀ z‖ₑ) atTop (𝓝 0) := by
    filter_upwards [corollary_5_3.ae_tendsto_conv_sub hη hH₀i.locallyIntegrable] with z hz
    refine Tendsto.congr' ?_ hz
    filter_upwards [eventually_ge_atTop 1] with m hm
    rw [hhess m hm z]
  have hMm : Measurable M := localMaximalFunction.measurable_full _
  have hGm : Measurable Gd := (hMm.const_mul c).add (hH₀s.measurable.norm.enorm.const_mul 1)
  have hHp : ∫⁻ z, ‖‖H₀ z‖‖ₑ ^ p ≠ ∞ :=
    appendix_B.lintegral_enorm_rpow_ne_top (by linarith) hH₀p.norm
  refine ⟨H₀, hH₀s, fun H hH => ((theorem_5_1.isWeakHessian_ae hH₁ hH).2.symm).trans hH₀e,
    Gd, hGm, lintegral_dom_rpow_ne_top hH₀s.measurable.norm hp hHp hcne
    ENNReal.one_ne_top, fun z => ?_, hle, hconv⟩
  simp only [hGd, one_mul, enorm_norm]
  exact le_add_self

/-- **Subgoal** (Proposition 5.4, the function dominator): a single `G ∈ L^p` with
`|F_m| ≤ G` for all `m ≥ 1` (`F ∈ L^p`, mollifier bound by the maximal function). -/
theorem exists_function_dominator {η : Rd d → ℝ} (hη : IsStandardMollifier η) {p : ℝ}
    (hp : 1 < p) {F : Rd d → ℝ} (hFp : MemW 2 (ENNReal.ofReal p) F) :
    ∃ Gf : Rd d → ℝ≥0∞, Measurable Gf ∧ ∫⁻ z, Gf z ^ p ≠ ∞ ∧
      ∀ m, 1 ≤ m → ∀ z, ‖standardMollification η F m z‖ₑ ≤ Gf z := by
  obtain ⟨C, hC⟩ := corollary_5_3.exists_bound hη
  set c : ℝ≥0∞ := ENNReal.ofReal C * volume (Metric.ball (0 : Rd d) 1) with hc
  have hcne : c ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_ball_lt_top.ne
  have hFm : AEStronglyMeasurable F volume := hFp.1.aestronglyMeasurable
  set F₀ := hFm.mk F with hF₀
  have hF₀s : StronglyMeasurable F₀ := hFm.stronglyMeasurable_mk
  have hF₀e : F =ᵐ[volume] F₀ := hFm.ae_eq_mk
  have hF₀p : MemLp F₀ (ENNReal.ofReal p) := hFp.1.ae_eq hF₀e
  set Gf : Rd d → ℝ≥0∞ := fun z => c * localMaximalFunction.full F₀ z + 2 * ‖F₀ z‖ₑ with hGf
  have hconv : ∀ m z, standardMollification η F m z = ∫ y, mollifierScale η m (z - y) • F₀ y :=
    fun m z => by
      unfold standardMollification
      refine integral_congr_ae ?_
      filter_upwards [hF₀e] with y hy
      rw [hy, smul_eq_mul, mul_comm]
  refine ⟨Gf, (localMaximalFunction.measurable_full _).const_mul c |>.add
    (hF₀s.measurable.enorm.const_mul 2),
    lintegral_dom_rpow_ne_top hF₀s.measurable hp
      (appendix_B.lintegral_enorm_rpow_ne_top (by linarith) hF₀p) hcne (by simp),
    fun m hm z => ?_⟩
  rw [hconv m z]
  calc ‖∫ y, mollifierScale η m (z - y) • F₀ y‖ₑ
      ≤ ‖(∫ y, mollifierScale η m (z - y) • F₀ y) - F₀ z‖ₑ + ‖F₀ z‖ₑ := by
        have := enorm_add_le ((∫ y, mollifierScale η m (z - y) • F₀ y) - F₀ z) (F₀ z)
        simpa using this
    _ ≤ (c * localMaximalFunction.full F₀ z + ‖F₀ z‖ₑ) + ‖F₀ z‖ₑ :=
        add_le_add (corollary_5_3.enorm_conv_sub_le hη hC hm F₀ z) le_rfl
    _ = Gf z := by simp only [hGf]; rw [two_mul, add_assoc]

/-- **Subgoal** (Proposition 5.4, `L¹`-Cauchy criterion): if `|X_m - X_k| ≤ Y_m + Y_k` a.s. and
`E Y_m → 0`, then `X_m` is Cauchy in `L¹`. -/
theorem lintegral_cauchy_of_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : ℕ → Ω → ℝ} {Y : ℕ → Ω → ℝ≥0∞} (hY : ∀ m, AEMeasurable (Y m) μ)
    (hle : ∀ m k, ∀ᵐ ω ∂μ, ‖X m ω - X k ω‖ₑ ≤ Y m ω + Y k ω)
    (hlim : Tendsto (fun m => ∫⁻ ω, Y m ω ∂μ) atTop (𝓝 0)) :
    ∀ δ : ℝ≥0∞, 0 < δ → ∃ M, ∀ m ≥ M, ∀ k ≥ M, ∫⁻ ω, ‖X m ω - X k ω‖ₑ ∂μ ≤ δ := by
  intro δ hδ
  have hδ2 : 0 < δ / 2 := ENNReal.div_pos hδ.ne' ENNReal.ofNat_ne_top
  obtain ⟨M, hM⟩ := eventually_atTop.1 ((ENNReal.tendsto_nhds_zero.1 hlim) _ hδ2)
  refine ⟨M, fun m hm k hk => ?_⟩
  calc ∫⁻ ω, ‖X m ω - X k ω‖ₑ ∂μ ≤ ∫⁻ ω, (Y m ω + Y k ω) ∂μ := lintegral_mono_ae (hle m k)
    _ = ∫⁻ ω, Y m ω ∂μ + ∫⁻ ω, Y k ω ∂μ := lintegral_add_left' (hY m) _
    _ ≤ δ / 2 + δ / 2 := add_le_add (hM m hm) (hM k hk)
    _ = δ := ENNReal.add_halves δ

/-- **Subgoal** (Proposition 5.4, `∇F_m(B(s)) → ∇F(B(s))` for `ds ⊗ dℙ_x`-a.e. `(s, ω)`): `∇F_m =
η_m * ∇F → ∇F` almost everywhere in `ℝ^d` (Lebesgue differentiation), and Brownian motion spends
zero time in Lebesgue-null sets. Holds for every starting point and every weak gradient. -/
theorem ae_ae_tendsto_gradient (hT : 0 ≤ T) {η : Rd d → ℝ} (hη : IsStandardMollifier η)
    {F : Rd d → ℝ} {G : Rd d → Rd d} (hG : IsWeakGradient F G) (x : Rd d) :
    ∀ᵐ ω ∂CanonicalWienerSpace.P (T := T) x, ∀ᵐ u ∂(volume.restrict (Ioc 0 T)),
      Tendsto (fun m => gradient (standardMollification η F (m + 1))
        (CanonicalWienerSpace.path ω u)) atTop (𝓝 (G (CanonicalWienerSpace.path ω u))) := by
  have hGl := locallyIntegrable_of_isWeakGradient hG
  have hgrad : ∀ m z, gradient (standardMollification η F (m + 1)) z =
      ∫ y, mollifierScale η (m + 1) (z - y) • G y := fun m z =>
    gradient_mollify_eq hG hGl (corollary_5_3.contDiff_scale hη (m + 1))
      (corollary_5_3.hasCompactSupport_scale hη (by omega)) z
  have hae := corollary_5_3.ae_tendsto_conv_sub hη hGl
  set N := {z | ¬ Tendsto (fun m : ℕ => ‖(∫ y, mollifierScale η m (z - y) • G y) - G z‖ₑ)
    atTop (𝓝 0)} with hN
  have hN0 : volume N = 0 := ae_iff.1 hae
  filter_upwards [corollary_5_3.ae_ae_notMem_of_null hT hN0 x] with ω hω
  filter_upwards [hω] with u hu
  have h1 : Tendsto (fun m : ℕ => ‖(∫ y, mollifierScale η m (CanonicalWienerSpace.B u ω - y) • G y)
      - G (CanonicalWienerSpace.B u ω)‖ₑ) atTop (𝓝 0) := by
    by_contra h
    exact hu h
  have h2 := (tendsto_add_atTop_iff_nat 1).2 h1
  rw [tendsto_iff_edist_tendsto_0]
  refine h2.congr fun m => ?_
  rw [edist_eq_enorm_sub]
  show _ = ‖gradient (standardMollification η F (m + 1)) (CanonicalWienerSpace.B u ω) - _‖ₑ
  rw [hgrad]
  rfl

/-- **Subgoal** (Proposition 5.4, a.s. uniformly convergent subsequence): convergence in
probability `ℙ(ε² < X_m) → 0` of nonnegative variables gives a subsequence with `X_{φ(k)} → 0`
almost surely (Borel–Cantelli). -/
theorem exists_subseq_ae_tendsto_zero {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : ℕ → Ω → ℝ≥0∞}
    (h : ∀ ε : ℝ≥0∞, 0 < ε → Tendsto (fun m => μ {ω | ε ^ 2 < X m ω}) atTop (𝓝 0)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ᵐ ω ∂μ, Tendsto (fun k => X (φ k) ω) atTop (𝓝 0) := by
  set ε : ℕ → ℝ≥0∞ := fun k => 2⁻¹ ^ k with hε
  have hεpos : ∀ k, 0 < ε k := fun k => ENNReal.pow_pos (by simp) k
  have hM : ∀ k, ∃ M, ∀ m ≥ M, μ {ω | ε k ^ 2 < X m ω} ≤ ε k := fun k =>
    eventually_atTop.1 ((ENNReal.tendsto_nhds_zero.1 (h (ε k) (hεpos k))) _ (hεpos k))
  choose M hM using hM
  set φ : ℕ → ℕ := fun k => (∑ j ∈ Finset.range (k + 1), M j) + k with hφ
  have hφM : ∀ k, M k ≤ φ k := fun k => by
    simp only [hφ]
    have := Finset.single_le_sum (f := M) (fun j _ => Nat.zero_le _)
      (Finset.self_mem_range_succ k)
    omega
  have hφmono : StrictMono φ := strictMono_nat_of_lt_succ fun k => by
    simp only [hφ, Finset.sum_range_succ (n := k + 1)]
    omega
  refine ⟨φ, hφmono, ?_⟩
  set s : ℕ → Set Ω := fun k => {ω | ε k ^ 2 < X (φ k) ω} with hs
  have hsum : ∑' k, μ (s k) ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum fun k => hM k (φ k) (hφM k))
    simp only [hε, ENNReal.tsum_geometric]
    simp
  filter_upwards [ae_eventually_notMem hsum] with ω hω
  have hlim : Tendsto (fun k => ε k ^ 2) atTop (𝓝 0) := by
    have h0 : Tendsto ε atTop (𝓝 0) :=
      ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
    have h2 := ENNReal.Tendsto.mul h0 (Or.inr ENNReal.zero_ne_top) h0 (Or.inr ENNReal.zero_ne_top)
    simpa [sq] using h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [hω] with k hk
  exact not_lt.1 hk

/-- **Subgoal** (Proposition 5.4): `|⟨A e_i, e_i⟩| ≤ ‖A‖`. -/
theorem norm_coord_apply_le (A : Rd d →L[ℝ] Rd d) (i : Fin d) :
    ‖Rd.coord i (A (Rd.basisVec i))‖ ≤ ‖A‖ := by
  have he : ‖Rd.basisVec (d := d) i‖ = 1 := by simp [Rd.basisVec]
  calc ‖Rd.coord i (A (Rd.basisVec i))‖ ≤ ‖A (Rd.basisVec i)‖ * ‖Rd.basisVec (d := d) i‖ := by
        rw [Real.norm_eq_abs]; exact abs_real_inner_le_norm _ _
    _ ≤ ‖A‖ * ‖Rd.basisVec (d := d) i‖ * ‖Rd.basisVec (d := d) i‖ := by
        gcongr; exact A.le_opNorm _
    _ = ‖A‖ := by rw [he, mul_one, mul_one]

/-- **Subgoal** (Proposition 5.4, second-order terms of the smooth Itô formulas): along a
Brownian path with `[B]_π = t I_d`, the difference of the second-order terms of two `C^2_b`
functions `f, g` is bounded by `d ∫_0^T (|∇²f - H₀| + |∇²g - H₀|)(B(s)) ds`. -/
theorem enorm_matrixIntegral_sub_le (hT : 0 ≤ T) {π : ℕ → Partition T}
    {ω : CanonicalWienerSpace d T}
    (hQV : HasQuadraticVariation π (CanonicalWienerSpace.path ω))
    (hq1 : ∀ i : Fin d, ∀ t ∈ Icc 0 T, Tendsto (fun n => discreteQuadraticVariation (π n)
        (fun s => ⟪CanonicalWienerSpace.path ω s, Rd.basisVec i⟫) t) atTop
        (𝓝 (‖Rd.basisVec (d := d) i‖ ^ 2 * t)))
    (hq2 : ∀ i j : Fin d, ∀ t ∈ Icc 0 T, Tendsto (fun n => discreteQuadraticVariation (π n)
        (fun s => ⟪CanonicalWienerSpace.path ω s, Rd.basisVec i + Rd.basisVec j⟫) t) atTop
        (𝓝 (‖Rd.basisVec (d := d) i + Rd.basisVec j‖ ^ 2 * t)))
    {f g : Rd d → ℝ} (hf : ContDiffBounded 2 f) (hg : ContDiffBounded 2 g)
    (H₀ : Rd d → (Rd d →L[ℝ] Rd d)) :
    ‖hQV.matrixIntegral (fun u i j => Rd.coord i (smoothHessian f
        (CanonicalWienerSpace.path ω u) (Rd.basisVec j))) T -
      hQV.matrixIntegral (fun u i j => Rd.coord i (smoothHessian g
        (CanonicalWienerSpace.path ω u) (Rd.basisVec j))) T‖ₑ ≤
      (d : ℝ≥0∞) * ∫⁻ s in Ioc 0 T,
        (‖smoothHessian f (CanonicalWienerSpace.B s ω) - H₀ (CanonicalWienerSpace.B s ω)‖ₑ +
          ‖smoothHessian g (CanonicalWienerSpace.B s ω) - H₀ (CanonicalWienerSpace.B s ω)‖ₑ) := by
  have hTI : T ∈ Icc 0 T := ⟨hT, le_rfl⟩
  rw [proposition_5_4.matrixIntegral_eq hQV hq1 hq2 _ hTI,
    proposition_5_4.matrixIntegral_eq hQV hq1 hq2 _ hTI]
  have hsm : Measurable fun s => CanonicalWienerSpace.B s ω :=
    (brownianHitting.measurable_B_uncurry (d := d) hT).comp (measurable_id.prodMk measurable_const)
  have hint : ∀ {h : Rd d → ℝ}, ContDiffBounded 2 h → ∀ i : Fin d, IntegrableOn
      (fun u => Rd.coord i (smoothHessian h (CanonicalWienerSpace.path ω u) (Rd.basisVec i)))
      (Ioc 0 T) := by
    intro h hh i
    obtain ⟨hc, C, hC⟩ := theorem_5_1.smoothHessian_continuous_bounded hh
    have hm : Measurable fun u =>
        Rd.coord i (smoothHessian h (CanonicalWienerSpace.path ω u) (Rd.basisVec i)) := by
      have hc' : Continuous fun A : Rd d →L[ℝ] Rd d => Rd.coord i (A (Rd.basisVec i)) := by
        unfold Rd.coord; fun_prop
      exact (hc'.comp hc).measurable.comp hsm
    refine Integrable.mono' (g := fun _ => C) (integrableOn_const measure_Ioc_lt_top.ne)
      hm.aestronglyMeasurable (Eventually.of_forall fun u => ?_)
    exact (norm_coord_apply_le _ i).trans (hC _)
  rw [← Finset.sum_sub_distrib]
  refine (enorm_sum_le _ _).trans ?_
  have hb : ∀ i ∈ (Finset.univ : Finset (Fin d)),
      ‖(∫ u in Ioc 0 T, Rd.coord i (smoothHessian f (CanonicalWienerSpace.path ω u)
          (Rd.basisVec i))) -
        ∫ u in Ioc 0 T, Rd.coord i (smoothHessian g (CanonicalWienerSpace.path ω u)
          (Rd.basisVec i))‖ₑ ≤
      ∫⁻ s in Ioc 0 T,
        (‖smoothHessian f (CanonicalWienerSpace.B s ω) - H₀ (CanonicalWienerSpace.B s ω)‖ₑ +
          ‖smoothHessian g (CanonicalWienerSpace.B s ω) - H₀ (CanonicalWienerSpace.B s ω)‖ₑ) := by
    intro i _
    rw [← integral_sub (hint hf i) (hint hg i)]
    refine (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono fun s => ?_)
    have heq : Rd.coord i (smoothHessian f (CanonicalWienerSpace.path ω s) (Rd.basisVec i)) -
        Rd.coord i (smoothHessian g (CanonicalWienerSpace.path ω s) (Rd.basisVec i)) =
        Rd.coord i ((smoothHessian f (CanonicalWienerSpace.B s ω) -
          smoothHessian g (CanonicalWienerSpace.B s ω)) (Rd.basisVec i)) := by
      simp only [Rd.coord, sub_apply, inner_sub_left]
      rfl
    rw [heq]
    have hle1 : ‖Rd.coord i ((smoothHessian f (CanonicalWienerSpace.B s ω) -
          smoothHessian g (CanonicalWienerSpace.B s ω)) (Rd.basisVec i))‖ₑ ≤
        ‖smoothHessian f (CanonicalWienerSpace.B s ω) -
          smoothHessian g (CanonicalWienerSpace.B s ω)‖ₑ := by
      rw [← ofReal_norm, ← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (norm_coord_apply_le _ i)
    refine hle1.trans ?_
    have h3 : smoothHessian f (CanonicalWienerSpace.B s ω) -
        smoothHessian g (CanonicalWienerSpace.B s ω) =
        (smoothHessian f (CanonicalWienerSpace.B s ω) - H₀ (CanonicalWienerSpace.B s ω)) -
          (smoothHessian g (CanonicalWienerSpace.B s ω) - H₀ (CanonicalWienerSpace.B s ω)) := by
      abel
    rw [h3]
    exact enorm_sub_le
  refine (Finset.sum_le_sum hb).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- **Subgoal** (Proposition 5.4): `|ΔF(z)| = |tr H(z)| ≤ d ‖H(z)‖`. -/
theorem norm_weakLaplacian_le (H : Rd d → (Rd d →L[ℝ] Rd d)) (z : Rd d) :
    ‖weakLaplacian H z‖ ≤ d * ‖H z‖ := by
  unfold weakLaplacian
  refine (norm_sum_le _ _).trans ?_
  refine (Finset.sum_le_sum fun i _ => norm_coord_apply_le (H z) i).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- **Subgoal** (Proposition 5.4, stochastic part, assembly). Under the hypotheses of
Corollary 5.3, off a polar set of starting points, for every finite-valued Borel weak gradient
`G` there is a general local Itô integral `J = ∫ ∇F(B) dB` such that, for every Borel version `H`
of the weak Hessian, almost surely the standard mollifications form an approximating sequence
along `B` and, for all `t ∈ [0, T]`, the pathwise integral of Theorem 5.1 is `J(t)`, the
generalized covariation is `∫_0^t ΔF(B(s)) ds`, and the weak Itô formula holds. -/
theorem stochastic_part (hd : 0 < d) (hT : 0 < T) {p : ℝ} (hp : 1 < p) {π : ℕ → Partition T}
    (hπ : MeshSummable π (min p 2)) {η : Rd d → ℝ} (hη : IsStandardMollifier η)
    {F : Rd d → ℝ} (hFp : MemW 2 (ENNReal.ofReal p) F) (hF1 : MemW 2 1 F) :
    ∃ E : Set (Rd d), IsBrownianPolar d T E ∧ ∀ x ∉ E,
      ∀ G : Rd d → Rd d, IsWeakGradient F G → Measurable G →
        ∃ J : ℝ → CanonicalWienerSpace d T → ℝ,
          IsGeneralLocalItoIntegral x (fun s ω => G (CanonicalWienerSpace.path ω s)) J ∧
          ∀ H : Rd d → (Rd d →L[ℝ] Rd d), IsWeakHessian F H → StronglyMeasurable H →
            ∀ᵐ ω ∂CanonicalWienerSpace.P (T := T) x,
              ∃ S : ApproximatingSequence π (CanonicalWienerSpace.path ω)
                  (preciseRepresentative F) H,
                S.seq = standardMollification η F ∧
                ContinuousOn (fun t => preciseRepresentative F (CanonicalWienerSpace.B t ω))
                  (Icc 0 T) ∧ ∀ t ∈ Icc 0 T,
                  weakPathwiseIntegral S t = J t ω ∧
                  weakCovariation S t =
                    ∫ s in (0 : ℝ)..t, weakLaplacian H (CanonicalWienerSpace.B s ω) ∧
                  preciseRepresentative F (CanonicalWienerSpace.B t ω) -
                      preciseRepresentative F (CanonicalWienerSpace.B 0 ω) =
                    J t ω + 1 / 2 *
                      ∫ s in (0 : ℝ)..t, weakLaplacian H (CanonicalWienerSpace.B s ω) := by
  obtain ⟨Ecov, hEcov, hcov⟩ := proposition_5_4.ae_weakCovariation_eq hd hT hp hπ hη hFp hF1
  obtain ⟨Ec, hEc, hC53⟩ := corollary_5_3 hd hT hp hπ hη hFp hF1
  obtain ⟨H₀, hH₀s, hH₀ae, Gd, hGdm, hGdp, hH₀Gd, hGdle, hGdconv⟩ :=
    exists_hessian_dominator hη hp hFp hF1
  obtain ⟨Gf, hGfm, hGfp, hGfle⟩ := exists_function_dominator hη hp hFp
  obtain ⟨Ed, hEd, hEdfin⟩ := exists_polar_lintegral_timeIntegral_lt_top hT hp.le hGdm hGdp
  obtain ⟨H₁, hH₁⟩ := theorem_5_2.exists_isWeakHessian hF1
  refine ⟨Ecov ∪ Ec ∪ Ed, appendix_B.isBrownianPolar_union
    (appendix_B.isBrownianPolar_union hEcov hEc) hEd, fun x hx G hG hGm => ?_⟩
  have hxcov : x ∉ Ecov := fun h => hx (Or.inl (Or.inl h))
  have hxc : x ∉ Ec := fun h => hx (Or.inl (Or.inr h))
  have hxd : x ∉ Ed := fun h => hx (Or.inr h)
  set P := CanonicalWienerSpace.P (T := T) x with hPdef
  have hP : IsProbabilityMeasure P := CanonicalWienerSpace.isProbabilityMeasure_P x
  have hr : 1 < min p 2 := lt_min hp one_lt_two
  have hsum := hπ.summable_mesh hr (min_le_right _ _)
  have hsum0 : Summable fun n => (π n).mesh := (summable_nat_add_iff 1).1 hsum
  have hmesh := appendix_B.tendsto_mesh_of_meshSummable hπ hr (min_le_right _ _)
  -- the smooth approximants `F_{m+1}` and their Itô integrals `J_m`
  set Fs : ℕ → Rd d → ℝ := fun m => standardMollification η F (m + 1) with hFsdef
  have hFs : ∀ m, ContDiffBounded 2 (Fs m) ∧ MemW 2 1 (Fs m) := fun m =>
    theorem_5_2.mollify_mem hF1 (corollary_5_3.contDiff_scale hη (m + 1))
      (corollary_5_3.hasCompactSupport_scale hη (by omega))
  choose K hK using fun m => proposition_5_3.lipschitz_gradient_of_contDiffBounded (hFs m).1
  choose Js hJs hJsc using fun m =>
    proposition_5_3.exists_isL2ItoIntegral_of_lipschitz (T := T) x (hK m)
  have hfol := proposition_5_3.ae_follmerIntegral_eq (π := π) x (fun m => gradient (Fs m)) Js
    fun m => ae_tendsto_sup_itoRiemannSum_sub_of_summable hT hsum0 x (hK m) (Js m) (hJs m)
      (hJsc m)
  -- almost sure events
  obtain ⟨A, hAm, hA1, hA, -⟩ := hC53 x hxc
  have hAae : ∀ᵐ ω ∂P, ω ∈ A := (prob_compl_eq_zero_iff hAm).2 hA1
  have hq1 := ae_all_iff.2 fun i : Fin d =>
    appendix_B.ae_tendsto_discreteQV_inner hT hsum x (Rd.basisVec i)
  have hq2 := ae_all_iff.2 fun i : Fin d => ae_all_iff.2 fun j : Fin d =>
    appendix_B.ae_tendsto_discreteQV_inner hT hsum x (Rd.basisVec i + Rd.basisVec j)
  have hQVae := appendix_B.ae_hasQuadraticVariation hT hsum x
  have hB0 := brownianHitting.ae_B_zero (d := d) hT.le x
  -- convergence of `F_m(B(t))` along the path
  have hpath : ∀ᵐ ω ∂P, ∀ t ∈ Icc 0 T, Tendsto (fun m => Fs m (CanonicalWienerSpace.B t ω))
      atTop (𝓝 (preciseRepresentative F (CanonicalWienerSpace.B t ω))) := by
    filter_upwards [hAae] with ω hω t ht
    obtain ⟨-, hS⟩ := hA ω hω
    obtain ⟨S, hSseq⟩ := hS H₁ hH₁
    have h := (tendsto_add_atTop_iff_nat 1).2 (S.tendsto_path t ht)
    rw [hSseq] at h
    exact h
  have hTI : T ∈ Icc 0 T := ⟨hT.le, le_rfl⟩
  have h0I : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT.le⟩
  have hBm : ∀ t, Measurable (CanonicalWienerSpace.B (d := d) (T := T) t) :=
    proposition_5_3.measurable_B
  have hBu := brownianHitting.measurable_B_uncurry (d := d) hT.le
  -- the three error terms
  set a : ℕ → CanonicalWienerSpace d T → ℝ≥0∞ := fun m ω =>
    ‖Fs m (CanonicalWienerSpace.B T ω) - preciseRepresentative F (CanonicalWienerSpace.B T ω)‖ₑ
    with ha
  set b : ℕ → ℝ≥0∞ := fun m => ‖Fs m x - preciseRepresentative F x‖ₑ with hb
  set u : ℕ → Rd d → ℝ≥0∞ := fun m z =>
    ‖smoothHessian (standardMollification η F m) z - H₀ z‖ₑ with hu
  set I : ℕ → CanonicalWienerSpace d T → ℝ≥0∞ := fun m ω =>
    ∫⁻ s in Ioc 0 T, u (m + 1) (CanonicalWienerSpace.B s ω) with hI
  have hum : ∀ m, 1 ≤ m → Measurable (u m) := fun m hm =>
    (((theorem_5_1.smoothHessian_continuous_bounded
      (theorem_5_2.mollify_mem hF1 (corollary_5_3.contDiff_scale hη m)
        (corollary_5_3.hasCompactSupport_scale hη hm)).1).1).stronglyMeasurable.sub
      hH₀s).measurable.enorm
  have hIm : ∀ m, Measurable (I m) := fun m => by
    have : Measurable fun q : CanonicalWienerSpace d T × ℝ =>
        u (m + 1) (CanonicalWienerSpace.B q.2 q.1) :=
      (hum (m + 1) (by omega)).comp (hBu.comp (measurable_snd.prodMk measurable_fst))
    exact this.lintegral_prod_right'
  have hprF : AEMeasurable (fun ω => preciseRepresentative F (CanonicalWienerSpace.B T ω)) P := by
    refine aemeasurable_of_tendsto_metrizable_ae' (f := fun m ω => Fs m (CanonicalWienerSpace.B T ω))
      (fun m => ((hFs m).1.1.continuous.measurable.comp (hBm T)).aemeasurable) ?_
    filter_upwards [hpath] with ω hω
    exact hω T hTI
  have ham : ∀ m, AEMeasurable (a m) P := fun m =>
    ((((hFs m).1.1.continuous.measurable.comp (hBm T)).aemeasurable).sub hprF).enorm
  -- `E a_m → 0`
  have hFsle : ∀ m z, ‖Fs m z‖ₑ ≤ Gf z := fun m z => hGfle (m + 1) (by omega) z
  have hlima : Tendsto (fun m => ∫⁻ ω, a m ω ∂P) atTop (𝓝 0) := by
    have hbd : ∀ m, a m ≤ᵐ[P] fun ω => 2 * Gf (CanonicalWienerSpace.B T ω) := by
      intro m
      filter_upwards [hpath] with ω hω
      have hlim := hω T hTI
      have hFb : ‖preciseRepresentative F (CanonicalWienerSpace.B T ω)‖ₑ ≤
          Gf (CanonicalWienerSpace.B T ω) :=
        le_of_tendsto' ((continuous_enorm.tendsto _).comp hlim) fun k => hFsle k _
      calc a m ω ≤ ‖Fs m (CanonicalWienerSpace.B T ω)‖ₑ +
            ‖preciseRepresentative F (CanonicalWienerSpace.B T ω)‖ₑ := enorm_sub_le
        _ ≤ Gf (CanonicalWienerSpace.B T ω) + Gf (CanonicalWienerSpace.B T ω) :=
            add_le_add (hFsle m _) hFb
        _ = 2 * Gf (CanonicalWienerSpace.B T ω) := (two_mul _).symm
    have hfin : ∫⁻ ω, 2 * Gf (CanonicalWienerSpace.B T ω) ∂P ≠ ∞ := by
      have hm' : Measurable fun ω => Gf (CanonicalWienerSpace.B T ω) := hGfm.comp (hBm T)
      rw [lintegral_const_mul _ hm']
      refine ENNReal.mul_ne_top (by simp) (ne_top_of_le_ne_top ?_ (lintegral_B_le hT x hGfm hp.le))
      exact ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top,
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top hGfp⟩
    have hl : ∀ᵐ ω ∂P, Tendsto (fun m => a m ω) atTop (𝓝 0) := by
      filter_upwards [hpath] with ω hω
      have h := ((hω T hTI).sub_const (preciseRepresentative F (CanonicalWienerSpace.B T ω)))
      rw [sub_self] at h
      have h2 := (continuous_enorm.tendsto _).comp h
      rw [enorm_zero] at h2
      exact h2
    simpa using tendsto_lintegral_of_dominated_convergence' _ ham hbd hfin hl
  -- `b_m → 0`
  have hlimb : Tendsto b atTop (𝓝 0) := by
    have : (ae P).NeBot := ae_neBot.2 (IsProbabilityMeasure.ne_zero P)
    obtain ⟨ω, hω0, hωp⟩ := (hB0.and hpath).exists
    have h := (hωp 0 h0I).sub_const (preciseRepresentative F (CanonicalWienerSpace.B 0 ω))
    rw [sub_self, hω0] at h
    have h2 := (continuous_enorm.tendsto _).comp h
    rw [enorm_zero] at h2
    exact h2
  -- `E I_m → 0`
  have hlimI : Tendsto (fun m => ∫⁻ ω, I m ω ∂P) atTop (𝓝 0) := by
    have hfinD := hEdfin x hxd
    have hDm : Measurable fun ω : CanonicalWienerSpace d T =>
        ∫⁻ s in Ioc 0 T, Gd (CanonicalWienerSpace.B s ω) := by
      have : Measurable fun q : CanonicalWienerSpace d T × ℝ =>
          Gd (CanonicalWienerSpace.B q.2 q.1) :=
        hGdm.comp (hBu.comp (measurable_snd.prodMk measurable_fst))
      exact this.lintegral_prod_right'
    set N := {z | ¬ Tendsto (fun m => u m z) atTop (𝓝 0)} with hN
    have hN0 : volume N = 0 := ae_iff.1 hGdconv
    have hl : ∀ᵐ ω ∂P, Tendsto (fun m => I m ω) atTop (𝓝 0) := by
      filter_upwards [ae_lt_top hDm hfinD.ne, corollary_5_3.ae_ae_notMem_of_null hT.le hN0 x]
        with ω hωf hωN
      have h := corollary_5_3.tendsto_setLIntegral_of_dominated hT.le (u := u) hum hGdle ω
        hωf.ne (hωN.mono fun s hs => by
          by_contra h
          exact hs h)
      exact (tendsto_add_atTop_iff_nat 1).2 h
    simpa using tendsto_lintegral_of_dominated_convergence _ hIm
      (fun m => Eventually.of_forall fun ω => lintegral_mono fun s => hGdle (m + 1) (by omega) _)
      hfinD.ne hl
  -- the `L¹`-Cauchy property of `J_m(T)`
  set Y : ℕ → CanonicalWienerSpace d T → ℝ≥0∞ := fun m ω => a m ω + b m + (d : ℝ≥0∞) * I m ω
    with hY
  have hYm : ∀ m, AEMeasurable (Y m) P := fun m =>
    ((ham m).add aemeasurable_const).add ((hIm m).aemeasurable.const_mul _)
  have hlimY : Tendsto (fun m => ∫⁻ ω, Y m ω ∂P) atTop (𝓝 0) := by
    have heq : ∀ m, ∫⁻ ω, Y m ω ∂P = (∫⁻ ω, a m ω ∂P + b m) + (d : ℝ≥0∞) * ∫⁻ ω, I m ω ∂P :=
      fun m => by
        simp only [hY]
        rw [lintegral_add_right' _ ((hIm m).aemeasurable.const_mul _),
          lintegral_add_right' _ aemeasurable_const, lintegral_const, measure_univ, mul_one,
          lintegral_const_mul _ (hIm m)]
    simp_rw [heq]
    have h := (hlima.add hlimb).add (ENNReal.Tendsto.const_mul hlimI (Or.inr (ENNReal.natCast_ne_top d)))
    simpa using h
  have hcau := lintegral_cauchy_of_le (X := fun m => Js m T) hYm (fun m k => by
    filter_upwards [hfol, hq1, hq2, hQVae, hB0] with ω hfolω hq1ω hq2ω hQVω hB0ω
    obtain ⟨hQV, -⟩ := hQVω
    have hosc := pathOscillation.vanishes_of_mesh (appendix_B.continuousOn_path ω) hmesh
    have hito : ∀ n, Js n T ω = Fs n (CanonicalWienerSpace.B T ω) - Fs n x -
        1 / 2 * hQV.matrixIntegral (fun u i j => Rd.coord i (smoothHessian (Fs n)
          (CanonicalWienerSpace.path ω u) (Rd.basisVec j))) T := fun n => by
      have h := (follmer_ito_formula (appendix_B.continuousOn_path ω) hQV hosc (hFs n).1).2
      rw [hfolω n T hTI] at h
      have h0 : CanonicalWienerSpace.path ω 0 = x := hB0ω
      rw [h0] at h
      have hT' : CanonicalWienerSpace.path ω T = CanonicalWienerSpace.B T ω := rfl
      rw [hT'] at h
      linarith
    have hmi := enorm_matrixIntegral_sub_le hT.le hQV hq1ω hq2ω (hFs m).1 (hFs k).1 H₀
    rw [hito m, hito k]
    set Mm := hQV.matrixIntegral (fun u i j => Rd.coord i (smoothHessian (Fs m)
          (CanonicalWienerSpace.path ω u) (Rd.basisVec j))) T
    set Mk := hQV.matrixIntegral (fun u i j => Rd.coord i (smoothHessian (Fs k)
          (CanonicalWienerSpace.path ω u) (Rd.basisVec j))) T
    set pT := preciseRepresentative F (CanonicalWienerSpace.B T ω)
    set px := preciseRepresentative F x
    have hsplit : Fs m (CanonicalWienerSpace.B T ω) - Fs m x - 1 / 2 * Mm -
        (Fs k (CanonicalWienerSpace.B T ω) - Fs k x - 1 / 2 * Mk) =
        (Fs m (CanonicalWienerSpace.B T ω) - pT) - (Fs k (CanonicalWienerSpace.B T ω) - pT) -
          ((Fs m x - px) - (Fs k x - px)) - (1 / 2 : ℝ) * (Mm - Mk) := by ring
    rw [hsplit]
    have hhalf : ‖(1 / 2 : ℝ) * (Mm - Mk)‖ₑ ≤ ‖Mm - Mk‖ₑ := by
      rw [enorm_mul]
      refine mul_le_of_le_one_left zero_le ?_
      rw [← ofReal_norm]; simp
    have hIsplit : ∫⁻ s in Ioc 0 T,
        (‖smoothHessian (Fs m) (CanonicalWienerSpace.B s ω) - H₀ (CanonicalWienerSpace.B s ω)‖ₑ +
          ‖smoothHessian (Fs k) (CanonicalWienerSpace.B s ω) - H₀ (CanonicalWienerSpace.B s ω)‖ₑ)
        = I m ω + I k ω := by
      have hmm : Measurable fun s => ‖smoothHessian (Fs m) (CanonicalWienerSpace.B s ω) -
          H₀ (CanonicalWienerSpace.B s ω)‖ₑ :=
        (hum (m + 1) (by omega)).comp (hBu.comp (measurable_id.prodMk measurable_const))
      rw [lintegral_add_left hmm]
    calc ‖(Fs m (CanonicalWienerSpace.B T ω) - pT) - (Fs k (CanonicalWienerSpace.B T ω) - pT) -
          ((Fs m x - px) - (Fs k x - px)) - (1 / 2 : ℝ) * (Mm - Mk)‖ₑ
        ≤ (a m ω + a k ω) + (b m + b k) + ‖Mm - Mk‖ₑ := by
          refine enorm_sub_le.trans (add_le_add (enorm_sub_le.trans
            (add_le_add enorm_sub_le enorm_sub_le)) hhalf)
      _ ≤ (a m ω + a k ω) + (b m + b k) + (d : ℝ≥0∞) * (I m ω + I k ω) := by
          gcongr
          rw [← hIsplit]
          exact hmi
      _ = Y m ω + Y k ω := by simp only [hY]; ring) hlimY
  -- the limit
  have hθ := proposition_5_3.isProgressive_comp_path_of_measurable (T := T) hGm
  obtain ⟨J, hJgen, hunif⟩ := itoLimit.exists_isGeneralLocalItoIntegral_limit x hT.le hθ hJs
    hJsc hcau (ae_ae_tendsto_gradient hT.le hη hG x)
  obtain ⟨φ, hφ, hsub⟩ := exists_subseq_ae_tendsto_zero hunif
  have hDm : Measurable fun ω : CanonicalWienerSpace d T =>
      ∫⁻ s in Ioc 0 T, Gd (CanonicalWienerSpace.B s ω) := by
    have : Measurable fun q : CanonicalWienerSpace d T × ℝ =>
        Gd (CanonicalWienerSpace.B q.2 q.1) :=
      hGdm.comp (hBu.comp (measurable_snd.prodMk measurable_fst))
    exact this.lintegral_prod_right'
  refine ⟨J, hJgen, fun H hH hHs => ?_⟩
  set N' := {z | H z ≠ H₀ z} with hN'
  have hN'0 : volume N' = 0 := ae_iff.1 (hH₀ae H hH)
  have hJc := hJgen.2.2.choose_spec.2.2.1
  filter_upwards [hcov x hxcov H hH hHs, hfol, hsub, hQVae, ae_lt_top hDm (hEdfin x hxd).ne,
    corollary_5_3.ae_ae_notMem_of_null hT.le hN'0 x, hJc]
    with ω hSω hfolω hsubω hQVω hDω hN'ω hJcω
  obtain ⟨S, hSseq, hScov⟩ := hSω
  obtain ⟨hQV, -⟩ := hQVω
  have hosc := pathOscillation.vanishes_of_mesh (appendix_B.continuousOn_path ω) hmesh
  have hsup := proposition_5_3.tendsto_iSup_of_tendsto_iSup_sq
    (f := fun k t => Js (φ k) t ω - J t ω) (S := Icc 0 T) hsubω
  -- integrability of `ΔF(B(·))` on `[0, T]`
  have hsm : Measurable fun s => CanonicalWienerSpace.B s ω :=
    hBu.comp (measurable_id.prodMk measurable_const)
  have hlapint : IntegrableOn (fun s => weakLaplacian H (CanonicalWienerSpace.B s ω)) (Ioc 0 T) := by
    have hlm : Measurable fun z => weakLaplacian H z := by
      unfold weakLaplacian
      refine Finset.measurable_sum _ fun i _ => ?_
      have hc : Continuous fun A : Rd d →L[ℝ] Rd d => Rd.coord i (A (Rd.basisVec i)) := by
        unfold Rd.coord; fun_prop
      exact hc.measurable.comp hHs.measurable
    refine ⟨(hlm.comp hsm).aestronglyMeasurable, ?_⟩
    show ∫⁻ s in Ioc 0 T, ‖weakLaplacian H (CanonicalWienerSpace.B s ω)‖ₑ < ∞
    calc ∫⁻ s in Ioc 0 T, ‖weakLaplacian H (CanonicalWienerSpace.B s ω)‖ₑ
        ≤ ∫⁻ s in Ioc 0 T, (d : ℝ≥0∞) * Gd (CanonicalWienerSpace.B s ω) := by
          refine lintegral_mono_ae (hN'ω.mono fun s hs => ?_)
          have hHH : H (CanonicalWienerSpace.B s ω) = H₀ (CanonicalWienerSpace.B s ω) := by
            by_contra h; exact hs h
          rw [← ofReal_norm]
          calc ENNReal.ofReal ‖weakLaplacian H (CanonicalWienerSpace.B s ω)‖
              ≤ ENNReal.ofReal (d * ‖H (CanonicalWienerSpace.B s ω)‖) :=
                ENNReal.ofReal_le_ofReal (norm_weakLaplacian_le H _)
            _ = (d : ℝ≥0∞) * ‖H₀ (CanonicalWienerSpace.B s ω)‖ₑ := by
                rw [ENNReal.ofReal_mul (Nat.cast_nonneg d), ofReal_norm, hHH]; simp
            _ ≤ _ := by gcongr; exact hH₀Gd _
      _ = (d : ℝ≥0∞) * ∫⁻ s in Ioc 0 T, Gd (CanonicalWienerSpace.B s ω) :=
          lintegral_const_mul _ (hGdm.comp hsm)
      _ < ∞ := ENNReal.mul_lt_top (by simp) hDω
  have hprim : ContinuousOn
      (fun t => ∫ s in (0 : ℝ)..t, weakLaplacian H (CanonicalWienerSpace.B s ω)) (Icc 0 T) := by
    have h := intervalIntegral.continuousOn_primitive_interval (μ := volume) (a := 0) (b := T)
      (f := fun s => weakLaplacian H (CanonicalWienerSpace.B s ω))
      (by rw [uIcc_of_le hT.le, integrableOn_Icc_iff_integrableOn_Ioc]; exact hlapint)
    rwa [uIcc_of_le hT.le] at h
  -- the identification, for each `t`
  have key : ∀ t ∈ Icc 0 T, weakPathwiseIntegral S t = J t ω ∧
      weakCovariation S t = ∫ s in (0 : ℝ)..t, weakLaplacian H (CanonicalWienerSpace.B s ω) ∧
      preciseRepresentative F (CanonicalWienerSpace.B t ω) -
          preciseRepresentative F (CanonicalWienerSpace.B 0 ω) =
        J t ω + 1 / 2 * ∫ s in (0 : ℝ)..t, weakLaplacian H (CanonicalWienerSpace.B s ω) := by
    intro t ht
    have hI := theorem_5_1.tendsto_integral (appendix_B.continuousOn_path ω) hQV hosc hH S ht
    have hJt : Tendsto (fun k => Js (φ k) t ω) atTop (𝓝 (J t ω)) := by
      rw [tendsto_iff_edist_tendsto_0]
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsup (fun _ => zero_le)
        fun k => ?_
      rw [edist_eq_enorm_sub]
      exact le_iSup₂ (f := fun t (_ : t ∈ Icc 0 T) => ‖Js (φ k) t ω - J t ω‖ₑ) t ht
    have hφ1 : Tendsto (fun k => φ k + 1) atTop atTop :=
      tendsto_atTop_mono (fun k => Nat.le_succ _) hφ.tendsto_atTop
    have hI' := hI.comp hφ1
    have heq : (fun m => follmerIntegral π (gradient (S.seq m)) (CanonicalWienerSpace.path ω) t) ∘
        (fun k => φ k + 1) = fun k => Js (φ k) t ω := by
      funext k
      simp only [Function.comp_apply, hSseq]
      exact hfolω (φ k) t ht
    rw [heq] at hI'
    have hJeq := tendsto_nhds_unique hI' hJt
    have hwp : weakPathwiseIntegral S t = J t ω := by
      unfold weakPathwiseIntegral
      rw [hI.limUnder_eq]
      exact hJeq
    have hc := hScov t ht
    refine ⟨hwp, hc, ?_⟩
    have h1 : CanonicalWienerSpace.path ω t = CanonicalWienerSpace.B t ω := rfl
    have h2 : CanonicalWienerSpace.path ω 0 = CanonicalWienerSpace.B 0 ω := rfl
    rw [h1, h2] at hJeq
    rw [← hc]
    linarith
  refine ⟨S, hSseq, ?_, key⟩
  have hcont : ContinuousOn (fun t => preciseRepresentative F (CanonicalWienerSpace.B 0 ω) +
      (J t ω + 1 / 2 * ∫ s in (0 : ℝ)..t, weakLaplacian H (CanonicalWienerSpace.B s ω)))
      (Icc 0 T) :=
    continuousOn_const.add (hJcω.add (continuousOn_const.mul hprim))
  refine hcont.congr fun t ht => ?_
  have := (key t ht).2.2
  linarith

end proposition_5_4

end WeakPathwiseIto

