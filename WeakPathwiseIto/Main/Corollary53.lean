/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache-2.0 license as described in file LICENSE.
-/
module

public import Mathlib
public import WeakPathwiseIto.Main.Corollary53Steps
public import WeakPathwiseIto.Main.Corollary53Mollify
public import WeakPathwiseIto.Main.Theorem52Steps
public import WeakPathwiseIto.Main.Theorem52PathSteps
public import WeakPathwiseIto.Main.Theorem51Steps
public import WeakPathwiseIto.Main.Theorem51Trace
public import WeakPathwiseIto.Sobolev.Theorem21Second
public import WeakPathwiseIto.Sobolev.HardyLittlewood

/-!
# Corollary 5.3 (v3): Sobolev trace along Brownian paths

arXiv:2608.07365v3, Section 5.2, Corollary 5.3 (eqs. (21) and (22)).

Proof as in the paper: the non-Lebesgue points of `F ∈ W^{2,p}` form a polar set; for the full
sequence of standard mollifications, `u_m = |∇²F_m - ∇²F|` satisfies eq. (18) of Theorem 5.2
(eq. (21)), `u_m → 0` a.e. (Lebesgue differentiation), `u_m ≤ C M|∇²F| + |∇²F| =: G ∈ L^p`
(maximal inequality), Lemma A.1 for `G^p` gives `∫_0^T G(B) < ∞` off a polar set, Brownian motion
spends zero time in the Lebesgue-null set where `u_m ↛ 0`, and dominated convergence.
Eq. (22) follows from `μ_B^T = d ∫_0^T δ_{B(s)} ds` (since `[B]_π = t I_d`).
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal RealInnerProductSpace

namespace WeakPathwiseIto

variable {d : ℕ} {T : ℝ}

/-- **Corollary 5.3** (Sobolev trace along Brownian paths). Let `π` satisfy eq. (16) and let
`F ∈ W^{2,p}(ℝ^d) ∩ W^{2,1}(ℝ^d)`, `1 < p < ∞`. Then there exists a polar set `E_F` such that for
every `x ∉ E_F`, `F ∈ W^2_{B,π}` almost surely under `ℙ_x`. More precisely, for every `x ∉ E_F`
there exists `A_x ∈ 𝓑(Ω)` with `ℙ_x(A_x) = 1` such that the sequence of standard mollifications
`F_m = η_m * F` satisfies (8) on `A_x` (for every version `∇²F` of the weak Hessian), with `F`
evaluated using its precise representative (3). We have
`𝒯_{B,π}(∇²F) = ∇²F` in `L^1(μ_B^T)` (22) on `A_x`, where any finite-valued Borel representative
of the weak Hessian may be used on the right-hand side (for each fixed representative, on
`A_x` up to a `ℙ_x`-null set): `∇²F` is `μ_B^T`-integrable, `∇²F_m → ∇²F` in `L^1(μ_B^T)`, and so
every `L^1(μ_B^T)`-limit of `∇²F_m` (in particular the trace of Theorem 5.1) equals `∇²F`
`μ_B^T`-a.e. -/
theorem corollary_5_3 (hd : 0 < d) (hT : 0 < T) {p : ℝ} (hp : 1 < p) {π : ℕ → Partition T}
    (hπ : MeshSummable π (min p 2)) {η : Rd d → ℝ} (hη : IsStandardMollifier η)
    {F : Rd d → ℝ} (hFp : MemW 2 (ENNReal.ofReal p) F) (hF1 : MemW 2 1 F) :
    ∃ E : Set (Rd d), IsBrownianPolar d T E ∧ ∀ x ∉ E,
      ∃ A : Set (CanonicalWienerSpace d T), MeasurableSet A ∧
        CanonicalWienerSpace.P (T := T) x A = 1 ∧
        (∀ ω ∈ A, F ∈ PathwiseSobolevSpace π (CanonicalWienerSpace.path ω) ∧
          ∀ H : Rd d → (Rd d →L[ℝ] Rd d), IsWeakHessian F H →
            ∃ S : ApproximatingSequence π (CanonicalWienerSpace.path ω)
              (preciseRepresentative F) H, S.seq = standardMollification η F) ∧
        ∀ H : Rd d → (Rd d →L[ℝ] Rd d), IsWeakHessian F H → StronglyMeasurable H →
          ∀ᵐ ω ∂CanonicalWienerSpace.P (T := T) x, ω ∈ A →
            ∀ hQV : HasQuadraticVariation π (CanonicalWienerSpace.path ω),
              Integrable H (weightedOccupationMeasure hQV) ∧
              Tendsto (fun m => ∫⁻ z, ‖smoothHessian (standardMollification η F m) z - H z‖ₑ
                ∂weightedOccupationMeasure hQV) atTop (𝓝 0) ∧
              ∀ Tr : Rd d → (Rd d →L[ℝ] Rd d),
                AEStronglyMeasurable Tr (weightedOccupationMeasure hQV) →
                Tendsto (fun m => ∫⁻ z, ‖smoothHessian (standardMollification η F m) z - Tr z‖ₑ
                  ∂weightedOccupationMeasure hQV) atTop (𝓝 0) →
                Tr =ᵐ[weightedOccupationMeasure hQV] H := by
  -- the mollifier bound and the Hessian
  obtain ⟨C, hC⟩ := corollary_5_3.exists_bound hη
  set c : ℝ≥0∞ := ENNReal.ofReal C * volume (Metric.ball (0 : Rd d) 1) with hc
  have hcne : c ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_ball_lt_top.ne
  obtain ⟨H₁, hH₁⟩ := corollary_5_3.exists_isWeakHessian hF1
  obtain ⟨G₁, hG₁⟩ := corollary_5_3.exists_isWeakGradient (k := 2) (by norm_num) hF1
  have hH₁m : AEStronglyMeasurable H₁ volume := (theorem_5_1.isWeakHessian_ae hH₁ hH₁).1
  set H₀ := hH₁m.mk H₁ with hH₀
  have hH₀s : StronglyMeasurable H₀ := hH₁m.stronglyMeasurable_mk
  have hH₀e : H₁ =ᵐ[volume] H₀ := hH₁m.ae_eq_mk
  have hH₀i : Integrable H₀ := (theorem_2_1_second.integrable_hessian hF1 hH₁).congr hH₀e
  have hH₀p : MemLp H₀ (ENNReal.ofReal p) :=
    (corollary_5_3.memLp_of_isWeakHessian hFp hH₁).ae_eq hH₀e
  set Fm : ℕ → Rd d → ℝ := standardMollification η F with hFm
  have hmem : ∀ m, 1 ≤ m → ContDiffBounded 2 (Fm m) ∧ MemW 2 1 (Fm m) := fun m hm =>
    corollary_5_3.mollify_mem hF1 (corollary_5_3.contDiff_scale hη m)
      (corollary_5_3.hasCompactSupport_scale hη hm)
  have hhess : ∀ m, 1 ≤ m → ∀ z,
      smoothHessian (Fm m) z = ∫ y, mollifierScale η m (z - y) • H₀ y := by
    intro m hm z
    have h := corollary_5_3.smoothHessian_convolution hG₁ hH₁ (corollary_5_3.contDiff_scale hη m)
      (corollary_5_3.hasCompactSupport_scale hη hm) z
    refine h.trans (integral_congr_ae ?_)
    filter_upwards [hH₀e] with y hy
    rw [hy]
  have hcontH : ∀ m, 1 ≤ m → Continuous (smoothHessian (Fm m)) := fun m hm =>
    (theorem_5_1.smoothHessian_continuous_bounded (hmem m hm).1).1
  -- the Hessian errors u_m and the dominating function G
  set u : ℕ → Rd d → ℝ≥0∞ := fun m z => ‖smoothHessian (Fm m) z - H₀ z‖ₑ with hu
  set ur : ℕ → Rd d → ℝ := fun m z => ‖smoothHessian (Fm m) z - H₀ z‖ with hur
  set M : Rd d → ℝ≥0∞ := localMaximalFunction.full (fun z => ‖H₀ z‖) with hM
  set G : Rd d → ℝ≥0∞ := fun z => c * M z + ‖H₀ z‖ₑ with hG
  have hMeq : ∀ z, localMaximalFunction.full H₀ z = M z := fun z => by
    simp only [hM, localMaximalFunction.full, localMaximalFunction, enorm_norm]
  have hle : ∀ m, 1 ≤ m → ∀ z, u m z ≤ G z := fun m hm z => by
    simp only [hu, hG, hhess m hm z]
    rw [← hMeq]
    exact corollary_5_3.enorm_conv_sub_le hη hC hm H₀ z
  have hum : ∀ m, 1 ≤ m → Measurable (u m) := fun m hm =>
    ((hcontH m hm).stronglyMeasurable.sub hH₀s).measurable.enorm
  have hurm : ∀ m, 1 ≤ m → Measurable (ur m) := fun m hm =>
    ((hcontH m hm).stronglyMeasurable.sub hH₀s).measurable.norm
  have : CompleteSpace (Rd d →L[ℝ] Rd d) := FiniteDimensional.complete ℝ _
  have hconv : ∀ᵐ z, Tendsto (fun m => u m z) atTop (𝓝 0) := by
    filter_upwards [corollary_5_3.ae_tendsto_conv_sub hη hH₀i.locallyIntegrable] with z hz
    refine Tendsto.congr' ?_ hz
    filter_upwards [eventually_ge_atTop 1] with m hm
    show _ = ‖smoothHessian (Fm m) z - H₀ z‖ₑ
    rw [hhess m hm z]
  set N := {z | ¬ Tendsto (fun m => u m z) atTop (𝓝 0)} with hNdef
  have hN : volume N = 0 := ae_iff.1 hconv
  have hMm : Measurable M := localMaximalFunction.measurable_full _
  have hGm : Measurable G := (hMm.const_mul c).add hH₀s.measurable.enorm
  have hHp : ∫⁻ z, ‖H₀ z‖ₑ ^ p ≠ ∞ := by
    have h := appendix_B.lintegral_enorm_rpow_ne_top (by linarith) hH₀p.norm
    simpa [enorm_norm] using h
  have hMp : ∫⁻ z, M z ^ p ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ (hardyLittlewood.lintegral_rpow_le_full hH₀s.measurable.norm hp)
    have hK : ENNReal.ofReal p * (2 * (2 ^ d) ^ 2) * (2 ^ (p - 1) / ENNReal.ofReal (p - 1)) ≠ ∞ :=
      ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (ENNReal.mul_ne_top (by simp) (ENNReal.pow_ne_top (ENNReal.pow_ne_top (by simp)))))
        (ENNReal.div_ne_top (ENNReal.rpow_ne_top_of_nonneg (by linarith) (by simp))
          (ENNReal.ofReal_pos.2 (by linarith)).ne')
    exact ENNReal.mul_ne_top hK (by simpa [enorm_norm] using hHp)
  have hGp : ∫⁻ z, G z ^ p ≠ ∞ := by
    have hb : ∀ z, G z ^ p ≤ 2 ^ (p - 1) * ((c * M z) ^ p + ‖H₀ z‖ₑ ^ p) := fun z =>
      ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ hp.le
    refine ne_top_of_le_ne_top ?_ (lintegral_mono hb)
    rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (by linarith) (by simp)),
      lintegral_add_right _ (hH₀s.measurable.enorm.pow_const p)]
    refine ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by linarith) (by simp))
      (ENNReal.add_ne_top.2 ⟨?_, hHp⟩)
    simp_rw [ENNReal.mul_rpow_of_nonneg _ _ (by linarith : (0 : ℝ) ≤ p)]
    rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (by linarith) hcne)]
    exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by linarith) hcne) hMp
  have hurp : ∀ m, 1 ≤ m → MemLp (ur m) (ENNReal.ofReal p) := fun m hm => by
    show eLpNorm (ur m) (ENNReal.ofReal p) volume < ∞
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.2 (by linarith)).ne'
      ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (by linarith)]
    refine ENNReal.rpow_lt_top_of_nonneg (div_nonneg zero_le_one (by linarith))
      (ne_top_of_le_ne_top hGp (lintegral_mono fun z => ?_))
    simp only [hur, enorm_norm]
    exact ENNReal.rpow_le_rpow (hle m hm z) (by linarith)
    exact (hurm m hm).aestronglyMeasurable
  -- the polar sets
  have hE1 : IsBrownianPolar d T {x | ¬ IsLebesguePoint F x} := by
    have h29 := theorem_2_9.proof d 2 hp hFp
    rw [Nat.cast_ofNat] at h29
    exact (IsBrownianPolar.iff_isNull hT _).2 (besselCapacity.IsNull.one_two_of_two_p hp h29)
  obtain ⟨E2, hE2, hG2⟩ := appendix_B.exists_polar_ae_setLIntegral_lt_top hT hp.le hGm hGp
  choose E3 hE3 h3 using fun k : ℕ => theorem_5_2 hd hT hp hπ (h := ur (k + 1))
    (hurm _ (by omega)) (fun R => (hurp _ (by omega)).indicator Metric.isClosed_closedBall.measurableSet.nullMeasurableSet)
  refine ⟨{x | ¬ IsLebesguePoint F x} ∪ E2 ∪ ⋃ k, E3 k,
    appendix_B.isBrownianPolar_union (appendix_B.isBrownianPolar_union hE1 hE2)
      (IsBrownianPolar.iUnion hE3), fun x hx => ?_⟩
  have hx1 : x ∉ {x | ¬ IsLebesguePoint F x} := fun h => hx (Or.inl (Or.inl h))
  have hx2 : x ∉ E2 := fun h => hx (Or.inl (Or.inr h))
  have hx3 : ∀ k, x ∉ E3 k := fun k h => hx (Or.inr (mem_iUnion.2 ⟨k, h⟩))
  have := CanonicalWienerSpace.isProbabilityMeasure_P (d := d) (T := T) x
  have hFloc : LocallyIntegrable F := (memLp_one_iff_integrable.1 hF1.1).locallyIntegrable
  have hBm : ∀ ω : CanonicalWienerSpace d T, Measurable fun s => CanonicalWienerSpace.B s ω :=
    fun ω => (brownianHitting.measurable_B_uncurry (d := d) hT.le).comp
      (measurable_id.prodMk measurable_const)
  -- the event A_x
  have hmain : ∀ᵐ ω ∂CanonicalWienerSpace.P (T := T) x,
      (∀ t ∈ Icc 0 T, IsLebesguePoint F (CanonicalWienerSpace.path ω t)) ∧
      (∫⁻ s in Ioc 0 T, G (CanonicalWienerSpace.B s ω) < ∞) ∧
      (∀ᵐ s ∂(volume.restrict (Ioc 0 T)), CanonicalWienerSpace.B s ω ∉ N) ∧
      (∀ k : ℕ, occupationSeminorm π (CanonicalWienerSpace.path ω) (ur (k + 1)) =
        ENNReal.ofReal (d * ∫ s in (0 : ℝ)..T, |ur (k + 1) (CanonicalWienerSpace.B s ω)|)) := by
    have hk := ae_all_iff.2 fun k => h3 k x (hx3 k)
    filter_upwards [corollary_5_3.ae_path_zero hT.le x, corollary_5_3.ae_forall_path_not_mem hE1 x,
      hG2 x hx2, corollary_5_3.ae_ae_notMem_of_null hT.le hN x, hk] with ω h0 hpos hGfin hNs hk'
    refine ⟨fun t ht => ?_, hGfin, hNs, fun k => (hk' k).2.1.2⟩
    rcases ht.1.eq_or_lt with h | h
    · rw [← h, h0]
      by_contra hc
      exact hx1 hc
    · by_contra hc
      exact hpos t ⟨h, ht.2⟩ hc
  obtain ⟨A, hAm, hA1, hA⟩ := corollary_5_3.exists_measurableSet_of_ae hmain
  -- along each path of A_x: d ∫_0^T u_m(B) → 0, and it is the seminorm of u_m
  have hsemi : ∀ ω ∈ A, Tendsto (fun m => ENNReal.ofReal d *
      ∫⁻ s in Ioc 0 T, u m (CanonicalWienerSpace.B s ω)) atTop (𝓝 0) := fun ω hω => by
    obtain ⟨-, hGf, hNs, -⟩ := hA ω hω
    have h := corollary_5_3.tendsto_setLIntegral_of_dominated hT.le hum hle ω hGf.ne
      (hNs.mono fun s hs => by
        by_contra hc
        exact hs hc)
    have h' := ENNReal.Tendsto.const_mul h (Or.inr (ENNReal.ofReal_ne_top (r := (d : ℝ))))
    rwa [mul_zero] at h'
  have hsemi_eq : ∀ ω ∈ A, ∀ k : ℕ, occupationSeminorm π (CanonicalWienerSpace.path ω)
      (ur (k + 1)) = ENNReal.ofReal d * ∫⁻ s in Ioc 0 T, u (k + 1) (CanonicalWienerSpace.B s ω) :=
    fun ω hω k => by
      obtain ⟨-, hGf, -, hk⟩ := hA ω hω
      have heqint : ∫⁻ s in Ioc 0 T, ENNReal.ofReal |ur (k + 1) (CanonicalWienerSpace.B s ω)| =
          ∫⁻ s in Ioc 0 T, u (k + 1) (CanonicalWienerSpace.B s ω) :=
        lintegral_congr fun s => by simp only [hur, hu, abs_norm, ofReal_norm]
      have hfin : ∫⁻ s in Ioc 0 T, ENNReal.ofReal |ur (k + 1) (CanonicalWienerSpace.B s ω)| ≠ ∞ := by
        rw [heqint]
        exact ne_top_of_le_ne_top hGf.ne (lintegral_mono fun s => hle _ (by omega) _)
      have hmeas : AEStronglyMeasurable (fun s => |ur (k + 1) (CanonicalWienerSpace.B s ω)|)
          (volume.restrict (Ioc 0 T)) :=
        (continuous_abs.measurable.comp ((hurm _ (by omega)).comp (hBm ω))).aestronglyMeasurable
      rw [hk k, intervalIntegral.integral_of_le hT.le, integral_eq_lintegral_of_nonneg_ae
        (Eventually.of_forall fun s => abs_nonneg _) hmeas,
        ENNReal.ofReal_mul (Nat.cast_nonneg d), ENNReal.ofReal_toReal hfin, heqint]
  have hocc : ∀ ω' : CanonicalWienerSpace d T, ∀ H : Rd d → (Rd d →L[ℝ] Rd d), H =ᵐ[volume] H₀ →
      ∀ m, occupationSeminorm π (CanonicalWienerSpace.path ω') (fun z => smoothHessian (Fm m) z - H z) =
        occupationSeminorm π (CanonicalWienerSpace.path ω') (ur m) := by
    intro ω' H hHe m
    unfold occupationSeminorm
    congr 1
    funext n
    refine lintegral_congr_ae ?_
    filter_upwards [hHe] with z hz
    simp only [hz, hur, enorm_norm]
  refine ⟨A, hAm, hA1, fun ω hω => ?_, ?_⟩
  · obtain ⟨hLeb, -, -, -⟩ := hA ω hω
    have hpath : ∀ t ∈ Icc 0 T, Tendsto (fun m => Fm m (CanonicalWienerSpace.path ω t)) atTop
        (𝓝 (preciseRepresentative F (CanonicalWienerSpace.path ω t))) := fun t ht => by
      have h : Tendsto (fun n => Fm (n + 1) (CanonicalWienerSpace.path ω t)) atTop
          (𝓝 (preciseRepresentative F (CanonicalWienerSpace.path ω t))) :=
        corollary_5_3.tendsto_mollify_of_isLebesguePoint hFloc
          (ψ := fun n => mollifierScale η (n + 1)) (fun n z => corollary_5_3.nonneg_scale hη _ z)
          (fun n => corollary_5_3.integral_scale hη (by omega))
          (fun n => by
            have h' := corollary_5_3.support_scale hη (m := n + 1) (by omega)
            push_cast at h'
            exact h')
          ⟨C, fun n z => by
            have h' := corollary_5_3.scale_le hC (n + 1) z
            push_cast at h'
            exact h'⟩ (hLeb t ht)
      exact (tendsto_add_atTop_iff_nat 1).1 h
    have hseq : ∀ H : Rd d → (Rd d →L[ℝ] Rd d), IsWeakHessian F H →
        Tendsto (fun m => occupationSeminorm π (CanonicalWienerSpace.path ω)
          (fun z => smoothHessian (Fm m) z - H z)) atTop (𝓝 0) := by
      intro H hH
      have hHe : H =ᵐ[volume] H₀ := (theorem_5_1.isWeakHessian_ae hH hH₁).2.trans hH₀e
      rw [← tendsto_add_atTop_iff_nat 1]
      refine ((tendsto_add_atTop_iff_nat 1).2 (hsemi ω hω)).congr fun k => ?_
      rw [hocc ω H hHe, hsemi_eq ω hω k]
    exact ⟨⟨hF1, fun t ht => preciseRepresentative.Exists.of_isLebesguePoint hFloc (hLeb t ht),
      H₁, hH₁, ⟨⟨Fm, fun m hm => (hmem m hm).1, fun m hm => (hmem m hm).2, hpath, hseq H₁ hH₁⟩⟩⟩,
      fun H hH => ⟨⟨Fm, fun m hm => (hmem m hm).1, fun m hm => (hmem m hm).2, hpath, hseq H hH⟩,
        rfl⟩⟩
  · intro H hH hHs
    have hHe : H =ᵐ[volume] H₀ := (theorem_5_1.isWeakHessian_ae hH hH₁).2.trans hH₀e
    have hNH : volume {z | ¬ H z = H₀ z} = 0 := ae_iff.1 hHe
    have hq := ae_all_iff.2 fun i : Fin d => appendix_B.ae_tendsto_discreteQV_inner hT
      (hπ.summable_mesh (lt_min hp one_lt_two) (min_le_right _ _)) x (Rd.basisVec i)
    filter_upwards [hq, corollary_5_3.ae_ae_notMem_of_null hT.le hNH x] with ω hqω hNH' hωA hQV
    obtain ⟨-, hGf, -, -⟩ := hA ω hωA
    have hHB : ∀ᵐ s ∂(volume.restrict (Ioc 0 T)),
        H (CanonicalWienerSpace.B s ω) = H₀ (CanonicalWienerSpace.B s ω) :=
      hNH'.mono fun s hs => by
        by_contra h
        exact hs h
    have hEq : ∀ m, 1 ≤ m → ∫⁻ z, ‖smoothHessian (Fm m) z - H z‖ₑ ∂weightedOccupationMeasure hQV =
        ENNReal.ofReal d * ∫⁻ s in Ioc 0 T, u m (CanonicalWienerSpace.B s ω) := fun m hm => by
      have hfm : Measurable fun z => ‖smoothHessian (Fm m) z - H z‖ₑ :=
        ((hcontH m hm).stronglyMeasurable.sub hHs).measurable.enorm
      rw [corollary_5_3.lintegral_weightedOccupationMeasure hT.le hQV hqω hfm]
      congr 1
      refine lintegral_congr_ae ?_
      filter_upwards [hHB] with s hs
      simp only [hu, hs]
    have hlim : Tendsto (fun m => ∫⁻ z, ‖smoothHessian (Fm m) z - H z‖ₑ
        ∂weightedOccupationMeasure hQV) atTop (𝓝 0) := by
      refine Tendsto.congr' ?_ (hsemi ω hωA)
      filter_upwards [eventually_ge_atTop 1] with m hm
      exact (hEq m hm).symm
    have hint : Integrable H (weightedOccupationMeasure hQV) := by
      refine ⟨hHs.aestronglyMeasurable, ?_⟩
      show ∫⁻ z, ‖H z‖ₑ ∂weightedOccupationMeasure hQV < ∞
      rw [corollary_5_3.lintegral_weightedOccupationMeasure hT.le hQV hqω hHs.measurable.enorm]
      refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lt_of_le_of_lt ?_ hGf)
      refine lintegral_mono_ae ?_
      filter_upwards [hHB] with s hs
      rw [hs]
      exact le_add_self
    refine ⟨hint, hlim, fun Tr hTr hTrlim => ?_⟩
    have hX : ∫⁻ z, ‖Tr z - H z‖ₑ ∂weightedOccupationMeasure hQV ≤ 0 := by
      have h2 := hTrlim.add hlim
      rw [add_zero] at h2
      refine ge_of_tendsto h2 ?_
      filter_upwards [eventually_ge_atTop 1] with m hm
      have hfm : Measurable fun z => ‖smoothHessian (Fm m) z - H z‖ₑ :=
        ((hcontH m hm).stronglyMeasurable.sub hHs).measurable.enorm
      rw [← lintegral_add_right' _ hfm.aemeasurable]
      refine lintegral_mono fun z => ?_
      calc ‖Tr z - H z‖ₑ = ‖(smoothHessian (Fm m) z - H z) - (smoothHessian (Fm m) z - Tr z)‖ₑ := by
            congr 1
            abel
        _ ≤ ‖smoothHessian (Fm m) z - H z‖ₑ + ‖smoothHessian (Fm m) z - Tr z‖ₑ := enorm_sub_le
        _ = _ := add_comm _ _
    have hX0 := le_antisymm hX zero_le
    have hae := (lintegral_eq_zero_iff' (hTr.sub hint.aestronglyMeasurable).enorm).1 hX0
    filter_upwards [hae] with z hz
    have hz' : ‖Tr z - H z‖ₑ = 0 := by simpa using hz
    rw [← ofReal_norm, ENNReal.ofReal_eq_zero, norm_le_zero_iff, sub_eq_zero] at hz'
    exact hz'

end WeakPathwiseIto
