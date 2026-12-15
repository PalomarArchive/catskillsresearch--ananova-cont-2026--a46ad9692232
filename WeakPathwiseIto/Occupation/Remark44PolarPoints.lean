/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache-2.0 license as described in file LICENSE.
-/
module

public import Mathlib
public import WeakPathwiseIto.Bessel.IsBrownianPolar
public import WeakPathwiseIto.Bessel.WienerLawExists
public import WeakPathwiseIto.Occupation.Remark44Integrability
public import WeakPathwiseIto.Occupation.Lemma42
public import WeakPathwiseIto.Appendix.BrownianQuadraticVariation

/-!
# Remark 4.4 (v3, last paragraph): the Brownian range is Lebesgue-null for d ≥ 2

"This is the case almost surely for Brownian motion in dimension d ≥ 2: singletons are polar in
these dimensions, so Fubini's theorem implies that the Brownian range has Lebesgue measure zero."

* singletons are (1,2)-polar for d ≥ 2 (test functions h = min(g_1, n)·1_ball / a_n, with
  a_n = ‖min(g_1,n)·1_ball‖₂² → ∞ because g_1(z) ≍ |z|^{1-d} and |z|^{2-2d} is not
  integrable near 0 for d ≥ 2), hence Brownian-polar (Definition 2.8, [Fuk93, p. 25]);
* Fubini over (ω, y) gives Leb(B([0,T])) = 0, ℙ_x-a.s.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal

namespace WeakPathwiseIto

namespace remark_4_4

variable {d : ℕ}

/-- **Subgoal** (Remark 4.4, singletons polar for d ≥ 2): \`∫_{B̄(0,δ)} g_1² = ∞\` for every \`δ > 0\`
when \`d ≥ 2\`. -/
theorem lintegral_besselKernel_sq_eq_top (hd : 2 ≤ d) {δ : ℝ} (hδ : 0 < δ) :
    ∫⁻ z in closedBall (0 : Rd d) δ, ENNReal.ofReal (besselKernel d 1 z) ^ 2 = ⊤ := by
  have hd1 : (1 : ℝ) < d := by exact_mod_cast hd
  obtain ⟨γ, hγ, hlim⟩ := besselKernel.asymptotic_origin (d := d) one_pos hd1
  have hev : ∀ᶠ z in 𝓝[≠] (0 : Rd d), γ⁻¹ / 2 < ‖z‖ ^ ((d : ℝ) - 1) * besselKernel d 1 z :=
    hlim.eventually (lt_mem_nhds (by have := inv_pos.2 hγ; linarith))
  obtain ⟨ε, hε, hεb'⟩ := Metric.mem_nhdsWithin_iff.1 hev
  have hεb : ∀ {z : Rd d}, dist z 0 < ε → z ≠ 0 → γ⁻¹ / 2 < ‖z‖ ^ ((d : ℝ) - 1) * besselKernel d 1 z :=
    fun hz hz0 => hεb' ⟨hz, hz0⟩
  set ρ := min δ (ε / 2) with hρ
  have hρ0 : 0 < ρ := lt_min hδ (by linarith)
  set c : ℝ := γ⁻¹ / 2 with hc
  have hc0 : 0 < c := by positivity
  -- pointwise lower bound on the punctured ball
  have hlow : ∀ z : Rd d, z ≠ 0 → ‖z‖ ≤ ρ →
      ENNReal.ofReal ((c ^ 2) * ‖z‖ ^ (-(2 * (d : ℝ) - 2))) ≤
        ENNReal.ofReal (besselKernel d 1 z) ^ 2 := by
    intro z hz hzρ
    have hz0 : 0 < ‖z‖ := norm_pos_iff.2 hz
    have hzε : dist z 0 < ε := by
      rw [dist_zero_right]; have := min_le_right δ (ε / 2); linarith
    have hb := hεb hzε hz
    have hpow : 0 < ‖z‖ ^ ((d : ℝ) - 1) := Real.rpow_pos_of_pos hz0 _
    have hg : c * ‖z‖ ^ (-((d : ℝ) - 1)) ≤ besselKernel d 1 z := by
      rw [Real.rpow_neg hz0.le, ← div_eq_mul_inv, div_le_iff₀ hpow]
      linarith [mul_comm (‖z‖ ^ ((d : ℝ) - 1)) (besselKernel d 1 z)]
    have hcz : 0 ≤ c * ‖z‖ ^ (-((d : ℝ) - 1)) := by positivity
    rw [← ENNReal.ofReal_pow (hcz.trans hg)]
    refine ENNReal.ofReal_le_ofReal ?_
    calc c ^ 2 * ‖z‖ ^ (-(2 * (d : ℝ) - 2)) = (c * ‖z‖ ^ (-((d : ℝ) - 1))) ^ 2 := by
          rw [mul_pow, ← Real.rpow_natCast (‖z‖ ^ _) 2, ← Real.rpow_mul hz0.le]
          congr 2; push_cast; ring
      _ ≤ besselKernel d 1 z ^ 2 := pow_le_pow_left₀ hcz hg 2
  -- the ball B̄(m, |m|) with |m| = ρ/2 sits in B̄(0, ρ) ⊆ B̄(0, δ)
  obtain ⟨m, hm⟩ : ∃ m : Rd d, ‖m‖ = ρ / 2 := by
    have : 0 < d := by omega
    refine ⟨(ρ / 2) • EuclideanSpace.single ⟨0, this⟩ 1, ?_⟩
    rw [norm_smul, EuclideanSpace.single, PiLp.norm_single, norm_one, mul_one,
      Real.norm_of_nonneg (by positivity)]
  have hm0 : m ≠ 0 := by intro h; rw [h, norm_zero] at hm; linarith
  have hsub : closedBall m ‖m‖ ⊆ closedBall (0 : Rd d) ρ := fun z hz => by
    rw [mem_closedBall, dist_zero_right]
    rw [mem_closedBall, dist_eq_norm] at hz
    calc ‖z‖ = ‖(z - m) + m‖ := by congr 1; abel
      _ ≤ ‖z - m‖ + ‖m‖ := norm_add_le _ _
      _ ≤ ρ := by linarith
  have hsub' : closedBall (0 : Rd d) ρ ⊆ closedBall 0 δ := closedBall_subset_closedBall (min_le_left _ _)
  have : Nontrivial (Rd d) := nontrivial_of_ne m 0 hm0
  have hs : (d : ℝ) ≤ 2 * (d : ℝ) - 2 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hni := not_integrableOn_rpow_closedBall (d := d) (by omega) hm0 hs
  have htop : ∫⁻ z in closedBall m ‖m‖, ENNReal.ofReal (‖z‖ ^ (-(2 * (d : ℝ) - 2))) = ⊤ := by
    by_contra hne
    refine hni ⟨((measurable_norm.pow_const _).aestronglyMeasurable), ?_⟩
    rw [HasFiniteIntegral]
    refine lt_of_le_of_lt (le_of_eq (lintegral_congr fun z => ?_)) (lt_top_iff_ne_top.2 hne)
    rw [Real.enorm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  have htop' : ∫⁻ z in closedBall m ‖m‖,
      ENNReal.ofReal ((c ^ 2) * ‖z‖ ^ (-(2 * (d : ℝ) - 2))) = ⊤ := by
    simp_rw [ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ c ^ 2)]
    rw [lintegral_const_mul _ (measurable_norm.pow_const _).ennreal_ofReal, htop,
      ENNReal.mul_top (by simp [hc0.ne'])]
  refine eq_top_iff.2 (htop'.symm.le.trans ?_)
  calc ∫⁻ z in closedBall m ‖m‖, ENNReal.ofReal ((c ^ 2) * ‖z‖ ^ (-(2 * (d : ℝ) - 2)))
      ≤ ∫⁻ z in closedBall m ‖m‖, ENNReal.ofReal (besselKernel d 1 z) ^ 2 := by
        refine setLIntegral_mono_ae ?_ ?_
        · exact ((besselCapacity.lowerSemicontinuous_besselKernel (d := d) one_pos).measurable.pow_const 2).aemeasurable
        · refine (measure_eq_zero_iff_ae_notMem.1 (measure_singleton (0 : Rd d))).mono
            fun z hz hzK => ?_
          exact hlow z hz (by simpa [dist_zero_right] using hsub hzK)
    _ ≤ ∫⁻ z in closedBall 0 δ, ENNReal.ofReal (besselKernel d 1 z) ^ 2 :=
        lintegral_mono_set (hsub.trans hsub')


/-- **Subgoal** (Remark 4.4, singletons polar for d ≥ 2): every admissible test function bounds the
capacity (Definition 2.7). -/
theorem besselCapacity_le_of_admissible {α : ℝ} {p : ℝ≥0∞} {S : Set (Rd d)} {h : Rd d → ℝ}
    (hm : Measurable h) (h0 : 0 ≤ h) (hS : ∀ x ∈ S, 1 ≤ BesselSpace.nonnegPotential d α h x) :
    besselCapacity d α p S ≤ eLpNorm h p volume ^ p.toReal :=
  iInf_le_of_le h (iInf_le_of_le hm (iInf_le_of_le h0 (iInf_le _ hS)))

/-- **Subgoal** (Remark 4.4, singletons polar for d ≥ 2): \`g_1\` is measurable. -/
theorem measurable_besselKernel_one : Measurable (besselKernel d 1) := by
  have h := (besselCapacity.lowerSemicontinuous_besselKernel (d := d) one_pos).measurable
  have : besselKernel d 1 = fun z => (ENNReal.ofReal (besselKernel d 1 z)).toReal := by
    funext z; rw [ENNReal.toReal_ofReal (besselKernel.nonneg one_pos z)]
  rw [this]; exact h.ennreal_toReal

/-- **Subgoal** (Remark 4.4, singletons polar for d ≥ 2): the truncated kernel
\`v_n = min(g_1, n) 1_{B̄(0,1)}\`. -/
def truncKernel (d : ℕ) (n : ℕ) : Rd d → ℝ :=
  (closedBall (0 : Rd d) 1).indicator fun z => min (besselKernel d 1 z) n

namespace truncKernel

/-- **Subgoal** (Remark 4.4, singletons polar for d ≥ 2). -/
theorem measurable (n : ℕ) : Measurable (truncKernel d n) :=
  (measurable_besselKernel_one.min measurable_const).indicator isClosed_closedBall.measurableSet

/-- **Subgoal** (Remark 4.4, singletons polar for d ≥ 2). -/
theorem nonneg (n : ℕ) (z : Rd d) : 0 ≤ truncKernel d n z := by
  unfold truncKernel
  by_cases hz : z ∈ closedBall (0 : Rd d) 1
  · rw [indicator_of_mem hz]; exact le_min (besselKernel.nonneg one_pos z) n.cast_nonneg
  · rw [indicator_of_notMem hz]

/-- **Subgoal** (Remark 4.4, singletons polar for d ≥ 2). -/
theorem le_kernel (n : ℕ) (z : Rd d) : truncKernel d n z ≤ besselKernel d 1 z := by
  unfold truncKernel
  by_cases hz : z ∈ closedBall (0 : Rd d) 1
  · rw [indicator_of_mem hz]; exact min_le_left _ _
  · rw [indicator_of_notMem hz]; exact besselKernel.nonneg one_pos z

/-- **Subgoal** (Remark 4.4, singletons polar for d ≥ 2): \`a_n = ‖v_n‖₂² < ∞\`. -/
theorem lintegral_sq_lt_top (n : ℕ) :
    ∫⁻ z, ENNReal.ofReal (truncKernel d n z) ^ 2 < ⊤ := by
  refine lt_of_le_of_lt (lintegral_mono fun z => ?_ : _ ≤ ∫⁻ z,
    (closedBall (0 : Rd d) 1).indicator (fun _ => ENNReal.ofReal n ^ 2) z) ?_
  · unfold truncKernel
    by_cases hz : z ∈ closedBall (0 : Rd d) 1
    · rw [indicator_of_mem hz, indicator_of_mem hz]
      exact pow_le_pow_left₀ bot_le (ENNReal.ofReal_le_ofReal (min_le_right _ _)) 2
    · rw [indicator_of_notMem hz, indicator_of_notMem hz]; simp
  · rw [lintegral_indicator_const isClosed_closedBall.measurableSet]
    exact ENNReal.mul_lt_top (by simp) measure_closedBall_lt_top

/-- **Subgoal** (Remark 4.4, singletons polar for d ≥ 2): \`a_n → ∞\` (monotone convergence and
\`∫_{B̄(0,1)} g_1² = ∞\`). -/
theorem tendsto_lintegral_sq (hd : 2 ≤ d) :
    Tendsto (fun n : ℕ => ∫⁻ z, ENNReal.ofReal (truncKernel d n z) ^ 2) atTop (𝓝 ⊤) := by
  have hlim := lintegral_tendsto_of_tendsto_of_monotone (μ := (volume : Measure (Rd d)))
    (f := fun (n : ℕ) z => ENNReal.ofReal (truncKernel d n z) ^ 2)
    (F := fun z => (closedBall (0 : Rd d) 1).indicator
      (fun z => ENNReal.ofReal (besselKernel d 1 z) ^ 2) z)
    (fun n => ((measurable n).ennreal_ofReal.pow_const 2).aemeasurable)
    (Eventually.of_forall fun z n m hnm => by
      refine pow_le_pow_left₀ bot_le (ENNReal.ofReal_le_ofReal ?_) 2
      unfold truncKernel
      by_cases hz : z ∈ closedBall (0 : Rd d) 1
      · rw [indicator_of_mem hz, indicator_of_mem hz]
        exact min_le_min_left _ (by exact_mod_cast hnm)
      · rw [indicator_of_notMem hz, indicator_of_notMem hz])
    (Eventually.of_forall fun z => by
      unfold truncKernel
      by_cases hz : z ∈ closedBall (0 : Rd d) 1
      · simp only [indicator_of_mem hz]
        obtain ⟨N, hN⟩ := exists_nat_ge (besselKernel d 1 z)
        refine tendsto_const_nhds.congr' (eventually_atTop.2 ⟨N, fun n hn => ?_⟩)
        have : besselKernel d 1 z ≤ n := hN.trans (by exact_mod_cast hn)
        simp only [min_eq_left this]
      · simp only [indicator_of_notMem hz]
        simp)
  rwa [lintegral_indicator isClosed_closedBall.measurableSet,
    lintegral_besselKernel_sq_eq_top hd one_pos] at hlim

end truncKernel

/-- **Subgoal** (Remark 4.4, singletons polar for d ≥ 2): for \`d ≥ 2\` every singleton is
\`(1,2)\`-polar, \`B_{1,2}({x}) = 0\`. Test functions \`h_n(y) = a_n⁻¹ v_n(x - y)\`:
\`g_1 ⋆ h_n(x) ≥ 1\` and \`‖h_n‖₂² = a_n⁻¹ → 0\`. -/
theorem isNull_singleton (hd : 2 ≤ d) (x : Rd d) : besselCapacity.IsNull d 1 2 {x} := by
  set a : ℕ → ℝ≥0∞ := fun n => ∫⁻ z, ENNReal.ofReal (truncKernel d n z) ^ 2 with ha
  have hbound : ∀ n, 1 < a n → besselCapacity d 1 2 {x} ≤ (a n)⁻¹ := by
    intro n han
    have hfin : a n ≠ ⊤ := (truncKernel.lintegral_sq_lt_top n).ne
    have ha0 : a n ≠ 0 := (zero_lt_one.trans han).ne'
    set c : ℝ := (a n).toReal⁻¹ with hc
    have hc0 : 0 ≤ c := inv_nonneg.2 ENNReal.toReal_nonneg
    have hcE : ENNReal.ofReal c = (a n)⁻¹ := by
      rw [hc, ENNReal.ofReal_inv_of_pos (ENNReal.toReal_pos ha0 hfin), ENNReal.ofReal_toReal hfin]
    set u : Rd d → ℝ := fun y => truncKernel d n (x - y) with hu
    have hum : Measurable u := (truncKernel.measurable n).comp (measurable_const.sub measurable_id)
    have hpot : a n ≤ BesselSpace.nonnegPotential d 1 u x := by
      simp only [BesselSpace.nonnegPotential, one_ne_zero, ite_false]
      calc a n = ∫⁻ y, ENNReal.ofReal (truncKernel d n (x - y)) ^ 2 :=
            (lintegral_sub_left_eq_self (fun z => ENNReal.ofReal (truncKernel d n z) ^ 2) x).symm
        _ ≤ _ := lintegral_mono fun y => by
            rw [sq]
            exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (truncKernel.le_kernel n _)) _
    refine (besselCapacity_le_of_admissible (h := fun y => c * u y) (measurable_const.mul hum)
      (fun y => mul_nonneg hc0 (truncKernel.nonneg n _)) ?_).trans (le_of_eq ?_)
    · intro y hy
      rw [mem_singleton_iff.1 hy, BesselSpace.nonnegPotential_const_mul one_ne_zero hc0, hcE]
      calc (1 : ℝ≥0∞) = (a n)⁻¹ * a n := (ENNReal.inv_mul_cancel ha0 hfin).symm
        _ ≤ _ := mul_le_mul_right hpot _
    · rw [eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top, ← ENNReal.rpow_mul,
        ENNReal.toReal_ofNat, show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one]
      calc ∫⁻ y, ‖c * u y‖ₑ ^ (2 : ℝ)
          = ∫⁻ y, ENNReal.ofReal c ^ 2 * ENNReal.ofReal (truncKernel d n (x - y)) ^ 2 := by
            refine lintegral_congr fun y => ?_
            rw [Real.enorm_of_nonneg (mul_nonneg hc0 (truncKernel.nonneg n _)),
              ENNReal.ofReal_mul hc0, ENNReal.rpow_two, mul_pow]
        _ = ENNReal.ofReal c ^ 2 * a n := by
            rw [lintegral_const_mul' _ _ (by simp),
              lintegral_sub_left_eq_self (fun z => ENNReal.ofReal (truncKernel d n z) ^ 2) x]
        _ = (a n)⁻¹ := by
            rw [hcE, sq, mul_assoc, ENNReal.inv_mul_cancel ha0 hfin, mul_one]
      exact (measurable_const.mul hum).aestronglyMeasurable
  have hlim := truncKernel.tendsto_lintegral_sq (d := d) hd
  have hinv : Tendsto (fun n => (a n)⁻¹) atTop (𝓝 0) := by
    simpa using tendsto_inv_iff.2 hlim
  refine le_antisymm (ge_of_tendsto hinv ?_) bot_le
  exact (hlim.eventually (lt_mem_nhds ENNReal.one_lt_top)).mono fun n hn => hbound n hn

/-- **Subgoal** (Remark 4.4, singletons polar for d ≥ 2): for \`d ≥ 2\`, \`T > 0\`, singletons are polar
for Brownian motion (Definition 2.8 via [Fuk93, p. 25], \`IsBrownianPolar.iff_isNull\`). -/
theorem isBrownianPolar_singleton {T : ℝ} (hT : 0 < T) (hd : 2 ≤ d) (x : Rd d) :
    IsBrownianPolar d T {x} :=
  (IsBrownianPolar.iff_isNull hT _).2 (isNull_singleton hd x)

/-- **Remark 4.4** (Brownian range): for \`d ≥ 2\` and \`T > 0\`, the Brownian range \`B([0,T])\` has
Lebesgue measure zero \`ℙ_x\`-almost surely, for every starting point \`x\` (singletons are polar, then
Fubini over \`(ω, y)\`). -/
theorem remark_4_4_brownian_range_null {T : ℝ} (hT : 0 < T) (hd : 2 ≤ d) (x : Rd d) :
    ∀ᵐ (ω : CanonicalWienerSpace d T) ∂(CanonicalWienerSpace.P (T := T) x),
      (volume : Measure (Rd d)) (Set.range ⇑ω) = 0 := by
  have := CanonicalWienerSpace.isProbabilityMeasure_P (d := d) (T := T) x
  have : Nontrivial (Rd d) := by
    have h0 : 0 < d := by omega
    refine nontrivial_of_ne (EuclideanSpace.single ⟨0, h0⟩ (1 : ℝ)) 0 fun h => ?_
    have := congrArg (fun v : Rd d => v ⟨0, h0⟩) h
    simp at this
  set P := CanonicalWienerSpace.P (T := T) x
  let t0 : Icc (0 : ℝ) T := ⟨0, le_refl _, hT.le⟩
  set S : Set (CanonicalWienerSpace d T × Rd d) := {p | p.2 ∈ Set.range p.1} with hS
  set S0 : Set (CanonicalWienerSpace d T × Rd d) := {p | p.1 t0 = p.2} with hS0
  have hev : Continuous fun q : (CanonicalWienerSpace d T × Rd d) × Icc (0 : ℝ) T => q.1.1 q.2 :=
    continuous_fst.fst.eval continuous_snd
  have hSc : IsClosed S := by
    have hC : IsClosed {q : (CanonicalWienerSpace d T × Rd d) × Icc (0 : ℝ) T | q.1.1 q.2 = q.1.2} :=
      isClosed_eq hev continuous_fst.snd
    have hEq : S = Prod.fst '' {q : (CanonicalWienerSpace d T × Rd d) × Icc (0 : ℝ) T |
        q.1.1 q.2 = q.1.2} := by
      ext ⟨ω, y⟩
      constructor
      · rintro ⟨t, ht⟩; exact ⟨((ω, y), t), ht, rfl⟩
      · rintro ⟨⟨⟨ω', y'⟩, t⟩, ht, he⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
        exact ⟨t, ht⟩
    rw [hEq]
    exact isClosedMap_fst_of_compactSpace (X := CanonicalWienerSpace d T × Rd d)
      (Y := Icc (0 : ℝ) T) _ hC
  have hS0c : IsClosed S0 :=
    isClosed_eq (continuous_fst.eval_const t0) continuous_snd
  have hSm := hSc.measurableSet
  have hS0m := hS0c.measurableSet
  -- the y-sections of S are contained in {B(0) = y} ∪ {hit y after 0}
  have hsec : ∀ y, P ((fun ω => (ω, y)) ⁻¹' S) ≤ P ((fun ω => (ω, y)) ⁻¹' S0) := by
    intro y
    have hpol := isBrownianPolar_singleton hT hd y x
    refine (measure_mono (fun ω hω => ?_)).trans ((measure_union_le ((fun ω => (ω, y)) ⁻¹' S0)
      {ω : CanonicalWienerSpace d T | ∃ t : Icc (0 : ℝ) T, 0 < (t : ℝ) ∧ ω t ∈ ({y} : Set (Rd d))}).trans
      (by rw [hpol, add_zero]))
    obtain ⟨t, ht⟩ := hω
    by_cases h0 : (t : ℝ) = 0
    · left
      have : t = t0 := Subtype.ext h0
      show ω t0 = y
      rw [← this]; exact ht
    · right
      exact ⟨t, lt_of_le_of_ne t.2.1 (Ne.symm h0), ht⟩
  have hprod0 : (P.prod volume) S0 = 0 := by
    rw [Measure.prod_apply hS0m]
    refine lintegral_eq_zero_of_ae_eq_zero (Eventually.of_forall fun ω => ?_)
    have : Prod.mk ω ⁻¹' S0 = {ω t0} := by ext y; simp [hS0, eq_comm]
    simp [this]
  have hprod : (P.prod volume) S = 0 := by
    rw [Measure.prod_apply_symm hSm]
    refine le_antisymm ?_ bot_le
    calc ∫⁻ y, P ((fun ω => (ω, y)) ⁻¹' S) ≤ ∫⁻ y, P ((fun ω => (ω, y)) ⁻¹' S0) :=
          lintegral_mono hsec
      _ = 0 := by rw [← Measure.prod_apply_symm hS0m, hprod0]
  rw [Measure.prod_apply hSm] at hprod
  have hz := (lintegral_eq_zero_iff (measurable_measure_prodMk_left hSm)).1 hprod
  refine hz.mono fun ω hω => ?_
  have : Prod.mk ω ⁻¹' S = Set.range ⇑ω := by ext y; simp [hS]
  simpa [this] using hω

/-- **Remark 4.4** (Brownian range, path form): for \`d ≥ 2\`, \`T > 0\`, \`ℙ_x\`-a.s. the path
\`t ↦ B(t)\` has Lebesgue-null range \`B([0,T])\`, the hypothesis \`hnull\` of
\`remark_4_4_not_weakLpTendsto\`. -/
theorem remark_4_4_brownian_path_range_null {T : ℝ} (hT : 0 < T) (hd : 2 ≤ d) (x : Rd d) :
    ∀ᵐ ω ∂(CanonicalWienerSpace.P (T := T) x),
      volume (CanonicalWienerSpace.path ω '' Icc 0 T) = 0 := by
  refine (remark_4_4_brownian_range_null hT hd x).mono fun ω hω => ?_
  have : CanonicalWienerSpace.path ω '' Icc 0 T = Set.range ⇑ω := by
    ext y
    simp only [mem_image, Set.mem_range, CanonicalWienerSpace.path, CanonicalWienerSpace.B]
    constructor
    · rintro ⟨t, ht, rfl⟩; exact ⟨⟨t, ht⟩, by simp [ht]⟩
    · rintro ⟨t, rfl⟩; exact ⟨t, t.2, by simp [t.2]⟩
  rw [this]; exact hω

/-- **Subgoal** (Remark 4.4, Brownian case): \`t ↦ B(t)\` is continuous on \`[0,T]\`. -/
theorem continuousOn_brownianPath {T : ℝ} (ω : CanonicalWienerSpace d T) :
    ContinuousOn (CanonicalWienerSpace.path ω) (Icc 0 T) := by
  rw [continuousOn_iff_continuous_domRestrict]
  have : (Icc 0 T).domRestrict (CanonicalWienerSpace.path ω) = ω := by
    funext t
    show CanonicalWienerSpace.B t ω = ω t
    simp [CanonicalWienerSpace.B, t.2]
  rw [this]; exact ω.continuous

/-- **Subgoal** (Remark 4.4, Brownian case): \`∑ (2Δy)² = 4 ∑ (Δy)²\`. -/
theorem discreteQuadraticVariation_add_self {T : ℝ} (p : Partition T) (y : ℝ → ℝ) (t : ℝ) :
    discreteQuadraticVariation p (fun s => y s + y s) t = 4 * discreteQuadraticVariation p y t := by
  unfold discreteQuadraticVariation
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- **Subgoal** (Remark 4.4, Brownian case): if \`[ω]_{ii}(t) = t\` on \`[0,T]\` for all \`i\`, then
\`tr[ω]_π(t) = d t\` there. -/
theorem trace_eq_of_covariation {T : ℝ} {π : ℕ → Partition T} {ω : ℝ → Rd d}
    (h : HasQuadraticVariation π ω) (hcov : ∀ i j : Fin d, ∀ t, h.covariation i j t = if i = j then t else 0)
    {t : ℝ} (ht : t ∈ Icc 0 T) : h.trace t = d * t := by
  have hq : ∀ i, (h.coord i).qv t = t := by
    intro i
    have h4 : (h.pair i i).qv t = 4 * (h.coord i).qv t := by
      refine tendsto_nhds_unique ((h.pair i i).tendsto t ht) ?_
      simp_rw [discreteQuadraticVariation_add_self]
      exact ((h.coord i).tendsto t ht).const_mul 4
    have hc := hcov i i t
    simp only [HasQuadraticVariation.covariation, h4, ite_true] at hc
    linarith
  simp [HasQuadraticVariation.trace, hq]

/-- **Remark 4.4** (Brownian motion, \`d ≥ 2\`): for \`T > 0\` and \`∑_n |π_n| < ∞\`, \`ℙ_x\`-almost surely
the Brownian path has Lebesgue-null range and quadratic variation with nonzero trace, so the
weak-\`L^r\` hypothesis of Remark 4.4 fails: \`𝓛^{π_n}_B\` has no weak \`L^r\` limit \`ℓ ≥ 0\`,
\`1 < r ≤ ∞\`. -/
theorem remark_4_4_brownian_not_weakLpTendsto {T : ℝ} (hT : 0 < T) (hd : 2 ≤ d)
    {π : ℕ → Partition T} (hπ : Summable fun n => (π (n + 1)).mesh) (x : Rd d) :
    ∀ᵐ ω ∂(CanonicalWienerSpace.P (T := T) x),
      volume (CanonicalWienerSpace.path ω '' Icc 0 T) = 0 ∧
      ∃ hQV : HasQuadraticVariation π (CanonicalWienerSpace.path ω),
        hQV.traceMeasure (Icc 0 T) ≠ 0 ∧
        ∀ r : ℝ≥0∞, 1 < r → ∀ ℓ : Rd d → ℝ, 0 ≤ ℓ →
          ¬ WeakLpTendsto r (fun n => discreteOccupationDensity (π n)
            (CanonicalWienerSpace.path ω)) ℓ := by
  have hmesh : Tendsto (fun n => (π n).mesh) atTop (𝓝 0) :=
    (tendsto_add_atTop_iff_nat 1).1 hπ.tendsto_atTop_zero
  filter_upwards [remark_4_4_brownian_path_range_null hT hd x,
    appendix_B.ae_hasQuadraticVariation hT hπ x] with ω hnull hqv
  obtain ⟨hQV, hcov⟩ := hqv
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have htr : hQV.traceMeasure (Icc 0 T) ≠ 0 := by
    have hI := (lemma_4_2.traceMeasure_Ioc hQV le_rfl hT.le le_rfl).1
    rw [trace_eq_of_covariation hQV hcov ⟨hT.le, le_rfl⟩,
      trace_eq_of_covariation hQV hcov ⟨le_rfl, hT.le⟩, mul_zero, sub_zero] at hI
    intro h0
    have : hQV.traceMeasure (Ioc 0 T) = 0 := measure_mono_null Ioc_subset_Icc_self h0
    rw [measureReal_def, this, ENNReal.toReal_zero] at hI
    nlinarith
  refine ⟨hnull, hQV, htr, fun r hr ℓ hℓ => ?_⟩
  exact remark_4_4_not_weakLpTendsto (continuousOn_brownianPath ω) hQV
    (pathOscillation.vanishes_of_mesh (continuousOn_brownianPath ω) hmesh) hnull htr hr hℓ

end remark_4_4

end WeakPathwiseIto
