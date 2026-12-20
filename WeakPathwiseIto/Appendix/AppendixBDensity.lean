/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache-2.0 license as described in file LICENSE.
-/
module

public import Mathlib
public import WeakPathwiseIto.Appendix.AppendixBEq41Rewards
public import WeakPathwiseIto.Appendix.AppendixBSmoothSums
public import WeakPathwiseIto.Appendix.AppendixBDomination

/-!
# Theorem 5.2 (v3), Appendix B: the density step (alternative proof), tools

Appendix B treats a general `h ∈ L^r(ℝ^d)` by approximating it with functions `h_j` whose `L^r`
errors form a convergent series, and then uses that the time integrals along `B` of `M|h - h_j|`
and of `|h - h_j|` vanish in the limit. Route: `h_j` continuous with compact
support (Mathlib's density of `C_c` in `L^r`; the smooth-case step only needs continuity), with
`∑_j ∫ |h - h_j|^r < ∞`. Instead of `G = ∑_j M|h - h_j| ∈ L^r` we use `F = ∑_j f_j^r` with
`∫ F = ∑_j ∫ f_j^r < ∞` (no Minkowski inequality for series needed): off a polar set
`E_x ∫_0^T F(B) < ∞` (Lemma A.1), so a.s. `∫_0^T f_j^r(B) → 0` and then `∫_0^T f_j(B) → 0` from
`y ≤ K + K^{1-r} y^r`. The abstract `tendstoUniformlyOn_of_approx` assembles the `ε/3` argument.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

namespace WeakPathwiseIto

namespace appendix_B

variable {d : ℕ} {T : ℝ}

/-- **Subgoal** (Appendix B, density step, the `ε/3` argument): if `F_j → G_j` uniformly on `s` for
each `j`, eventually in `n` `sup_s |F_n - F_{j,n}| ≤ e_j + η` for every `η > 0`,
`sup_s |G - G_j| ≤ c_j` and `e_j, c_j → 0`, then `F_n → G` uniformly on `s`. -/
theorem tendstoUniformlyOn_of_approx {s : Set ℝ} {F : ℕ → ℝ → ℝ} {G : ℝ → ℝ}
    {Fj : ℕ → ℕ → ℝ → ℝ} {Gj : ℕ → ℝ → ℝ} (hj : ∀ j, TendstoUniformlyOn (Fj j) (Gj j) atTop s)
    {e c : ℕ → ℝ} (he : Tendsto e atTop (𝓝 0)) (hc : Tendsto c atTop (𝓝 0))
    (hF : ∀ j, ∀ η > 0, ∀ᶠ n in atTop, ∀ t ∈ s, |F n t - Fj j n t| ≤ e j + η)
    (hG : ∀ j, ∀ t ∈ s, |G t - Gj j t| ≤ c j) :
    TendstoUniformlyOn F G atTop s := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have h4 : 0 < ε / 4 := by positivity
  obtain ⟨j, hej, hcj⟩ :=
    ((he.eventually (gt_mem_nhds h4)).and (hc.eventually (gt_mem_nhds h4))).exists
  have hu := (Metric.tendstoUniformlyOn_iff.1 (hj j)) (ε / 4) h4
  filter_upwards [hu, hF j (ε / 4) h4] with n h1 h2 t ht
  have a1 := h1 t ht
  have a2 := h2 t ht
  have a3 := hG j t ht
  rw [Real.dist_eq] at a1 ⊢
  have t1 := abs_sub_le (G t) (Gj j t) (F n t)
  have t2 := abs_sub_le (Gj j t) (Fj j n t) (F n t)
  rw [abs_sub_comm (Fj j n t)] at t2
  linarith

/-- **Subgoal** (Appendix B, density step): for `h ∈ L^r`, `1 ≤ r < ∞`, there are continuous compactly
supported `h_j` with `∑_j ∫ |h - h_j|^r < ∞`. -/
theorem exists_continuous_approx {r : ℝ} (hr : 1 ≤ r) {h : Rd d → ℝ}
    (hh : MemLp h (ENNReal.ofReal r)) :
    ∃ hj : ℕ → Rd d → ℝ, (∀ j, Continuous (hj j)) ∧ (∀ j, HasCompactSupport (hj j)) ∧
      ∑' j, ∫⁻ z, ‖h z - hj j z‖ₑ ^ r ≠ ∞ := by
  have hr0 : 0 < r := by linarith
  have hε : ∀ j : ℕ, ((2 : ℝ≥0∞)⁻¹) ^ j ≠ 0 := fun j => pow_ne_zero _ (by simp)
  choose hj hcs hle hcont hmem using fun j =>
    hh.exists_hasCompactSupport_eLpNorm_sub_le ENNReal.ofReal_ne_top (hε j)
  refine ⟨hj, hcont, hcs, ?_⟩
  refine ne_top_of_le_ne_top (b := ∑' j : ℕ, ((2 : ℝ≥0∞)⁻¹) ^ j) ?_
    (ENNReal.tsum_le_tsum fun j => ?_)
  · rw [ENNReal.tsum_geometric]
    simp
  · have h1 := hle j
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by simp [hr0]) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hr0.le] at h1
    have h2 := ENNReal.rpow_le_rpow h1 hr0.le
    rw [← ENNReal.rpow_mul, one_div, inv_mul_cancel₀ hr0.ne', ENNReal.rpow_one] at h2
    have h3 : ((2 : ℝ≥0∞)⁻¹ ^ j) ^ r ≤ (2 : ℝ≥0∞)⁻¹ ^ j := by
      conv_rhs => rw [← ENNReal.rpow_one ((2 : ℝ≥0∞)⁻¹ ^ j)]
      exact ENNReal.rpow_le_rpow_of_exponent_ge (pow_le_one₀ (by simp) (by simp)) hr
    calc ∫⁻ z, ‖h z - hj j z‖ₑ ^ r = ∫⁻ z, ‖(h - hj j) z‖ₑ ^ r := rfl
      _ ≤ _ := h2
      _ ≤ _ := h3
    exact (hh.sub (hmem j)).aestronglyMeasurable

/-- **Subgoal** (Appendix B, density step: time integrals of the errors vanish): if `f_j ≥ 0` are Borel
with `∑_j ∫ f_j^r < ∞` (`r ≥ 1`), there is a polar set `E` such that for `x ∉ E`, `P_x`-a.s.,
`∫_0^T f_j(B(s)) ds → 0`. -/
theorem exists_polar_ae_tendsto_timeIntegral_zero (hT : 0 < T) {r : ℝ} (hr : 1 ≤ r)
    {f : ℕ → Rd d → ℝ≥0∞} (hf : ∀ j, Measurable (f j)) (hsum : ∑' j, ∫⁻ z, f j z ^ r ≠ ∞) :
    ∃ E : Set (Rd d), IsBrownianPolar d T E ∧ ∀ x ∉ E,
      ∀ᵐ ω ∂CanonicalWienerSpace.P (T := T) x,
        Tendsto (fun j => ∫⁻ s in Ioc 0 T, f j (CanonicalWienerSpace.B s ω)) atTop (𝓝 0) := by
  set F : Rd d → ℝ≥0∞ := fun z => ∑' j, f j z ^ r with hFdef
  have hFm : Measurable F := Measurable.tsum fun j => (hf j).pow_const r
  have hFi : ∫⁻ z, F z ≠ ∞ := by
    rw [hFdef, lintegral_tsum fun j => ((hf j).pow_const r).aemeasurable]
    exact hsum
  obtain ⟨E, hE, hU⟩ := exists_polar_setLIntegral_heatSemigroup_lt_top T hFm hFi
  refine ⟨E, hE, fun x hx => ?_⟩
  have hBu := brownianHitting.measurable_B_uncurry (d := d) hT.le
  have hmeas : ∀ g : Rd d → ℝ≥0∞, Measurable g → Measurable fun ω : CanonicalWienerSpace d T =>
      ∫⁻ s in Ioc 0 T, g (CanonicalWienerSpace.B s ω) := fun g hg => by
    have hm : Measurable fun q : CanonicalWienerSpace d T × ℝ =>
        g (CanonicalWienerSpace.B q.2 q.1) :=
      hg.comp (hBu.comp (measurable_snd.prodMk measurable_fst))
    exact hm.lintegral_prod_right'
  have hE1 : ∫⁻ ω, (∫⁻ s in Ioc 0 T, F (CanonicalWienerSpace.B s ω))
      ∂CanonicalWienerSpace.P (T := T) x ≠ ∞ := by
    rw [lintegral_timeIntegral_eq x hT.le hFm]
    exact (hU T hT x hx).ne
  filter_upwards [ae_lt_top (hmeas F hFm) hE1] with ω hω
  have hpath : AEMeasurable (fun s => CanonicalWienerSpace.B s ω) (volume.restrict (Ioc 0 T)) :=
    ((continuousOn_path ω).mono Ioc_subset_Icc_self).aemeasurable measurableSet_Ioc
  have hts : ∑' j, ∫⁻ s in Ioc 0 T, f j (CanonicalWienerSpace.B s ω) ^ r =
      ∫⁻ s in Ioc 0 T, F (CanonicalWienerSpace.B s ω) := by
    rw [hFdef]
    exact (lintegral_tsum fun j => (((hf j).pow_const r).comp_aemeasurable hpath :
      AEMeasurable (fun s => f j (CanonicalWienerSpace.B s ω) ^ r) _)).symm
  have hr0 : Tendsto (fun j => ∫⁻ s in Ioc 0 T, f j (CanonicalWienerSpace.B s ω) ^ r) atTop
      (𝓝 0) := ENNReal.tendsto_atTop_zero_of_tsum_ne_top (hts ▸ hω.ne)
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  rcases eq_or_ne ε ⊤ with rfl | hεt
  · exact Eventually.of_forall fun _ => le_top
  set e := ε.toReal with hedef
  have he : 0 < e := ENNReal.toReal_pos hε.ne' hεt
  set K : ℝ≥0∞ := ENNReal.ofReal (e / (2 * (T + 1))) with hKdef
  have hK0 : K ≠ 0 := by
    rw [hKdef, ne_eq, ENNReal.ofReal_eq_zero, not_le]
    positivity
  have hKt : K ≠ ⊤ := ENNReal.ofReal_ne_top
  have hKT : K * ENNReal.ofReal T ≤ ENNReal.ofReal (e / 2) := by
    rw [hKdef, ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hc : Tendsto (fun j => K ^ (1 - r) *
      ∫⁻ s in Ioc 0 T, f j (CanonicalWienerSpace.B s ω) ^ r) atTop (𝓝 0) := by
    have := ENNReal.Tendsto.const_mul hr0 (Or.inr (ENNReal.rpow_ne_top_of_ne_zero (y := 1 - r) hK0 hKt))
    simpa using this
  filter_upwards [(ENNReal.tendsto_nhds_zero.1 hc) (ENNReal.ofReal (e / 2)) (by simp [he])]
    with j hj
  calc ∫⁻ s in Ioc 0 T, f j (CanonicalWienerSpace.B s ω)
      ≤ ∫⁻ s in Ioc 0 T, (K + K ^ (1 - r) * f j (CanonicalWienerSpace.B s ω) ^ r) :=
        lintegral_mono fun s => by
          have := tsub_le_rpow_mul_rpow hK0 hKt hr (f j (CanonicalWienerSpace.B s ω))
          calc f j (CanonicalWienerSpace.B s ω) ≤ K + (f j (CanonicalWienerSpace.B s ω) - K) :=
                le_add_tsub
            _ ≤ _ := add_le_add le_rfl this
    _ = K * ENNReal.ofReal T + K ^ (1 - r) *
          ∫⁻ s in Ioc 0 T, f j (CanonicalWienerSpace.B s ω) ^ r := by
        have hA : AEMeasurable (fun s => f j (CanonicalWienerSpace.B s ω) ^ r)
            (volume.restrict (Ioc 0 T)) := ((hf j).pow_const r).comp_aemeasurable hpath
        rw [lintegral_add_left measurable_const, setLIntegral_const, Real.volume_Ioc, sub_zero,
          lintegral_const_mul'' _ hA]
    _ ≤ ENNReal.ofReal (e / 2) + ENNReal.ofReal (e / 2) := add_le_add hKT hj
    _ = ε := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves, hedef,
          ENNReal.ofReal_toReal hεt]

end appendix_B

end WeakPathwiseIto
