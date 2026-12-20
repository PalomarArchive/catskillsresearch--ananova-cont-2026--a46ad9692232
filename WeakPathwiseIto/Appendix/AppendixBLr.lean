/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache-2.0 license as described in file LICENSE.
-/
module

public import Mathlib
public import WeakPathwiseIto.Appendix.AppendixBDensity

/-!
# Theorem 5.2 (v3), Appendix B: the three convergences for h in L^r (alternative proof)

In Appendix B a general h in L^r(R^d) is handled by approximation with functions h_j whose
L^r errors are summable. With
h_j continuous with compact support (AppendixBDensity.exists_continuous_approx), the smooth case
(AppendixBSmoothSums.ae_tendstoUniformlyOn_continuous), eq. (41) applied to h - h_j (for the three
sums: eq_41_occupation / eq_41_time / eq_41_qv) and the vanishing of the time integrals of
M(h - h_j) and |h - h_j| along B (exists_polar_ae_tendsto_timeIntegral_zero) give, off a polar set,
the three convergences (17), (19), (20) uniformly in t in [0, T], for h in L^r, 1 < r <= 2.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
open WeakPathwiseIto.discreteOccupationDensity

namespace WeakPathwiseIto

namespace appendix_B

variable {d : ℕ} {T : ℝ}

/-- **Subgoal** (Appendix B, density step): for G >= 0 Borel with int G^r < infinity (r >= 1),
off a polar set, a.s. int_0^T G(B(s)) ds < infinity. -/
theorem exists_polar_ae_setLIntegral_lt_top (hT : 0 < T) {r : ℝ} (hr : 1 ≤ r)
    {G : Rd d → ℝ≥0∞} (hG : Measurable G) (hfin : ∫⁻ z, G z ^ r ≠ ∞) :
    ∃ E : Set (Rd d), IsBrownianPolar d T E ∧ ∀ x ∉ E,
      ∀ᵐ ω ∂CanonicalWienerSpace.P (T := T) x,
        ∫⁻ s in Ioc 0 T, G (CanonicalWienerSpace.B s ω) < ∞ := by
  obtain ⟨E, hE, hU⟩ := exists_polar_setLIntegral_heatSemigroup_lt_top T (hG.pow_const r) hfin
  refine ⟨E, hE, fun x hx => ?_⟩
  have hBu := brownianHitting.measurable_B_uncurry (d := d) hT.le
  have hm : Measurable fun ω : CanonicalWienerSpace d T =>
      ∫⁻ s in Ioc 0 T, G (CanonicalWienerSpace.B s ω) ^ r := by
    have : Measurable fun q : CanonicalWienerSpace d T × ℝ =>
        G (CanonicalWienerSpace.B q.2 q.1) ^ r :=
      (hG.pow_const r).comp (hBu.comp (measurable_snd.prodMk measurable_fst))
    exact this.lintegral_prod_right'
  have hE1 : ∫⁻ ω, (∫⁻ s in Ioc 0 T, G (CanonicalWienerSpace.B s ω) ^ r)
      ∂CanonicalWienerSpace.P (T := T) x ≠ ∞ := by
    rw [lintegral_timeIntegral_eq x hT.le (hG.pow_const r)]
    exact (hU T hT x hx).ne
  filter_upwards [ae_lt_top hm hE1] with ω hω
  calc ∫⁻ s in Ioc 0 T, G (CanonicalWienerSpace.B s ω)
      ≤ ∫⁻ s in Ioc 0 T, (1 + G (CanonicalWienerSpace.B s ω) ^ r) :=
        lintegral_mono fun s => by
          have := tsub_le_rpow_mul_rpow one_ne_zero ENNReal.one_ne_top hr
            (G (CanonicalWienerSpace.B s ω))
          rw [ENNReal.one_rpow, one_mul] at this
          calc G (CanonicalWienerSpace.B s ω) ≤ 1 + (G (CanonicalWienerSpace.B s ω) - 1) :=
                le_add_tsub
            _ ≤ _ := add_le_add le_rfl this
    _ = ENNReal.ofReal T + ∫⁻ s in Ioc 0 T, G (CanonicalWienerSpace.B s ω) ^ r := by
        rw [lintegral_add_left measurable_const, setLIntegral_const, Real.volume_Ioc, sub_zero,
          one_mul]
    _ < ∞ := ENNReal.add_lt_top.2 ⟨ENNReal.ofReal_lt_top, hω⟩

/-- **Subgoal** (L^r membership as a finite lintegral). -/
theorem lintegral_enorm_rpow_ne_top {r : ℝ} (hr : 0 < r) {h : Rd d → ℝ}
    (hh : MemLp h (ENNReal.ofReal r)) : ∫⁻ z, ‖h z‖ₑ ^ r ≠ ∞ := by
  have h1 := hh.eLpNorm_lt_top
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by simp [hr]) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hr.le] at h1
  · exact ((ENNReal.rpow_lt_top_iff_of_pos (by positivity)).1 h1).ne
  · exact hh.aestronglyMeasurable

/-- **Subgoal** (Appendix B, density step, the eps/3 argument with eq. (41) bounds): as
tendstoUniformlyOn_of_approx, with the approximation error controlled by [0, infinity]-valued
sums Y_{j,n} whose limsup is at most A_j, A_j finite and A_j -> 0. -/
theorem tendstoUniformlyOn_of_approx_limsup {s : Set ℝ} {F : ℕ → ℝ → ℝ} {G : ℝ → ℝ}
    {Fj : ℕ → ℕ → ℝ → ℝ} {Gj : ℕ → ℝ → ℝ} (hj : ∀ j, TendstoUniformlyOn (Fj j) (Gj j) atTop s)
    {Y : ℕ → ℕ → ℝ≥0∞} {A : ℕ → ℝ≥0∞} (hA : ∀ j, A j ≠ ⊤) (hA0 : Tendsto A atTop (𝓝 0))
    (hY : ∀ j, limsup (Y j) atTop ≤ A j)
    (hF : ∀ j, ∀ᶠ n in atTop, Y j n ≠ ⊤ → ∀ t ∈ s, |F n t - Fj j n t| ≤ (Y j n).toReal)
    {c : ℕ → ℝ} (hc : Tendsto c atTop (𝓝 0)) (hG : ∀ j, ∀ t ∈ s, |G t - Gj j t| ≤ c j) :
    TendstoUniformlyOn F G atTop s := by
  refine tendstoUniformlyOn_of_approx hj (e := fun j => (A j).toReal) ?_ hc ?_ hG
  · have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hA0
    simpa [Function.comp_def] using this
  · intro j η hη
    have hlt : limsup (Y j) atTop < A j + ENNReal.ofReal η :=
      (hY j).trans_lt (ENNReal.lt_add_right (hA j) (by simpa using hη))
    filter_upwards [eventually_lt_of_limsup_lt hlt, hF j] with n hn hFn t ht
    calc |F n t - Fj j n t| ≤ (Y j n).toReal := hFn hn.ne_top t ht
      _ ≤ (A j + ENNReal.ofReal η).toReal :=
          ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hA j, ENNReal.ofReal_ne_top⟩) hn.le
      _ = (A j).toReal + η := by
          rw [ENNReal.toReal_add (hA j) ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hη.le]

/-- **Subgoal** (finite sums): a filtered sum of differences is bounded by the total of
[0, infinity]-valued termwise bounds. -/
theorem abs_sum_filter_sub_le {ι : Type*} [Fintype ι] (S : Finset ι) (a b : ι → ℝ)
    (Y : ι → ℝ≥0∞) (hY : ∀ i, |a i - b i| ≤ (Y i).toReal) (hfin : ∑ i, Y i ≠ ⊤) :
    |∑ i ∈ S, a i - ∑ i ∈ S, b i| ≤ (∑ i, Y i).toReal := by
  rw [← Finset.sum_sub_distrib, ENNReal.toReal_sum (fun i _ => ne_top_of_le_ne_top hfin
    (Finset.single_le_sum (fun j _ => bot_le (a := Y j)) (Finset.mem_univ i)))]
  calc |∑ i ∈ S, (a i - b i)| ≤ ∑ i ∈ S, |a i - b i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ S, (Y i).toReal := Finset.sum_le_sum fun i _ => hY i
    _ ≤ ∑ i, (Y i).toReal := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun _ _ _ => ENNReal.toReal_nonneg)

/-- **Subgoal**: weighted point evaluations, |w f(y) - w g(y)| <= (ofReal w * |f - g|(y)).toReal. -/
theorem abs_mul_sub_mul_le {w : ℝ} (hw : 0 ≤ w) (a b : ℝ) :
    |w * a - w * b| ≤ (ENNReal.ofReal w * ‖a - b‖ₑ).toReal := by
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hw, toReal_enorm, ← mul_sub, abs_mul,
    abs_of_nonneg hw, Real.norm_eq_abs]

/-- **Subgoal**: f * piece a b is integrable once int |f| piece a b < infinity. -/
theorem integrable_mul_piece {f : Rd d → ℝ} (hf : Measurable f) (a b : Rd d)
    (hfi : ∫⁻ z, ‖f z‖ₑ * ENNReal.ofReal (piece a b z) ≠ ⊤) :
    Integrable (fun z => f z * piece a b z) := by
  refine ⟨(hf.mul (measurable_piece a b)).aestronglyMeasurable, ?_⟩
  show ∫⁻ z, ‖f z * piece a b z‖ₑ < ⊤
  simp_rw [enorm_mul, Real.enorm_eq_ofReal (piece_nonneg a b _)]
  exact hfi.lt_top

/-- **Subgoal**: |int f piece - int g piece| <= int |f - g| piece. -/
theorem abs_integral_mul_piece_sub_le' {f g : Rd d → ℝ} (hf : Measurable f) (hg : Measurable g)
    (a b : Rd d) (hfi : ∫⁻ z, ‖f z‖ₑ * ENNReal.ofReal (piece a b z) ≠ ⊤)
    (hfg : ∫⁻ z, ‖(f - g) z‖ₑ * ENNReal.ofReal (piece a b z) ≠ ⊤) :
    |(∫ z, f z * piece a b z) - ∫ z, g z * piece a b z| ≤
      (∫⁻ z, ‖(f - g) z‖ₑ * ENNReal.ofReal (piece a b z)).toReal := by
  have hIf := integrable_mul_piece hf a b hfi
  have hIfg := integrable_mul_piece (hf.sub hg) a b hfg
  have hIg : Integrable (fun z => g z * piece a b z) :=
    (hIf.sub hIfg).congr (Eventually.of_forall fun z => by simp only [Pi.sub_apply]; ring)
  have key : (∫ z, f z * piece a b z) - ∫ z, g z * piece a b z =
      ∫ z, (f - g) z * piece a b z :=
    (integral_sub hIf hIg).symm.trans
      (integral_congr_ae (Eventually.of_forall fun z => by simp only [Pi.sub_apply]; ring))
  rw [key, ← Real.norm_eq_abs]
  refine (norm_integral_le_lintegral_norm _).trans (le_of_eq ?_)
  congr 1
  refine lintegral_congr fun z => ?_
  rw [norm_mul, ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm,
    Real.norm_of_nonneg (piece_nonneg a b z)]

/-- **Subgoal**: |int_0^t f - int_0^t g| <= int_0^T |f - g| for t in [0, T]. -/
theorem abs_intervalIntegral_sub_le {f g : ℝ → ℝ} (hf : IntegrableOn f (Ioc 0 T))
    (hg : IntegrableOn g (Ioc 0 T)) {t : ℝ} (ht : t ∈ Icc 0 T)
    (hfin : ∫⁻ s in Ioc 0 T, ‖f s - g s‖ₑ ≠ ⊤) :
    |(∫ s in (0 : ℝ)..t, f s) - ∫ s in (0 : ℝ)..t, g s| ≤ (∫⁻ s in Ioc 0 T, ‖f s - g s‖ₑ).toReal := by
  rw [intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.1,
    ← integral_sub (hf.mono_set (Ioc_subset_Ioc_right ht.2)) (hg.mono_set (Ioc_subset_Ioc_right ht.2)),
    ← Real.norm_eq_abs]
  refine (norm_integral_le_lintegral_norm _).trans (ENNReal.toReal_mono hfin ?_)
  simp_rw [ofReal_norm]
  exact lintegral_mono_set (Ioc_subset_Ioc_right ht.2)

/-- **Subgoal** (Theorem 5.2, Appendix B, density step: the three convergences for h in L^r).
For 1 < r <= 2, mesh summability (16) with exponent r and h in L^r Borel, there is a polar set E
such that for x not in E, P_x-a.s., s -> h(B(s)) is integrable on (0, T], the occupation
sums of |h| are eventually finite, and, uniformly in
t in [0, T], (17) the occupation sums converge to d int_0^t h(B), (19) the right-endpoint Riemann
sums converge to int_0^t h(B), (20) the quadratic-variation-weighted sums converge to
d int_0^t h(B). Eq. (41) enters only through the hypothesis h41 : Eq41Statement d T (alternative
proof: eq_41_statement; original authors' proof: appendix_B_original.eq_41). -/
theorem exists_polar_ae_tendstoUniformlyOn_Lr (h41 : Eq41Statement d T) (hT : 0 < T) {r : ℝ} (hr1 : 1 < r)
    (hr2 : r ≤ 2) {π : ℕ → Partition T} (hπ : MeshSummable π r) {h : Rd d → ℝ}
    (hm : Measurable h) (hh : MemLp h (ENNReal.ofReal r)) :
    ∃ E : Set (Rd d), IsBrownianPolar d T E ∧ ∀ x ∉ E,
      ∀ᵐ ω ∂CanonicalWienerSpace.P (T := T) x,
        IntegrableOn (fun s => h (CanonicalWienerSpace.B s ω)) (Ioc 0 T) ∧
        (∀ᶠ n in atTop, ∑ i : Fin (π n).m, ∫⁻ z, ‖h z‖ₑ *
          ENNReal.ofReal (piece (CanonicalWienerSpace.B ((π n).left i) ω) (CanonicalWienerSpace.B ((π n).right i) ω) z) ≠ ⊤) ∧
        TendstoUniformlyOn (fun n t => ∑ i ∈ Finset.univ.filter (fun i => (π n).right i ≤ t),
            ∫ z, h z * piece (CanonicalWienerSpace.B ((π n).left i) ω) (CanonicalWienerSpace.B ((π n).right i) ω) z)
          (fun t => d * ∫ s in (0 : ℝ)..t, h (CanonicalWienerSpace.B s ω)) atTop (Icc 0 T) ∧
        TendstoUniformlyOn (fun n t => ∑ i ∈ Finset.univ.filter (fun i => (π n).right i ≤ t),
            ((π n).right i - (π n).left i) * h (CanonicalWienerSpace.B ((π n).right i) ω))
          (fun t => ∫ s in (0 : ℝ)..t, h (CanonicalWienerSpace.B s ω)) atTop (Icc 0 T) ∧
        TendstoUniformlyOn (fun n t => ∑ i ∈ Finset.univ.filter (fun i => (π n).right i ≤ t),
            ‖CanonicalWienerSpace.B ((π n).right i) ω - CanonicalWienerSpace.B ((π n).left i) ω‖ ^ 2 * h (CanonicalWienerSpace.B ((π n).right i) ω))
          (fun t => d * ∫ s in (0 : ℝ)..t, h (CanonicalWienerSpace.B s ω)) atTop (Icc 0 T) := by
  obtain ⟨hj, hjc, hjs, hjsum⟩ := exists_continuous_approx hr1.le hh
  have hr0 : 0 < r := by linarith
  have hjm : ∀ j, Measurable (hj j) := fun j => (hjc j).measurable
  have hdm : ∀ j, Measurable (h - hj j) := fun j => hm.sub (hjm j)
  have hdL : ∀ j, MemLp (h - hj j) (ENNReal.ofReal r) := fun j =>
    hh.sub ((hjc j).memLp_of_hasCompactSupport (hjs j))
  have hjr : ∀ j, ∫⁻ z, ‖h z - hj j z‖ₑ ^ r ≠ ⊤ := fun j =>
    ne_top_of_le_ne_top hjsum (ENNReal.le_tsum (f := fun j => ∫⁻ z, ‖h z - hj j z‖ₑ ^ r) j)
  set CHL : ℝ≥0∞ := ENNReal.ofReal r * (2 * (2 ^ d) ^ 2) * (2 ^ (r - 1) / ENNReal.ofReal (r - 1))
    with hCHLdef
  have hCHL : CHL ≠ ⊤ := by
    refine ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by finiteness)) ?_
    exact (ENNReal.div_lt_top (ENNReal.rpow_ne_top_of_nonneg (by linarith) (by simp))
      (by simp; linarith)).ne
  have hMr : ∀ j, ∫⁻ z, localMaximalFunction.full (h - hj j) z ^ r ≤
      CHL * ∫⁻ z, ‖h z - hj j z‖ₑ ^ r :=
    fun j => hardyLittlewood.lintegral_rpow_le_full (hdm j) hr1
  have hMr' : ∀ j, ∫⁻ z, localMaximalFunction.full (h - hj j) z ^ r ≠ ⊤ := fun j =>
    ne_top_of_le_ne_top (ENNReal.mul_ne_top hCHL (hjr j)) (hMr j)
  have hMsum : ∑' j, ∫⁻ z, localMaximalFunction.full (h - hj j) z ^ r ≠ ⊤ := by
    refine ne_top_of_le_ne_top (ENNReal.mul_ne_top hCHL hjsum) ?_
    rw [← ENNReal.tsum_mul_left]
    exact ENNReal.tsum_le_tsum hMr
  have hhr : ∫⁻ z, ‖h z‖ₑ ^ r ≠ ⊤ := lintegral_enorm_rpow_ne_top hr0 hh
  have hMh : ∫⁻ z, localMaximalFunction.full h z ^ r ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top hCHL hhr) (hardyLittlewood.lintegral_rpow_le_full hm hr1)
  obtain ⟨E1, hE1, H1⟩ := exists_polar_ae_tendsto_timeIntegral_zero hT hr1.le
    (f := fun j z => ‖h z - hj j z‖ₑ) (fun j => (hdm j).enorm) hjsum
  obtain ⟨E2, hE2, H2⟩ := exists_polar_ae_tendsto_timeIntegral_zero hT hr1.le
    (f := fun j => localMaximalFunction.full (h - hj j))
    (fun j => localMaximalFunction.measurable_full _) hMsum
  obtain ⟨C1, hC1, Q1⟩ := eq_41_occupation_of h41 hT
  obtain ⟨C2, hC2, Q2⟩ := eq_41_time_of h41 hT
  obtain ⟨C3, hC3, Q3⟩ := eq_41_qv_of h41 hT
  choose E3 hE3 H3 using fun j => Q1 hr1 hr2 π hπ (hdm j) (hdL j)
  choose E4 hE4 H4 using fun j => Q2 hr1 hr2 π hπ (hdm j) (hdL j)
  choose E5 hE5 H5 using fun j => Q3 hr1 hr2 π hπ (hdm j) (hdL j)
  obtain ⟨E6, hE6, H6⟩ := Q1 hr1 hr2 π hπ hm hh
  obtain ⟨E7, hE7, H7⟩ := exists_polar_ae_setLIntegral_lt_top hT hr1.le
    (G := fun z => ‖h z‖ₑ) hm.enorm hhr
  choose E8 hE8 H8 using fun j => exists_polar_ae_setLIntegral_lt_top hT hr1.le
    (G := localMaximalFunction.full (h - hj j)) (localMaximalFunction.measurable_full _) (hMr' j)
  obtain ⟨E9, hE9, H9⟩ := exists_polar_ae_setLIntegral_lt_top hT hr1.le
    (G := localMaximalFunction.full h) (localMaximalFunction.measurable_full _) hMh
  choose E10 hE10 H10 using fun j => exists_polar_ae_setLIntegral_lt_top hT hr1.le
    (G := fun z => ‖h z - hj j z‖ₑ) (hdm j).enorm (hjr j)
  refine ⟨E1 ∪ E2 ∪ (⋃ j, E3 j) ∪ (⋃ j, E4 j) ∪ (⋃ j, E5 j) ∪ E6 ∪ E7 ∪ (⋃ j, E8 j) ∪ E9 ∪
    (⋃ j, E10 j), ?_, ?_⟩
  · refine isBrownianPolar_union (isBrownianPolar_union (isBrownianPolar_union
      (isBrownianPolar_union (isBrownianPolar_union (isBrownianPolar_union (isBrownianPolar_union
      (isBrownianPolar_union (isBrownianPolar_union hE1 hE2) (IsBrownianPolar.iUnion hE3))
      (IsBrownianPolar.iUnion hE4)) (IsBrownianPolar.iUnion hE5)) hE6) hE7)
      (IsBrownianPolar.iUnion hE8)) hE9) (IsBrownianPolar.iUnion hE10)
  intro x hx
  simp only [mem_union, mem_iUnion, not_or, not_exists] at hx
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hx1, hx2⟩, hx3⟩, hx4⟩, hx5⟩, hx6⟩, hx7⟩, hx8⟩, hx9⟩, hx10⟩ := hx
  have hsm := hπ.summable_mesh hr1 hr2
  filter_upwards [H1 x hx1, H2 x hx2, ae_all_iff.2 fun j => H3 j x (hx3 j),
    ae_all_iff.2 fun j => H4 j x (hx4 j), ae_all_iff.2 fun j => H5 j x (hx5 j), H6 x hx6, H7 x hx7,
    ae_all_iff.2 fun j => H8 j x (hx8 j), H9 x hx9, ae_all_iff.2 fun j => H10 j x (hx10 j),
    ae_all_iff.2 fun j => ae_tendstoUniformlyOn_continuous hT hsm (hjc j) x]
    with ω h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 hS
  have hpath : AEMeasurable (fun s => CanonicalWienerSpace.B s ω) (volume.restrict (Ioc 0 T)) :=
    ((continuousOn_path ω).mono Ioc_subset_Icc_self).aemeasurable measurableSet_Ioc
  have hIh : IntegrableOn (fun s => h (CanonicalWienerSpace.B s ω)) (Ioc 0 T) :=
    ⟨(hm.comp_aemeasurable hpath).aestronglyMeasurable, h7⟩
  have hId : ∀ j, IntegrableOn (fun s => h (CanonicalWienerSpace.B s ω) - hj j (CanonicalWienerSpace.B s ω)) (Ioc 0 T) :=
    fun j => ⟨((hdm j).comp_aemeasurable hpath).aestronglyMeasurable, h10 j⟩
  have hIj : ∀ j, IntegrableOn (fun s => hj j (CanonicalWienerSpace.B s ω)) (Ioc 0 T) := fun j =>
    (hIh.sub (hId j)).congr_fun (fun s _ => by simp only [Pi.sub_apply]; ring) measurableSet_Ioc
  set cT : ℕ → ℝ := fun j => (∫⁻ s in Ioc 0 T, ‖h (CanonicalWienerSpace.B s ω) - hj j (CanonicalWienerSpace.B s ω)‖ₑ).toReal
    with hcTdef
  have hcT : Tendsto cT atTop (𝓝 0) := by
    have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h1
    simpa [Function.comp_def] using this
  have hG : ∀ j, ∀ t ∈ Icc 0 T, |(∫ s in (0 : ℝ)..t, h (CanonicalWienerSpace.B s ω)) -
      ∫ s in (0 : ℝ)..t, hj j (CanonicalWienerSpace.B s ω)| ≤ cT j :=
    fun j t ht => abs_intervalIntegral_sub_le hIh (hIj j) ht (h10 j).ne
  have hGd : ∀ j, ∀ t ∈ Icc 0 T, |(d : ℝ) * (∫ s in (0 : ℝ)..t, h (CanonicalWienerSpace.B s ω)) -
      (d : ℝ) * ∫ s in (0 : ℝ)..t, hj j (CanonicalWienerSpace.B s ω)| ≤ d * cT j := by
    intro j t ht
    rw [← mul_sub, abs_mul, Nat.abs_cast]
    exact mul_le_mul_of_nonneg_left (hG j t ht) (Nat.cast_nonneg _)
  have hcTd : Tendsto (fun j => (d : ℝ) * cT j) atTop (𝓝 0) := by
    simpa using hcT.const_mul (d : ℝ)
  have hA0 : ∀ C : ℝ≥0∞, C ≠ ⊤ → Tendsto (fun j => C * ∫⁻ s in Ioc 0 T,
      localMaximalFunction.full (h - hj j) (CanonicalWienerSpace.B s ω)) atTop (𝓝 0) := fun C hC => by
    simpa using ENNReal.Tendsto.const_mul h2 (Or.inr hC)
  have hAf : ∀ C : ℝ≥0∞, C ≠ ⊤ → ∀ j, C * ∫⁻ s in Ioc 0 T,
      localMaximalFunction.full (h - hj j) (CanonicalWienerSpace.B s ω) ≠ ⊤ := fun C hC j =>
    ENNReal.mul_ne_top hC (h8 j).ne
  have hYh : ∀ᶠ n in atTop, ∑ i : Fin (π n).m, ∫⁻ z, ‖h z‖ₑ *
      ENNReal.ofReal (piece (CanonicalWienerSpace.B ((π n).left i) ω) (CanonicalWienerSpace.B ((π n).right i) ω) z) ≠ ⊤ :=
    (eventually_lt_of_limsup_lt (h6.trans_lt (ENNReal.mul_lt_top hC1.lt_top h9))).mono
      fun n hn => hn.ne_top
  refine ⟨hIh, hYh, ?_, ?_, ?_⟩
  · refine tendstoUniformlyOn_of_approx_limsup (fun j => (hS j).1) (hAf C1 hC1) (hA0 C1 hC1) h3
      ?_ hcTd hGd
    intro j
    filter_upwards [hYh] with n hn hY t _
    refine abs_sum_filter_sub_le _ _ _ _ (fun i => ?_) hY
    exact abs_integral_mul_piece_sub_le' hm (hjm j) _ _
      (ENNReal.sum_ne_top.1 hn i (Finset.mem_univ i)) (ENNReal.sum_ne_top.1 hY i (Finset.mem_univ i))
  · refine tendstoUniformlyOn_of_approx_limsup (fun j => (hS j).2.1) (hAf C2 hC2) (hA0 C2 hC2) h4
      ?_ hcT hG
    intro j
    exact Eventually.of_forall fun n hY t _ => abs_sum_filter_sub_le _ _ _ _
      (fun i => abs_mul_sub_mul_le (sub_nonneg.2 ((π n).left_lt_right i).le) _ _) hY
  · refine tendstoUniformlyOn_of_approx_limsup (fun j => (hS j).2.2) (hAf C3 hC3) (hA0 C3 hC3) h5
      ?_ hcTd hGd
    intro j
    exact Eventually.of_forall fun n hY t _ => abs_sum_filter_sub_le _ _ _ _
      (fun i => abs_mul_sub_mul_le (by positivity) _ _) hY

end appendix_B

end WeakPathwiseIto
