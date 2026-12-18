/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache-2.0 license as described in file LICENSE.
-/
module

public import Mathlib
public import WeakPathwiseIto.Occupation.OccupationSeminorm
public import WeakPathwiseIto.Appendix.AppendixBLr

/-!
# Theorem 5.2 (v3), Appendix B: localization to L^p_loc and eq. (18) (alternative proof)

For h in L^p_loc (every truncation h 1_{closedBall 0 R} in L^p), r = min(p, 2): each truncation
lies in L^r (finite-measure support), AppendixBLr applies to every h_R (R in N), and since the
Brownian path is bounded on [0, T] and its increments eventually have size at most 1, all sums
and time integrals for h coincide (eventually in n) with those for h_{R+1}. Eq. (18) then
follows from (17) at t = T applied to |h|.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
open WeakPathwiseIto.discreteOccupationDensity

namespace WeakPathwiseIto

namespace appendix_B

variable {d : ℕ} {T : ℝ}

/-- **Subgoal** (Theorem 5.2, localization): the three convergences of AppendixBLr for
h in L^p_loc, 1 < p, under eq. (16) with r = min(p, 2), given eq. (41) in the form Eq41Statement d T. -/
theorem exists_polar_ae_tendstoUniformlyOn_loc (h41 : Eq41Statement d T) (hT : 0 < T) {p : ℝ} (hp : 1 < p)
    {π : ℕ → Partition T} (hπ : MeshSummable π (min p 2)) {h : Rd d → ℝ} (hm : Measurable h)
    (hh : ∀ R : ℝ, MemLp ((Metric.closedBall (0 : Rd d) R).indicator h) (ENNReal.ofReal p)) :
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
  have hr1 : 1 < min p 2 := lt_min hp one_lt_two
  have hr2 : min p 2 ≤ 2 := min_le_right _ _
  have hR : ∀ R : ℕ, MemLp ((Metric.closedBall (0 : Rd d) R).indicator h)
      (ENNReal.ofReal (min p 2)) := fun R =>
    (hh R).mono_exponent_of_measure_support_ne_top (fun x hx => indicator_of_notMem hx _)
      measure_closedBall_lt_top.ne (ENNReal.ofReal_le_ofReal (min_le_left _ _))
  choose E hE H using fun R : ℕ => exists_polar_ae_tendstoUniformlyOn_Lr h41 hT hr1 hr2 hπ
    (hm.indicator Metric.isClosed_closedBall.measurableSet) (hR R)
  refine ⟨⋃ R, E R, IsBrownianPolar.iUnion hE, fun x hx => ?_⟩
  simp only [mem_iUnion, not_exists] at hx
  filter_upwards [ae_all_iff.2 fun R => H R x (hx R)] with ω hω
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (continuousOn_path ω)
  set R0 : ℕ := ⌈C⌉₊ with hR0def
  have hR0 : ∀ s ∈ Icc 0 T, ‖CanonicalWienerSpace.B s ω‖ ≤ R0 := fun s hs => (hC s hs).trans (Nat.le_ceil C)
  obtain ⟨hI, hY, h17, h19, h20⟩ := hω (R0 + 1)
  set hR' := (Metric.closedBall (0 : Rd d) ((R0 + 1 : ℕ) : ℝ)).indicator h with hR'def
  have hmemR : ∀ z : Rd d, ‖z‖ ≤ R0 + 1 → hR' z = h z := fun z hz =>
    indicator_of_mem (mem_closedBall_zero_iff.2 (by push_cast; exact hz)) _
  have hpt : ∀ s ∈ Icc 0 T, hR' (CanonicalWienerSpace.B s ω) = h (CanonicalWienerSpace.B s ω) := fun s hs =>
    hmemR _ ((hR0 s hs).trans (by linarith))
  have hright : ∀ n (i : Fin (π n).m), (π n).right i ∈ Icc 0 T := fun n i => (π n).t_mem _
  have hleft : ∀ n (i : Fin (π n).m), (π n).left i ∈ Icc 0 T := fun n i => (π n).t_mem _
  have hosc : ∀ᶠ n in atTop, ∀ i : Fin (π n).m,
      ‖CanonicalWienerSpace.B ((π n).right i) ω - CanonicalWienerSpace.B ((π n).left i) ω‖ ≤ 1 := by
    have huc := isCompact_Icc.uniformContinuousOn_of_continuous (continuousOn_path ω)
    rw [Metric.uniformContinuousOn_iff] at huc
    obtain ⟨δ, hδ, hδ'⟩ := huc 1 one_pos
    filter_upwards [(tendsto_mesh_of_meshSummable hπ hr1 hr2).eventually (gt_mem_nhds hδ)]
      with n hn i
    have hlt := hδ' _ (hright n i) _ (hleft n i) (by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 ((π n).left_lt_right i).le)]
      exact lt_of_le_of_lt ((π n).gap_le_mesh i) hn)
    rw [dist_eq_norm] at hlt
    exact hlt.le
  have hpiece : ∀ᶠ n in atTop, ∀ (i : Fin (π n).m) (z : Rd d),
      piece (CanonicalWienerSpace.B ((π n).left i) ω) (CanonicalWienerSpace.B ((π n).right i) ω) z ≠ 0 → hR' z = h z := by
    filter_upwards [hosc] with n hn i z hz
    have hzm : z ∈ incrementBall (CanonicalWienerSpace.B ((π n).left i) ω) (CanonicalWienerSpace.B ((π n).right i) ω) := by
      by_contra hc
      exact hz (piece_eq_zero_of_notMem hc)
    have h1 := norm_sub_right_le_of_mem hzm
    have h2 := hR0 _ (hright n i)
    have h3 := hn i
    refine hmemR z ?_
    calc ‖z‖ ≤ ‖z - CanonicalWienerSpace.B ((π n).right i) ω‖ + ‖CanonicalWienerSpace.B ((π n).right i) ω‖ := norm_le_norm_sub_add _ _
      _ ≤ 1 + R0 := add_le_add (h1.trans h3) h2
      _ = R0 + 1 := add_comm _ _
  have hint : ∀ t ∈ Icc 0 T, (∫ s in (0 : ℝ)..t, hR' (CanonicalWienerSpace.B s ω)) =
      ∫ s in (0 : ℝ)..t, h (CanonicalWienerSpace.B s ω) := fun t ht =>
    intervalIntegral.integral_congr fun s hs => by
      rw [uIcc_of_le ht.1] at hs
      exact hpt s ⟨hs.1, hs.2.trans ht.2⟩
  refine ⟨hI.congr_fun (fun s hs => hpt s (Ioc_subset_Icc_self hs)) measurableSet_Ioc, ?_, ?_, ?_, ?_⟩
  · filter_upwards [hY, hpiece] with n hn hp'
    refine ne_of_eq_of_ne (Finset.sum_congr rfl fun i _ => lintegral_congr fun z => ?_).symm hn
    by_cases hz : piece (CanonicalWienerSpace.B ((π n).left i) ω) (CanonicalWienerSpace.B ((π n).right i) ω) z = 0
    · rw [hz]; simp
    · rw [hp' i z hz]
  · refine (h17.congr ?_).congr_right fun t ht => by simp only [hint t ht]
    filter_upwards [hpiece] with n hn t _
    refine Finset.sum_congr rfl fun i _ => integral_congr_ae (Eventually.of_forall fun z => ?_)
    by_cases hz : piece (CanonicalWienerSpace.B ((π n).left i) ω) (CanonicalWienerSpace.B ((π n).right i) ω) z = 0
    · simp only [hz, mul_zero]
    · simp only [hn i z hz]
  · refine (h19.congr (Eventually.of_forall fun n t _ => ?_)).congr_right
      fun t ht => by simp only [hint t ht]
    exact Finset.sum_congr rfl fun i _ => by simp only [hpt _ (hright n i)]
  · refine (h20.congr (Eventually.of_forall fun n t _ => ?_)).congr_right
      fun t ht => by simp only [hint t ht]
    exact Finset.sum_congr rfl fun i _ => by simp only [hpt _ (hright n i)]

/-- **Subgoal** (eq. (18) from (17) at t = T): if the occupation sums of |h| are eventually
finite and their real values converge to L, then the occupation seminorm of h is L. -/
theorem occupationSeminorm_eq_of_tendsto {π : ℕ → Partition T} {ω : ℝ → Rd d} {h : Rd d → ℝ}
    (hm : Measurable h) {L : ℝ}
    (hfin : ∀ᶠ n in atTop, ∑ i : Fin (π n).m, ∫⁻ z, ‖h z‖ₑ *
      ENNReal.ofReal (piece (ω ((π n).left i)) (ω ((π n).right i)) z) ≠ ⊤)
    (hlim : Tendsto (fun n => ∑ i : Fin (π n).m,
      ∫ z, |h z| * piece (ω ((π n).left i)) (ω ((π n).right i)) z) atTop (𝓝 L)) :
    occupationSeminorm π ω h = ENNReal.ofReal L := by
  have hL : ∀ n, ∫⁻ x, ‖h x‖ₑ * ENNReal.ofReal (discreteOccupationDensity (π n) ω x) =
      ∑ i : Fin (π n).m, ∫⁻ z, ‖h z‖ₑ *
        ENNReal.ofReal (piece (ω ((π n).left i)) (ω ((π n).right i)) z) := by
    intro n
    rw [← lintegral_finsetSum (f := fun i z => ‖h z‖ₑ *
      ENNReal.ofReal (piece (ω ((π n).left i)) (ω ((π n).right i)) z)) _ fun i _ =>
      hm.enorm.mul (measurable_piece _ _).ennreal_ofReal]
    refine lintegral_congr fun z => ?_
    unfold discreteOccupationDensity
    rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => piece_nonneg _ _ _), Finset.mul_sum]
  have hreal : ∀ n (i : Fin (π n).m), ∫ z, |h z| * piece (ω ((π n).left i)) (ω ((π n).right i)) z =
      (∫⁻ z, ‖h z‖ₑ * ENNReal.ofReal (piece (ω ((π n).left i)) (ω ((π n).right i)) z)).toReal := by
    intro n i
    rw [integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall fun z => mul_nonneg (abs_nonneg _) (piece_nonneg _ _ _))
      ((hm.abs.mul (measurable_piece _ _)).aestronglyMeasurable)]
    congr 1
    refine lintegral_congr fun z => ?_
    rw [ENNReal.ofReal_mul (abs_nonneg _), Real.enorm_eq_ofReal_abs]
  unfold occupationSeminorm
  simp_rw [hL]
  refine Tendsto.limsup_eq ((ENNReal.tendsto_ofReal hlim).congr' ?_)
  filter_upwards [hfin] with n hn
  rw [Finset.sum_congr rfl fun i _ => hreal n i,
    ← ENNReal.toReal_sum (fun i _ => ENNReal.sum_ne_top.1 hn i (Finset.mem_univ i)),
    ENNReal.ofReal_toReal hn]

end appendix_B

end WeakPathwiseIto
