/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache-2.0 license as described in file LICENSE.
-/
module

public import Mathlib
public import WeakPathwiseIto.Stochastic.BrownianIncrements
public import WeakPathwiseIto.Main.ItoL2Theory
public import WeakPathwiseIto.Main.ItoRiemannSum
public import WeakPathwiseIto.Main.PartitionEta
public import WeakPathwiseIto.Appendix.LemmaA1
public import WeakPathwiseIto.Appendix.HeatKernel
public import WeakPathwiseIto.Sobolev.IsWeakGradient
public import WeakPathwiseIto.Main.Theorem51Steps
public import WeakPathwiseIto.Smooth.FollmerIntegral
public import WeakPathwiseIto.Stochastic.BrownianLaw
public import WeakPathwiseIto.Appendix.BrownianQuadraticVariation
public import WeakPathwiseIto.Main.Theorem51
public import WeakPathwiseIto.Main.WeakPathwiseIntegral
public import WeakPathwiseIto.Main.WeakCovariation
public import WeakPathwiseIto.Sobolev.PreciseRepresentative
public import WeakPathwiseIto.Sobolev.IsLebesguePoint

/-! # Itô Riemann sums and L² Itô integrals (infrastructure for Proposition 5.4)

Formerly `Main/Proposition53Proof.lean` (v2 Proposition 5.3); namespace `brownianIto`. The step labels
A–E below are those of the v2 proof of Proposition 5.3; v3 Proposition 5.4 uses the Riemann-sum / BDG /
Lipschitz-integrand parts (steps D and E).

* **Step C** (subsequence and polar set): the deterministic subsequence with
  `∑_m ‖∇F_m - ∇F‖²_{L²(B_R)} < ∞` for every `R`; `H_R`, `G_R ∈ L¹`; the polar sets `E_R^1`,
  `E_R^2` from v3 Lemma A.1 (v2 Lemma B.1); `E E∫_0^{T∧τ_R}|∇F(B)|² < ∞`; existence of the local integral `J`.
* **Step D** (Riemann sums): `S_n^m` is the elementary integral of `∇F_m(B(η_n))`; BDG (`p = 2`);
  `E sup|S_n^m - J_m|² ≤ C_{d,T} ‖∇²F_m‖²_∞ |π_n|`; `∑_n |π_n| < ∞` (v3: implied by eq. (16); v2: Assumption 2); Tonelli;
  `sup|D_m^R| → 0` a.s. via `H_R`; `τ_R > T` for some `R`.
* **Step E**: assembly of the v2 `proposition_5_3` (removed in v3; the Lipschitz-gradient lemma below is kept). -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Set ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace

namespace WeakPathwiseIto

namespace brownianIto

variable {d : ℕ} {T : ℝ}

/-- **Subgoal** (Itô infrastructure for Prop. 5.4, step D, Burkholder–Davis–Gundy inequality, `p = 2`): there is a universal constant
`C` such that for every `L²` stochastic integral process `I(t) = ∫_0^t H dB`, `t ∈ [0, T]`, with
continuous paths, `E sup_{t ≤ T} |I(t)|² ≤ C E ∫_0^T |H(s)|² ds`. -/
theorem bdg_two : ∃ C : ℝ≥0, ∀ (x : Rd d) (H : ℝ → CanonicalWienerSpace d T → Rd d)
    (I : ℝ → CanonicalWienerSpace d T → ℝ),
    (∀ t ∈ Icc 0 T, IsL2ItoIntegral x H t (I t)) →
    (∀ᵐ ω ∂CanonicalWienerSpace.P (T := T) x, ContinuousOn (fun t => I t ω) (Icc 0 T)) →
    ∫⁻ ω, (⨆ t ∈ Icc 0 T, ‖I t ω‖ₑ ^ 2) ∂CanonicalWienerSpace.P (T := T) x ≤
      C * ∫⁻ ω, (∫⁻ u in Ioc 0 T, ‖H u ω‖ₑ ^ 2) ∂CanonicalWienerSpace.P (T := T) x := by
  refine ⟨4, fun x H I hI hc => ?_⟩
  simpa using itoL2.lintegral_sup_sq_le x hI hc

/-- **Subgoal** (Itô infrastructure for Prop. 5.4, step C, the path through the clamp to `[0, T]`): for `u ≥ 0`,
`B(u) = ω(proj_{[0,T]} u)` when `u ≤ T`, and `B(u) = 0` otherwise. -/
theorem path_eq_ite (hT : 0 ≤ T) {u : ℝ} (hu : 0 ≤ u) (ω : CanonicalWienerSpace d T) :
    CanonicalWienerSpace.path ω u = if u ≤ T then ω (Set.projIcc 0 T hT u) else 0 := by
  unfold CanonicalWienerSpace.path CanonicalWienerSpace.B
  by_cases h : u ≤ T
  · rw [dite_eq_left ⟨hu, h⟩, ite_eq_left h, Set.projIcc_of_mem hT ⟨hu, h⟩]
  · rw [dite_eq_right fun h' => h h'.2, ite_eq_right h]

/-- **Subgoal** (Itô infrastructure for Prop. 5.4, step C, joint measurability of the clamped path, Carathéodory): for `r ≥ 0`,
`(u, ω) ↦ ω(proj_{[0,T]} u)` on `[0, r] × Ω` is `𝔅([0, r]) ⊗ 𝓕_r`-measurable: it is continuous in
`u` and `𝓕_r`-measurable in `ω` (`measurable_uncurry_of_continuous_of_measurable`). -/
theorem measurable_projIcc_eval_prod (hT : 0 ≤ T) {r : ℝ} (hr : 0 ≤ r) :
    Measurable[MeasurableSpace.prod (inferInstance : MeasurableSpace (Icc (0 : ℝ) r))
      (IsItoIntegral.naturalSigma d T r)]
      (fun p : Icc (0 : ℝ) r × CanonicalWienerSpace d T => p.2 (Set.projIcc 0 T hT (p.1 : ℝ))) := by
  have hmeas : ∀ i : Icc (0 : ℝ) r, Measurable[IsItoIntegral.naturalSigma d T r]
      (fun ω : CanonicalWienerSpace d T => ω (Set.projIcc 0 T hT (i : ℝ))) := by
    intro i
    have hp : ((Set.projIcc 0 T hT (i : ℝ) : Icc (0 : ℝ) T) : ℝ) ≤ r := by
      rw [Set.coe_projIcc]
      exact max_le hr ((min_le_right _ _).trans i.2.2)
    have h := itoL2.measurable_path_naturalSigma (d := d) (T := T)
      (Set.projIcc 0 T hT (i : ℝ)).2.1 hp
    have he : (fun ω : CanonicalWienerSpace d T =>
        CanonicalWienerSpace.path ω ((Set.projIcc 0 T hT (i : ℝ) : Icc (0 : ℝ) T) : ℝ)) =
        fun ω => ω (Set.projIcc 0 T hT (i : ℝ)) := by
      funext ω
      unfold CanonicalWienerSpace.path CanonicalWienerSpace.B
      rw [dite_eq_left_of_eq_true (eq_true (Set.projIcc 0 T hT (i : ℝ)).2)]
    rwa [he] at h
  exact @measurable_uncurry_of_continuous_of_measurable _ _ (Icc (0 : ℝ) r) _ _ _ _ _ _ _ _ _
    (IsItoIntegral.naturalSigma d T r)
    (fun (i : Icc (0 : ℝ) r) (ω : CanonicalWienerSpace d T) => ω (Set.projIcc 0 T hT (i : ℝ)))
    (fun ω => ω.continuous.comp (continuous_projIcc.comp continuous_subtype_val)) hmeas

/-- **Subgoal** (Itô infrastructure for Prop. 5.4, step C, joint measurability of `B`, piecewise): for `r ≥ 0`, `(u, ω) ↦ B(u)(ω)` on
`[0, r] × Ω` is `𝔅([0, r]) ⊗ 𝓕_r`-measurable: glue `ω(proj u)` on `{u ≤ T}` with `0` on
`{u > T}` (and `B ≡ 0` when `T < 0`). -/
theorem measurable_path_prod {r : ℝ} (hr : 0 ≤ r) :
    Measurable[MeasurableSpace.prod (inferInstance : MeasurableSpace (Icc (0 : ℝ) r))
      (IsItoIntegral.naturalSigma d T r)]
      (fun p : Icc (0 : ℝ) r × CanonicalWienerSpace d T => CanonicalWienerSpace.path p.2 p.1) := by
  let _ : MeasurableSpace (Icc (0 : ℝ) r × CanonicalWienerSpace d T) :=
    MeasurableSpace.prod inferInstance (IsItoIntegral.naturalSigma d T r)
  rcases lt_or_ge T 0 with hT | hT
  · -- `Ω` has no times when `T < 0`, so `B ≡ 0`
    have he : (fun p : Icc (0 : ℝ) r × CanonicalWienerSpace d T =>
        CanonicalWienerSpace.path p.2 p.1) = fun _ => 0 := by
      funext p
      unfold CanonicalWienerSpace.path CanonicalWienerSpace.B
      exact dite_eq_right_iff.2 fun h => absurd (h.1.trans h.2) (not_le.2 hT)
    rw [he]
    exact measurable_const
  have he : (fun p : Icc (0 : ℝ) r × CanonicalWienerSpace d T =>
      CanonicalWienerSpace.path p.2 p.1) = fun p =>
        if (p.1 : ℝ) ≤ T then p.2 (Set.projIcc 0 T hT (p.1 : ℝ)) else 0 := by
    funext p
    exact path_eq_ite hT p.1.2.1 p.2
  rw [he]
  refine Measurable.ite ?_ (measurable_projIcc_eval_prod hT hr) measurable_const
  exact measurableSet_le (measurable_subtype_coe.comp measurable_fst) measurable_const

/-- **Subgoal** (Itô infrastructure for Prop. 5.4, step C, `G(B)` is progressive): for Borel `G`, `(u, ω) ↦ G(B(u)(ω))` is
progressive (compose the jointly measurable `measurable_path_prod` with `G`). -/
theorem isProgressive_comp_path_of_measurable {G : Rd d → Rd d} (hG : Measurable G) :
    IsProgressive (fun u (ω : CanonicalWienerSpace d T) => G (CanonicalWienerSpace.path ω u)) := by
  exact fun _ hr => hG.comp (measurable_path_prod hr)

/-- **Subgoal** (Itô infrastructure for Prop. 5.4, step D, the integrand `g(B(η(u)))` is the elementary integrand on the grid of
`π`): for each path, `elementaryValue π.t (g(B(t_j)))` agrees with `g(B(η(u)))` for a.e.
`u ∈ (0, T]` (they differ only at grid points). -/
theorem elementaryValue_eta_ae_eq (π : Partition T) (g : Rd d → Rd d)
    (ω : CanonicalWienerSpace d T) :
    ∀ᵐ u ∂(volume.restrict (Ioc 0 T)), IsItoIntegral.elementaryValue π.t
        (fun j ω => g (CanonicalWienerSpace.path ω (π.t j.castSucc))) u ω =
      g (CanonicalWienerSpace.path ω (π.eta u)) := by
  have hfin : ∀ᵐ u ∂(volume.restrict (Ioc 0 T)), u ∉ range π.t :=
    ae_restrict_of_ae ((Set.finite_range π.t).countable.ae_notMem volume)
  filter_upwards [hfin, ae_restrict_mem measurableSet_Ioc] with u hu huI
  have huT : u ∈ Ico 0 T := ⟨huI.1.le, lt_of_le_of_ne huI.2 fun h =>
    hu ⟨Fin.last _, by rw [π.t_last, h]⟩⟩
  obtain ⟨i, hi⟩ := π.exists_mem_Ico huT
  have hiu : u ∈ Ioc (π.t i.castSucc) (π.t i.succ) :=
    ⟨lt_of_le_of_ne hi.1 fun h => hu ⟨_, h⟩, hi.2.le⟩
  rw [π.eta_of_mem_Ico hi]
  unfold IsItoIntegral.elementaryValue
  rw [Finset.sum_eq_single i]
  · rw [indicator_of_mem hiu]; rfl
  · intro j _ hji
    refine indicator_of_notMem (fun hj => π.cells_disjoint hji.symm hi ?_) _
    exact ⟨hj.1.le, lt_of_le_of_ne hj.2 fun h => hu ⟨_, h.symm⟩⟩
  · simp

/-- **Subgoal** (Itô infrastructure for Prop. 5.4, step D, `g(B(η(u)))` is progressive) for continuous `g` (`η(u) ≤ u`). -/
theorem isProgressive_comp_eta (π : Partition T) {g : Rd d → Rd d} (hg : Continuous g) :
    IsProgressive (fun u (ω : CanonicalWienerSpace d T) =>
      g (CanonicalWienerSpace.path ω (π.eta u))) := by
  have := @itoL2.measurable_path_naturalSigma
  classical
  intro r hr
  let _ : MeasurableSpace (Icc (0 : ℝ) r × CanonicalWienerSpace d T) :=
    MeasurableSpace.prod inferInstance (IsItoIntegral.naturalSigma d T r)
  set S : Finset ℝ := insert 0 (Finset.univ.image π.left) with hS
  have hS0 : ∀ v ∈ S, 0 ≤ v := by
    intro v hv
    rcases Finset.mem_insert.1 hv with h | h
    · exact h.ge
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 h
      exact (π.t_mem _).1
  have hnot : ∀ u, (¬ ∃ i : Fin π.m, u ∈ Ico (π.left i) (π.right i)) → π.eta u = 0 := by
    intro u hu
    unfold Partition.eta
    exact Finset.sum_eq_zero fun i _ => indicator_of_notMem (fun h => hu ⟨i, h⟩) _
  have hmemS : ∀ u, π.eta u ∈ S := by
    intro u
    by_cases h : ∃ i : Fin π.m, u ∈ Ico (π.left i) (π.right i)
    · obtain ⟨i, hi⟩ := h
      rw [π.eta_of_mem_Ico hi]
      exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ i))
    · rw [hnot u h]; exact Finset.mem_insert_self _ _
  have hle : ∀ u, 0 ≤ u → π.eta u ≤ u := by
    intro u hu
    by_cases h : ∃ i : Fin π.m, u ∈ Ico (π.left i) (π.right i)
    · obtain ⟨i, hi⟩ := h
      exact (π.eta_le_of_mem_Ico hi).1
    · rw [hnot u h]; exact hu
  have hrep : (fun p : Icc (0 : ℝ) r × CanonicalWienerSpace d T =>
      g (CanonicalWienerSpace.path p.2 (π.eta p.1))) =
      fun p => ∑ v ∈ S, if π.eta p.1 = v then g (CanonicalWienerSpace.path p.2 v) else 0 := by
    funext p
    rw [Finset.sum_ite_eq, ite_eq_left (hmemS _)]
  rw [hrep]
  refine Finset.measurable_fun_sum _ fun v hv => ?_
  by_cases hvr : v ≤ r
  · have hs : MeasurableSet {p : Icc (0 : ℝ) r × CanonicalWienerSpace d T | π.eta p.1 = v} :=
      (measurableSet_singleton v).preimage
        (π.measurable_eta.comp (measurable_subtype_coe.comp measurable_fst))
    exact Measurable.ite hs (hg.measurable.comp
      ((itoL2.measurable_path_naturalSigma (hS0 v hv) hvr).comp measurable_snd)) measurable_const
  · have h0 : (fun p : Icc (0 : ℝ) r × CanonicalWienerSpace d T =>
        if π.eta p.1 = v then g (CanonicalWienerSpace.path p.2 v) else 0) = fun _ => 0 := by
      funext p
      rw [ite_eq_right]
      intro h
      exact hvr (h ▸ (hle _ p.1.2.1).trans p.1.2.2)
    rw [h0]; exact measurable_const

/-- **Subgoal** (Itô infrastructure for Prop. 5.4, step D, `S` as an elementary integral): the Itô Riemann sum is the elementary
integral on the grid `min(t_j, t)` with coefficients `g(B(t_j))`. -/
theorem itoRiemannSum_eq_elementaryIntegral (π : Partition T) (g : Rd d → Rd d) (t : ℝ)
    (ω : CanonicalWienerSpace d T) :
    itoRiemannSum π g t ω = IsItoIntegral.elementaryIntegral (fun j => min (π.t j) t)
      (fun j ω => g (CanonicalWienerSpace.path ω (π.t j.castSucc))) ω := by
  rfl

/-- **Subgoal** (Itô infrastructure for Prop. 5.4, step D, the `L²` integral only sees the integrand a.e. in time): if `H = H'` for
a.e. `u ∈ (0, t]` on every path and `H'` is progressive, an integral of `H` is one of `H'`. -/
theorem isL2ItoIntegral_congr_integrand (x : Rd d) {H H' : ℝ → CanonicalWienerSpace d T → Rd d}
    {t : ℝ} {I : CanonicalWienerSpace d T → ℝ} (hI : IsL2ItoIntegral x H t I)
    (hH' : IsProgressive H') (h : ∀ ω, ∀ᵐ u ∂(volume.restrict (Ioc 0 t)), H u ω = H' u ω) :
    IsL2ItoIntegral x H' t I := by
  obtain ⟨hP, hm, hfin, k, s, ξ, hs, hξ, hξm, hconv, hI⟩ := hI
  refine ⟨hH', hm, ?_, k, s, ξ, hs, hξ, hξm, ?_, hI⟩
  · refine lt_of_eq_of_lt (lintegral_congr fun ω => ?_) hfin
    exact lintegral_congr_ae ((h ω).mono fun u hu => by simp only [hu])
  · refine hconv.congr fun n => lintegral_congr fun ω => ?_
    exact lintegral_congr_ae ((h ω).mono fun u hu => by simp only [hu])

/-- **Subgoal** (Itô infrastructure for Prop. 5.4, step D, helper): under `ℙ_x` the path starts at `x`: `B(0) = x` a.s. (each
`W^i_0 = 0` a.s.). -/
theorem ae_B_zero_eq (x : Rd d) (hT : 0 ≤ T) :
    ∀ᵐ ω ∂CanonicalWienerSpace.P (T := T) x, CanonicalWienerSpace.B 0 ω = x := by
  obtain ⟨Ω', _, Q, W, hW, hQ, hB, hind, hP⟩ := CanonicalWienerSpace.isLaw_P (T := T) x
  have hG : AEMeasurable (fun ω' => CanonicalWienerSpace.ofCoords (T := T) x
      (fun i t => W i t ω') fun i => hW i ω') Q := by
    refine CanonicalWienerSpace.aemeasurable_of_aemeasurable_eval fun r => ?_
    simp only [CanonicalWienerSpace.ofCoords, ContinuousMap.coe_mk]
    exact aemeasurable_const.add (Finset.aemeasurable_fun_sum _ fun i _ =>
      ((hB i).toIsPreBrownianReal.aemeasurable _).smul_const _)
  rw [hP, ae_map_iff hG (measurableSet_eq_fun (measurable_B 0) measurable_const)]
  have h0 : ∀ᵐ ω' ∂Q, ∀ i, W i 0 ω' = 0 :=
    ae_all_iff.2 fun i => (hB i).toIsPreBrownianReal.eval_zero_ae_eq_zero
  filter_upwards [h0] with ω' hω'
  have h0I : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT⟩
  simp [CanonicalWienerSpace.B, h0I, CanonicalWienerSpace.ofCoords, hω']

/-- **Subgoal** (Itô infrastructure for Prop. 5.4, step D, the coefficients `g(B(t_j))` are adapted and in `L²` for Lipschitz `g`
(Gaussian moments)). -/
theorem memLp_comp_path_of_lipschitz (x : Rd d) {g : Rd d → Rd d} {K : ℝ≥0}
    (hg : LipschitzWith K g) {s : ℝ} (hs : s ∈ Icc 0 T) :
    Measurable[IsItoIntegral.naturalSigma d T s]
        (fun ω : CanonicalWienerSpace d T => g (CanonicalWienerSpace.path ω s)) ∧
      MemLp (fun ω : CanonicalWienerSpace d T => g (CanonicalWienerSpace.path ω s)) 2
        (CanonicalWienerSpace.P (T := T) x) := by
  refine ⟨hg.continuous.measurable.comp (itoL2.measurable_path_naturalSigma hs.1 le_rfl), ?_⟩
  have := CanonicalWienerSpace.isProbabilityMeasure_P (T := T) x
  obtain ⟨hD2, -, -⟩ := brownianIto.increment_moments x le_rfl hs.1 hs.2
  have hf : MemLp (fun ω : CanonicalWienerSpace d T =>
      g (CanonicalWienerSpace.path ω s) - g x) 2 (CanonicalWienerSpace.P (T := T) x) := by
    refine hD2.of_le_mul (c := K) ?_ ?_
    · exact ((hg.continuous.measurable.comp (brownianIto.measurable_B s)).sub
        measurable_const).aestronglyMeasurable
    · filter_upwards [brownianIto.ae_B_zero_eq x (hs.1.trans hs.2)] with ω hω
      rw [hω, ← dist_eq_norm, ← dist_eq_norm]
      exact hg.dist_le_mul _ _
  convert hf.add (memLp_const (g x)) using 1
  funext ω; simp

/-- **Subgoal** (Itô infrastructure for Prop. 5.4, step D, helper): `E |B(t) - B(s)|² = d (t - s)` for `0 ≤ s ≤ t ≤ T`
(`∫⁻` form; the second moment of a Brownian increment). -/
theorem lintegral_increment_sq (x : Rd d) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) :
    ∫⁻ ω, ‖CanonicalWienerSpace.B t ω - CanonicalWienerSpace.B s ω‖ₑ ^ 2
      ∂CanonicalWienerSpace.P (T := T) x = ENNReal.ofReal (d * (t - s)) := by
  obtain ⟨hD2, -, hcov⟩ := increment_moments x hs hst ht
  set P := CanonicalWienerSpace.P (T := T) x
  set D : CanonicalWienerSpace d T → Rd d :=
    fun ω => CanonicalWienerSpace.B t ω - CanonicalWienerSpace.B s ω with hD
  have hcoord : ∀ i, Integrable (fun ω => Rd.coord i (D ω) ^ 2) P := fun i =>
    (hD2.inner_const _).integrable_sq
  have hint : ∫ ω, ‖D ω‖ ^ 2 ∂P = d * (t - s) := by
    simp_rw [norm_sq_eq_sum_coord]
    rw [integral_finsetSum _ fun i _ => hcoord i]
    have : ∀ i, ∫ ω, Rd.coord i (D ω) ^ 2 ∂P = t - s := fun i => by
      have := hcov i i
      simpa [sq] using this
    simp [this]
    ring
  have hnn : 0 ≤ᵐ[P] fun ω => ‖D ω‖ ^ 2 := Filter.Eventually.of_forall fun _ => by positivity
  have hI : Integrable (fun ω => ‖D ω‖ ^ 2) P := by
    simp_rw [norm_sq_eq_sum_coord]
    exact integrable_finsetSum _ fun i _ => hcoord i
  rw [← hint, ofReal_integral_eq_lintegral_ofReal hI hnn]
  refine lintegral_congr fun ω => ?_
  show _ = ENNReal.ofReal (‖D ω‖ ^ 2)
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

/-- **Subgoal** (Itô infrastructure for Prop. 5.4, step D, helper): the pathwise bound `E |B(η(u)) - B(u)|² ≤ d |π|` for
`u ∈ [0, T)`. -/
theorem lintegral_eta_sub_sq_le (x : Rd d) (π : Partition T) {u : ℝ} (hu : u ∈ Ico 0 T) :
    ∫⁻ ω, ‖CanonicalWienerSpace.path ω (π.eta u) - CanonicalWienerSpace.path ω u‖ₑ ^ 2
      ∂CanonicalWienerSpace.P (T := T) x ≤ ENNReal.ofReal (d * π.mesh) := by
  obtain ⟨i, hi⟩ := π.exists_mem_Ico hu
  obtain ⟨h1, h2⟩ := π.eta_le_of_mem_Ico hi
  have hη := π.eta_of_mem_Ico hi
  have h0 : 0 ≤ π.eta u := by rw [hη]; exact (π.t_mem _).1
  have key := lintegral_increment_sq (T := T) x h0 h1 hu.2.le
  simp_rw [CanonicalWienerSpace.path]
  have : ∀ ω : CanonicalWienerSpace d T,
      ‖CanonicalWienerSpace.B (π.eta u) ω - CanonicalWienerSpace.B u ω‖ₑ =
      ‖CanonicalWienerSpace.B u ω - CanonicalWienerSpace.B (π.eta u) ω‖ₑ := fun ω => by
    rw [← enorm_neg, neg_sub]
  simp_rw [this]
  rw [key]
  exact ENNReal.ofReal_le_ofReal (by
    have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    exact mul_le_mul_of_nonneg_left h2 this)

/-- **Subgoal** (Itô infrastructure for Prop. 5.4, step D, helper): for measurable `η : ℝ → ℝ`, the process
`(u, ω) ↦ |ω(proj η(u)) - ω(proj u)|²` is jointly measurable on `ℝ × Ω` (`ω(proj u)` is
continuous in `u` and measurable in `ω`; `proj` is the projection onto `[0, T]`, which agrees
with `B(u)` on `[0, T]`). -/
theorem measurable_sq_sub_proj {d : ℕ} (hT : 0 ≤ T) {η : ℝ → ℝ} (hη : Measurable η) :
    Measurable (Function.uncurry fun (u : ℝ) (ω : CanonicalWienerSpace d T) =>
      ‖ω (Set.projIcc 0 T hT (η u)) - ω (Set.projIcc 0 T hT u)‖ₑ ^ 2) := by
  have hE : Measurable (Function.uncurry fun (u : ℝ) (ω : CanonicalWienerSpace d T) =>
      ω (Set.projIcc 0 T hT u)) :=
    measurable_uncurry_of_continuous_of_measurable
      (fun ω => ω.continuous.comp (continuous_projIcc (h := hT)))
      fun u => ContinuousMap.measurable_eval _
  have h1 : Measurable (fun p : ℝ × CanonicalWienerSpace d T => p.2 (Set.projIcc 0 T hT (η p.1))) :=
    hE.comp ((hη.comp measurable_fst).prodMk measurable_snd)
  exact (h1.sub hE).enorm.pow_const 2

/-- **Subgoal** (Itô infrastructure for Prop. 5.4, step D, the last step of the BDG bound):
`E ∫_0^T |B(η(s)) - B(s)|² ds ≤ d T |π|` (the source of `C_{d,T} |π_n|`). -/
theorem lintegral_path_eta_sub_le (x : Rd d) (π : Partition T) :
    ∫⁻ ω, (∫⁻ u in Ioc 0 T,
        ‖CanonicalWienerSpace.path ω (π.eta u) - CanonicalWienerSpace.path ω u‖ₑ ^ 2)
        ∂CanonicalWienerSpace.P (T := T) x ≤ ENNReal.ofReal (d * T * π.mesh) := by
  have hT : 0 ≤ T := by
    have h := π.t_mem 0
    rw [π.t_zero] at h
    exact h.1.trans h.2
  have _inst := CanonicalWienerSpace.isProbabilityMeasure_P (T := T) x
  set P := CanonicalWienerSpace.P (T := T) x
  have hB : ∀ (ω : CanonicalWienerSpace d T) {t : ℝ} (ht : t ∈ Icc 0 T),
      CanonicalWienerSpace.path ω t = ω (Set.projIcc 0 T hT t) := fun ω t ht => by
    simp [CanonicalWienerSpace.path, CanonicalWienerSpace.B, ht, Set.projIcc_of_mem hT ht]
  -- replace `B` by the continuous-in-`u` version on `Ioc 0 T`
  have hcongr : ∀ ω : CanonicalWienerSpace d T,
      ∫⁻ u in Ioc 0 T,
        ‖CanonicalWienerSpace.path ω (π.eta u) - CanonicalWienerSpace.path ω u‖ₑ ^ 2 =
      ∫⁻ u in Ioc 0 T, ‖ω (Set.projIcc 0 T hT (π.eta u)) - ω (Set.projIcc 0 T hT u)‖ₑ ^ 2 :=
    fun ω => setLIntegral_congr_fun measurableSet_Ioc fun u hu => by
      rw [hB ω (π.eta_mem_Icc u), hB ω ⟨hu.1.le, hu.2⟩]
  simp_rw [hcongr]
  rw [lintegral_lintegral_swap (μ := P) (ν := volume.restrict (Ioc 0 T))
    (f := fun ω u => ‖ω (Set.projIcc 0 T hT (π.eta u)) - ω (Set.projIcc 0 T hT u)‖ₑ ^ 2)
    ((measurable_sq_sub_proj hT π.measurable_eta).comp measurable_swap).aemeasurable]
  have hae : ∀ᵐ u ∂(volume.restrict (Ioc 0 T)), u ≠ T :=
    ae_restrict_of_ae (by simp [ae_iff])
  calc ∫⁻ u in Ioc 0 T, ∫⁻ ω, ‖ω (Set.projIcc 0 T hT (π.eta u)) -
          ω (Set.projIcc 0 T hT u)‖ₑ ^ 2 ∂P
      ≤ ∫⁻ u in Ioc 0 T, ENNReal.ofReal (d * π.mesh) := by
        refine lintegral_mono_ae ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc, hae] with u hu hne
        have hu' : u ∈ Ico 0 T := ⟨hu.1.le, lt_of_le_of_ne hu.2 hne⟩
        refine le_trans (le_of_eq (lintegral_congr fun ω => ?_))
          (lintegral_eta_sub_sq_le x π hu')
        rw [hB ω (π.eta_mem_Icc u), hB ω ⟨hu.1.le, hu.2⟩]
    _ = ENNReal.ofReal (d * T * π.mesh) := by
        rw [setLIntegral_const, Real.volume_Ioc, sub_zero, ← ENNReal.ofReal_mul
          (mul_nonneg (Nat.cast_nonneg d) π.mesh_nonneg)]
        congr 1
        ring

/-- **Subgoal** (Itô infrastructure for Prop. 5.4, step D, `g(B(u))` is progressive) for continuous `g` (a special case of
`isProgressive_comp_path_of_measurable`). -/
theorem isProgressive_comp_path {g : Rd d → Rd d} (hg : Continuous g) :
    IsProgressive (fun u (ω : CanonicalWienerSpace d T) => g (CanonicalWienerSpace.path ω u)) := by
  exact isProgressive_comp_path_of_measurable hg.measurable

/-- **Subgoal** (Itô infrastructure for Prop. 5.4, step D, finite energy of `g(B)` for Lipschitz `g`): `|g(y)| ≤ |g(0)| + K|y|` and
`E|B(u)|² = |x|² + d u` give `E ∫_0^T |g(B(u))|² du < ∞`. -/
theorem lintegral_comp_path_sq_lt_top (x : Rd d) {g : Rd d → Rd d} {K : ℝ≥0}
    (hg : LipschitzWith K g) :
    ∫⁻ ω, (∫⁻ u in Ioc 0 T, ‖g (CanonicalWienerSpace.path ω u)‖ₑ ^ 2)
      ∂CanonicalWienerSpace.P (T := T) x < ∞ := by
  have := @lintegral_increment_sq
  have := @ae_B_zero_eq
  rcases le_or_gt T 0 with hT | hT
  · simp [Ioc_eq_empty_of_le hT]
  set P := CanonicalWienerSpace.P (T := T) x
  have := CanonicalWienerSpace.isProbabilityMeasure_P (T := T) x
  set c : ℝ := ‖g x‖ with hc
  set A : ℝ≥0∞ := ENNReal.ofReal (2 * c ^ 2) with hA
  set C : ℝ≥0∞ := ENNReal.ofReal (2 * (K : ℝ) ^ 2) with hC
  have hpt : ∀ y : Rd d, ‖g y‖ₑ ^ 2 ≤ A + C * ‖y - x‖ₑ ^ 2 := by
    intro y
    have h1 : ‖g y‖ ≤ c + K * ‖y - x‖ := by
      have h := hg.dist_le_mul y x
      rw [dist_eq_norm, dist_eq_norm] at h
      linarith [norm_sub_norm_le (g y) (g x)]
    have h2 : ‖g y‖ ^ 2 ≤ 2 * c ^ 2 + 2 * (K : ℝ) ^ 2 * ‖y - x‖ ^ 2 := by
      have h3 : ‖g y‖ ^ 2 ≤ (c + K * ‖y - x‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      nlinarith [sq_nonneg (c - K * ‖y - x‖)]
    rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
      ← ENNReal.ofReal_pow (norm_nonneg _), hA, hC, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal h2
  set Φ : CanonicalWienerSpace d T × ℝ → ℝ≥0∞ := fun q =>
    ‖q.1 (projIcc 0 T hT.le q.2) - q.1 (projIcc 0 T hT.le 0)‖ₑ ^ 2 with hΦdef
  have hΦ : Measurable Φ := by
    have hc1 : Continuous fun q : CanonicalWienerSpace d T × ℝ => q.1 (projIcc 0 T hT.le q.2) :=
      continuous_fst.eval ((continuous_projIcc).comp continuous_snd)
    have hc2 : Continuous fun q : CanonicalWienerSpace d T × ℝ => q.1 (projIcc 0 T hT.le 0) :=
      continuous_fst.eval continuous_const
    exact ((hc1.sub hc2).measurable.enorm).pow_const 2
  have hBΦ : ∀ ω, ∀ u ∈ Ioc 0 T,
      ‖CanonicalWienerSpace.B u ω - CanonicalWienerSpace.B 0 ω‖ₑ ^ 2 = Φ (ω, u) := by
    intro ω u hu
    have huI : u ∈ Icc 0 T := Ioc_subset_Icc_self hu
    have h0I : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT.le⟩
    simp only [hΦdef, CanonicalWienerSpace.B, huI, h0I, dite_true, projIcc_of_mem hT.le huI,
      projIcc_of_mem hT.le h0I]
  have hI : ∫⁻ ω, (∫⁻ u in Ioc 0 T,
      ‖CanonicalWienerSpace.B u ω - CanonicalWienerSpace.B 0 ω‖ₑ ^ 2) ∂P ≤
        ENNReal.ofReal (d * T) * volume (Ioc 0 T) := by
    calc ∫⁻ ω, (∫⁻ u in Ioc 0 T,
          ‖CanonicalWienerSpace.B u ω - CanonicalWienerSpace.B 0 ω‖ₑ ^ 2) ∂P
        = ∫⁻ ω, (∫⁻ u in Ioc 0 T, Φ (ω, u)) ∂P :=
          lintegral_congr fun ω => setLIntegral_congr_fun measurableSet_Ioc
            fun u hu => hBΦ ω u hu
      _ = ∫⁻ u in Ioc 0 T, ∫⁻ ω, Φ (ω, u) ∂P :=
          lintegral_lintegral_swap (f := fun ω u => Φ (ω, u)) hΦ.aemeasurable
      _ = ∫⁻ u in Ioc 0 T, ENNReal.ofReal (d * u) := by
          refine setLIntegral_congr_fun measurableSet_Ioc fun u hu => ?_
          rw [← sub_zero u, ← lintegral_increment_sq x le_rfl hu.1.le hu.2, sub_zero]
          exact lintegral_congr fun ω => (hBΦ ω u hu).symm
      _ ≤ ∫⁻ u in Ioc 0 T, ENNReal.ofReal (d * T) :=
          setLIntegral_mono' measurableSet_Ioc fun u hu =>
            ENNReal.ofReal_le_ofReal (by gcongr; exact hu.2)
      _ = ENNReal.ofReal (d * T) * volume (Ioc 0 T) := setLIntegral_const _ _
  calc ∫⁻ ω, (∫⁻ u in Ioc 0 T, ‖g (CanonicalWienerSpace.path ω u)‖ₑ ^ 2) ∂P
      ≤ ∫⁻ ω, (∫⁻ u in Ioc 0 T, (A + C *
          ‖CanonicalWienerSpace.B u ω - CanonicalWienerSpace.B 0 ω‖ₑ ^ 2)) ∂P := by
        refine lintegral_mono_ae ?_
        filter_upwards [ae_B_zero_eq x hT.le] with ω hω
        refine lintegral_mono fun u => ?_
        rw [hω]
        exact hpt _
    _ = A * volume (Ioc 0 T) + C * ∫⁻ ω, (∫⁻ u in Ioc 0 T,
          ‖CanonicalWienerSpace.B u ω - CanonicalWienerSpace.B 0 ω‖ₑ ^ 2) ∂P := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        have : ∀ ω : CanonicalWienerSpace d T, (∫⁻ u in Ioc 0 T, (A + C *
            ‖CanonicalWienerSpace.B u ω - CanonicalWienerSpace.B 0 ω‖ₑ ^ 2)) =
            A * volume (Ioc 0 T) + C * ∫⁻ u in Ioc 0 T,
              ‖CanonicalWienerSpace.B u ω - CanonicalWienerSpace.B 0 ω‖ₑ ^ 2 := fun ω => by
          rw [lintegral_add_left measurable_const, setLIntegral_const,
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        simp_rw [this]
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
    _ < ∞ := by
        refine ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_,
          ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hI.trans_lt
            (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_))⟩ <;>
        simp

/-- **Subgoal** (Itô infrastructure for Prop. 5.4, step D, existence of `J_m`): for globally Lipschitz `g` (the paper's `∇F_m`,
`F_m ∈ C^2_b`), `J_m(t) = ∫_0^t g(B(s)) dB(s)` exists as an `L²` stochastic integral with
continuous paths on `[0, T]`. -/
theorem exists_isL2ItoIntegral_of_lipschitz (x : Rd d) {g : Rd d → Rd d} {K : ℝ≥0}
    (hg : LipschitzWith K g) :
    ∃ J : ℝ → CanonicalWienerSpace d T → ℝ,
      (∀ t ∈ Icc 0 T, IsL2ItoIntegral x (fun u ω => g (CanonicalWienerSpace.path ω u)) t (J t)) ∧
      ∀ᵐ ω ∂CanonicalWienerSpace.P (T := T) x, ContinuousOn (fun t => J t ω) (Icc 0 T) := by
  exact itoL2.exists_continuous_isL2ItoIntegral x (isProgressive_comp_path hg.continuous)
    (lintegral_comp_path_sq_lt_top x hg)

/-- **Subgoal** (Itô infrastructure for Prop. 5.4, step D, `S` is an `L²` integral also for unbounded Lipschitz `g`, the case
needed in the BDG bound for `S_n^m - J_m`). -/
theorem isL2ItoIntegral_itoRiemannSum_of_lipschitz (x : Rd d) (π : Partition T)
    {g : Rd d → Rd d} {K : ℝ≥0} (hg : LipschitzWith K g) {t : ℝ} (ht : t ∈ Icc 0 T) :
    IsL2ItoIntegral x (fun u ω => g (CanonicalWienerSpace.path ω (π.eta u))) t
      (itoRiemannSum π g t) := by
  have hmem : ∀ j : Fin π.m, π.t j.castSucc ∈ Icc 0 T := fun j => π.t_mem _
  have hξ : ∀ j : Fin π.m, Measurable[IsItoIntegral.naturalSigma d T (π.t j.castSucc)]
      (fun ω : CanonicalWienerSpace d T => g (CanonicalWienerSpace.path ω (π.t j.castSucc))) :=
    fun j => (memLp_comp_path_of_lipschitz x hg (hmem j)).1
  have hξ2 : ∀ j : Fin π.m, MemLp
      (fun ω : CanonicalWienerSpace d T => g (CanonicalWienerSpace.path ω (π.t j.castSucc))) 2
      (CanonicalWienerSpace.P (T := T) x) := fun j =>
    (memLp_comp_path_of_lipschitz x hg (hmem j)).2
  have hI := itoL2.isL2ItoIntegral_elementary x ht π.strictMono.monotone π.t_zero
    (π.t_last.symm ▸ ht.2) π.t_last.le hξ hξ2
  have he : itoRiemannSum π g t = IsItoIntegral.elementaryIntegral (fun j => min (π.t j) t)
      (fun j ω => g (CanonicalWienerSpace.path ω (π.t j.castSucc))) :=
    funext (itoRiemannSum_eq_elementaryIntegral π g t)
  rw [he]
  exact isL2ItoIntegral_congr_integrand x hI (isProgressive_comp_eta π hg.continuous) fun ω =>
    ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc_right ht.2)
      (elementaryValue_eta_ae_eq π g ω)

/-- **Subgoal** (Itô infrastructure for Prop. 5.4, step D, `S` has continuous paths on `[0, T]`). -/
theorem continuousOn_itoRiemannSum (π : Partition T) (g : Rd d → Rd d)
    (ω : CanonicalWienerSpace d T) :
    ContinuousOn (fun t => itoRiemannSum π g t ω) (Icc 0 T) := by
  have hp := brownianIto.continuousOn_path ω
  have hT : 0 ≤ T := π.nonneg
  have hmin : ∀ r ∈ Icc 0 T,
      ContinuousOn (fun t => CanonicalWienerSpace.path ω (min r t)) (Icc 0 T) :=
    fun r hr => hp.comp (continuous_const.min continuous_id).continuousOn fun t ht =>
      ⟨le_min hr.1 ht.1, (min_le_right _ _).trans ht.2⟩
  unfold itoRiemannSum
  refine continuousOn_finsetSum _ fun i _ => continuousOn_const.inner ?_
  exact (hmin _ (π.t_mem _)).sub (hmin _ (π.t_mem _))

/-- **Subgoal** (Itô infrastructure for Prop. 5.4, step D, Lipschitz step of the BDG bound):
`E ∫_0^T |g(B(η(u))) - g(B(u))|² du ≤ K² d T |π|`. -/
theorem lintegral_lipschitz_comp_sub_le (x : Rd d) (π : Partition T) {g : Rd d → Rd d}
    {K : ℝ≥0} (hg : LipschitzWith K g) :
    ∫⁻ ω, (∫⁻ u in Ioc 0 T, ‖g (CanonicalWienerSpace.path ω (π.eta u)) -
        g (CanonicalWienerSpace.path ω u)‖ₑ ^ 2) ∂CanonicalWienerSpace.P (T := T) x ≤
      (K : ℝ≥0∞) ^ 2 * ENNReal.ofReal (d * T * π.mesh) := by
  have hpt : ∀ a b : Rd d, ‖g a - g b‖ₑ ^ 2 ≤ (K : ℝ≥0∞) ^ 2 * ‖a - b‖ₑ ^ 2 := fun a b => by
    rw [← mul_pow, ← edist_eq_enorm_sub, ← edist_eq_enorm_sub]
    exact pow_le_pow_left₀ bot_le (hg.edist_le_mul a b) 2
  have hK : (K : ℝ≥0∞) ^ 2 ≠ ⊤ := by simp
  calc ∫⁻ ω, (∫⁻ u in Ioc 0 T, ‖g (CanonicalWienerSpace.path ω (π.eta u)) -
        g (CanonicalWienerSpace.path ω u)‖ₑ ^ 2) ∂CanonicalWienerSpace.P (T := T) x
      ≤ ∫⁻ ω, (K : ℝ≥0∞) ^ 2 * (∫⁻ u in Ioc 0 T,
          ‖CanonicalWienerSpace.path ω (π.eta u) - CanonicalWienerSpace.path ω u‖ₑ ^ 2)
          ∂CanonicalWienerSpace.P (T := T) x := by
        refine lintegral_mono fun ω => ?_
        rw [← lintegral_const_mul' _ _ hK]
        exact lintegral_mono fun u => hpt _ _
    _ = (K : ℝ≥0∞) ^ 2 * ∫⁻ ω, (∫⁻ u in Ioc 0 T,
          ‖CanonicalWienerSpace.path ω (π.eta u) - CanonicalWienerSpace.path ω u‖ₑ ^ 2)
          ∂CanonicalWienerSpace.P (T := T) x := lintegral_const_mul' _ _ hK
    _ ≤ _ := by gcongr; exact lintegral_path_eta_sub_le x π

/-- **Subgoal** (Itô infrastructure for Prop. 5.4, step D, BDG bound for `S_n^m - J_m`): with `∇F_m` globally Lipschitz
(constant `K`, the paper's `‖∇²F_m‖_∞`),
`E sup_{t ≤ T} |S_n^m(t) - J_m(t)|² ≤ C E ∫_0^T |∇F_m(B(η_n(s))) - ∇F_m(B(s))|² ds
≤ C K² E ∫_0^T |B(η_n(s)) - B(s)|² ds ≤ C K² d T |π_n|`. -/
theorem lintegral_sup_itoRiemannSum_sub_le : ∃ C : ℝ≥0, ∀ (x : Rd d) (π : Partition T)
    (g : Rd d → Rd d) (K : ℝ≥0), LipschitzWith K g →
    ∀ J : ℝ → CanonicalWienerSpace d T → ℝ,
    (∀ t ∈ Icc 0 T, IsL2ItoIntegral x (fun u ω => g (CanonicalWienerSpace.path ω u)) t (J t)) →
    (∀ᵐ ω ∂CanonicalWienerSpace.P (T := T) x, ContinuousOn (fun t => J t ω) (Icc 0 T)) →
    ∫⁻ ω, (⨆ t ∈ Icc 0 T, ‖itoRiemannSum π g t ω - J t ω‖ₑ ^ 2)
        ∂CanonicalWienerSpace.P (T := T) x ≤
      C * (K : ℝ≥0∞) ^ 2 * ENNReal.ofReal (d * T * π.mesh) := by
  obtain ⟨C, hC⟩ := bdg_two (d := d) (T := T)
  refine ⟨C, fun x π g K hg J hJ hJc => ?_⟩
  -- `S - J` is the `L²` integral of `g(B(η(u))) - g(B(u))`, with continuous paths
  have hI : ∀ t ∈ Icc 0 T, IsL2ItoIntegral x (fun u ω => g (CanonicalWienerSpace.path ω
      (π.eta u)) - g (CanonicalWienerSpace.path ω u)) t
      (fun ω => itoRiemannSum π g t ω - J t ω) := fun t ht =>
    itoL2.isL2ItoIntegral_sub x (isL2ItoIntegral_itoRiemannSum_of_lipschitz x π hg ht) (hJ t ht)
  have hc : ∀ᵐ ω ∂CanonicalWienerSpace.P (T := T) x,
      ContinuousOn (fun t => itoRiemannSum π g t ω - J t ω) (Icc 0 T) := by
    filter_upwards [hJc] with ω hω
    exact (continuousOn_itoRiemannSum π g ω).sub hω
  calc _ ≤ C * ∫⁻ ω, (∫⁻ u in Ioc 0 T, ‖g (CanonicalWienerSpace.path ω (π.eta u)) -
        g (CanonicalWienerSpace.path ω u)‖ₑ ^ 2) ∂CanonicalWienerSpace.P (T := T) x :=
        hC x _ (fun t ω => itoRiemannSum π g t ω - J t ω) hI hc
    _ ≤ C * ((K : ℝ≥0∞) ^ 2 * ENNReal.ofReal (d * T * π.mesh)) := by
        gcongr; exact lintegral_lipschitz_comp_sub_le x π hg
    _ = _ := (mul_assoc _ _ _).symm

/-- **Subgoal** (Itô infrastructure for Prop. 5.4, step D, `sup |·|² → 0` gives `sup |·| → 0`): `(⨆ a)² = ⨆ a²` in `ℝ≥0∞`. -/
theorem tendsto_iSup_of_tendsto_iSup_sq {f : ℕ → ℝ → ℝ} {S : Set ℝ}
    (h : Tendsto (fun n => ⨆ t ∈ S, ‖f n t‖ₑ ^ 2) atTop (𝓝 0)) :
    Tendsto (fun n => ⨆ t ∈ S, ‖f n t‖ₑ) atTop (𝓝 0) := by
  have hsq : ∀ n, (⨆ t ∈ S, ‖f n t‖ₑ) ^ 2 = ⨆ t ∈ S, ‖f n t‖ₑ ^ 2 := fun n => by
    rw [ENNReal.iSup_pow_of_ne_zero two_ne_zero]
    exact iSup_congr fun t => ENNReal.iSup_pow_of_ne_zero two_ne_zero _
  have hc := ((ENNReal.continuous_rpow_const (y := ((2 : ℕ) : ℝ)⁻¹)).tendsto 0).comp h
  rw [ENNReal.zero_rpow_of_pos (by norm_num)] at hc
  refine hc.congr fun n => ?_
  simp only [Function.comp, ← hsq]
  exact ENNReal.pow_rpow_inv_natCast two_ne_zero _

/-- **Subgoal** (Itô infrastructure for Prop. 5.4, step D, measurability of the running supremum): for a.s. continuous processes
with measurable time slices, `sup_{t ∈ [0, T]} |X(t)|²` is a.e.-measurable (a countable supremum
over rational times a.s.). -/
theorem aemeasurable_iSup_Icc {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : ℝ → Ω → ℝ}
    (hX : ∀ t, AEMeasurable (X t) μ) (hc : ∀ᵐ ω ∂μ, ContinuousOn (fun t => X t ω) (Icc 0 T)) :
    AEMeasurable (fun ω => ⨆ t ∈ Icc 0 T, ‖X t ω‖ₑ ^ 2) μ := by
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense (Icc (0 : ℝ) T)
  have hm : AEMeasurable (fun ω => ⨆ t ∈ D, ‖X t ω‖ₑ ^ 2) μ :=
    AEMeasurable.biSup D hDc fun t _ => ((hX t).enorm).pow_const 2
  refine hm.congr ?_
  filter_upwards [hc] with ω hω
  have hcont : Continuous fun t : Icc (0 : ℝ) T => ‖X t ω‖ₑ ^ 2 :=
    (ENNReal.continuous_pow 2).comp (continuousOn_iff_continuous_domRestrict.1 hω).enorm
  apply le_antisymm
  · exact iSup₂_le fun t _ => le_iSup₂ (f := fun t (_ : t ∈ Icc (0:ℝ) T) => ‖X t ω‖ₑ ^ 2) t t.2
  · refine iSup₂_le fun t ht => ?_
    set c := ⨆ t ∈ D, ‖X t ω‖ₑ ^ 2
    have hclosed : IsClosed {s : Icc (0 : ℝ) T | ‖X s ω‖ₑ ^ 2 ≤ c} :=
      isClosed_le hcont continuous_const
    have hsub : D ⊆ {s : Icc (0 : ℝ) T | ‖X s ω‖ₑ ^ 2 ≤ c} := fun s hs =>
      le_iSup₂ (f := fun s (_ : s ∈ D) => ‖X s ω‖ₑ ^ 2) s hs
    have := hclosed.closure_subset_iff.2 hsub
      (hDd.closure_eq.symm ▸ mem_univ (⟨t, ht⟩ : Icc (0:ℝ) T))
    exact this

/-- **Subgoal** (Itô infrastructure for Prop. 5.4, step D, `S_n^m` is the Föllmer Riemann sum along `B`): the left Riemann sum of
the pathwise integral (Theorem 5.1) along `B` equals the paper's `S_n^m(t)`; for `t_i > t` both
increments vanish. -/
theorem riemannSum_path_eq_itoRiemannSum (π : Partition T) (g : Rd d → Rd d) (t : ℝ)
    (ω : CanonicalWienerSpace d T) :
    follmerIntegral.riemannSum π g (CanonicalWienerSpace.path ω) t = itoRiemannSum π g t ω := by
  simp only [follmerIntegral.riemannSum, itoRiemannSum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases le_total (π.left i) t with h | h
  · rw [min_eq_left h]
  · rw [min_eq_right h, min_eq_right (h.trans (π.left_lt_right i).le)]
    simp

/-- **Subgoal** (Itô infrastructure for Prop. 5.4, step D, pathwise integral of `∇F_m` is `J_m`): if for every `m`,
`sup_{t ≤ T} |S_n^m(t) - J_m(t)| → 0` almost surely, then outside one null set (countably many
`m`), `∫_0^t ∇F_m(B(s)) d^π B(s) = J_m(t)` for every `m` and every `t ∈ [0, T]`. -/
theorem ae_follmerIntegral_eq {π : ℕ → Partition T} (x : Rd d) (g : ℕ → Rd d → Rd d)
    (J : ℕ → ℝ → CanonicalWienerSpace d T → ℝ)
    (h : ∀ m, ∀ᵐ ω ∂CanonicalWienerSpace.P (T := T) x,
      Tendsto (fun n => ⨆ t ∈ Icc 0 T, ‖itoRiemannSum (π n) (g m) t ω - J m t ω‖ₑ) atTop
        (𝓝 0)) :
    ∀ᵐ ω ∂CanonicalWienerSpace.P (T := T) x, ∀ m, ∀ t ∈ Icc 0 T,
      follmerIntegral π (g m) (CanonicalWienerSpace.path ω) t = J m t ω := by
  filter_upwards [ae_all_iff.2 h] with ω hω m t ht
  have hlim : Tendsto (fun n => follmerIntegral.riemannSum (π n) (g m)
      (CanonicalWienerSpace.path ω) t) atTop (𝓝 (J m t ω)) := by
    simp_rw [riemannSum_path_eq_itoRiemannSum]
    rw [tendsto_iff_edist_tendsto_0]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hω m) (fun _ => zero_le)
      fun n => ?_
    rw [edist_eq_enorm_sub]
    exact le_iSup₂ (f := fun t (_ : t ∈ Icc 0 T) =>
      ‖itoRiemannSum (π n) (g m) t ω - J m t ω‖ₑ) t ht
  exact hlim.limUnder_eq

end brownianIto

end WeakPathwiseIto


-- ======================================================================
-- Merged from Main/Proposition53Assembly.lean (v3 dead-code step: only declarations used by v3 results kept)
-- ======================================================================

/-! ### Lipschitz gradients of `C²_b` functions (formerly v2 Proposition 5.3 assembly; used by v3 Proposition 5.4)

Steps of the v2 proof of Proposition 5.3 (v3 Proposition 5.4) that combine Corollary 5.3's (v2 Theorem 5.2's) smooth sequence, the
`L²_loc` convergence of the gradients, the stopped integrals and Theorem 5.1:

* the gradients of the mollifications converge in `L²_loc` (`F ∈ W^{1,2}_loc`);
* Corollary 5.3's construction, keeping track of `∇F_m → ∇F` in `L²_loc`;
* subsequences keep Corollary 5.3's two conclusions;
* `∇F_m` is Lipschitz (`F_m ∈ C²_b`);
* the stopped energies are finite and summable (via `H_R`, `G_R` and the potential bound);
* Brownian paths have quadratic variation along `π` almost surely;
* `sup_t |J_m - J| → 0` almost surely;
* the weak pathwise integral is the limit of the Föllmer integrals;
* the final assembly. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal RealInnerProductSpace

namespace WeakPathwiseIto

namespace brownianIto

variable {d : ℕ} {T : ℝ}

/-- **Subgoal** (Itô infrastructure for Prop. 5.4, step E, `∇F_m` is globally Lipschitz with constant `‖∇²F_m‖_∞` for
`F_m ∈ C²_b`). -/
theorem lipschitz_gradient_of_contDiffBounded {f : Rd d → ℝ} (hf : ContDiffBounded 2 f) :
    ∃ K : ℝ≥0, LipschitzWith K (gradient f) := by
  obtain ⟨hg1, hgb⟩ := follmer_ito_formula.contDiffBounded_gradient hf
  obtain ⟨C, hC⟩ := hgb 1 le_rfl
  refine ⟨C.toNNReal, lipschitzWith_of_nnnorm_fderiv_le
    (hg1.differentiable (by norm_num)) fun x => ?_⟩
  rw [← NNReal.coe_le_coe, coe_nnnorm, Real.coe_toNNReal', ← norm_iteratedFDeriv_one]
  exact (hC x).trans (le_max_left _ _)

end brownianIto

end WeakPathwiseIto
