/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache-2.0 license as described in file LICENSE.
-/
module

public import Mathlib
public import WeakPathwiseIto.Appendix.LemmaC1
public import WeakPathwiseIto.Main.BalancedPartitions
public import WeakPathwiseIto.Sobolev.Theorem23

/-!
# Proposition 5.5 (v3): steps

Helper results for Proposition 5.5 of arXiv:2608.07365v3 (convergence of pathwise Riemann sums).
This file holds the endpoint control (eq. (endpoint-control) of the proof): Theorem 2.3 at points
where `M|∇²f| < ∞` (applied in both directions for the covariation increments), the almost sure
finiteness of `M|∇²f|` at all positive partition points (absolute continuity of the laws of `B(t)`,
`t > 0`), and Lemma C.1 for `g = M|∇²f|`. Assumption 1 implies the hypothesis `M₂ < ∞` of Lemma C.1.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Set ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace

namespace WeakPathwiseIto

namespace proposition_5_5

variable {d : ℕ} {T : ℝ}

/-- **Subgoal** (Proposition 5.5 / Remark 5.6): Assumption 1 (eq. (27)) implies `M₂ < ∞`
(`Δt_i / Δt_{i-1} ≤ |π_n| / |π_n|_ ≤ M₁`). -/
theorem bddAbove_ratios_of_balanced {π : ℕ → Partition T} (h : BalancedPartitions π) :
    BddAbove (successiveRatioBound.ratios π) := by
  obtain ⟨M₁, hM₁⟩ := h
  refine ⟨M₁, fun q hq => ?_⟩
  obtain ⟨n, hn, i, j, -, rfl⟩ := hq
  have : Nonempty (Fin (π n).m) := ⟨j⟩
  have hmin : (π n).minGap ≤ (π n).right j - (π n).left j :=
    ciInf_le (f := fun i => (π n).right i - (π n).left i) (Set.finite_range _).bddBelow j
  have hminpos : 0 < (π n).minGap := by
    obtain ⟨l, hl⟩ := exists_eq_ciInf_of_finite (f := fun i => (π n).right i - (π n).left i)
    rw [Partition.minGap, ← hl]; exact sub_pos.2 ((π n).left_lt_right l)
  calc ((π n).right i - (π n).left i) / ((π n).right j - (π n).left j)
      ≤ (π n).mesh / (π n).minGap :=
        div_le_div₀ (π n).mesh_nonneg ((π n).gap_le_mesh i) hminpos hmin
    _ ≤ M₁ := hM₁ n hn

/-- **Subgoal** (Proposition 5.5): `M_R f ≤ M f`. -/
theorem localMaximalFunction_le_full {F : Type*} [NormedAddCommGroup F] (R : ℝ≥0∞)
    (f : Rd d → F) (x : Rd d) :
    localMaximalFunction R f x ≤ localMaximalFunction.full f x := by
  unfold localMaximalFunction.full localMaximalFunction
  exact iSup₂_mono fun r _ => iSup_mono' fun _ => ⟨ENNReal.ofReal_lt_top, le_rfl⟩

/-- **Subgoal** (Proposition 5.5): `M f = M |f|`. -/
theorem full_norm {F : Type*} [NormedAddCommGroup F] (f : Rd d → F) (x : Rd d) :
    localMaximalFunction.full (fun z => ‖f z‖) x = localMaximalFunction.full f x := by
  unfold localMaximalFunction.full localMaximalFunction
  simp only [enorm_norm]

/-- **Subgoal** (Proposition 5.5, Lebesgue points): for `f ∈ W^{2,1}`, `M|∇²f|(z) < ∞` makes `z` a
Lebesgue point of every coordinate of `∇f`. -/
theorem isLebesguePoint_coord_of_full_ne_top (hd : 0 < d) {f : Rd d → ℝ} {G : Rd d → Rd d}
    {H : Rd d → (Rd d →L[ℝ] Rd d)} (hf : MemW 2 1 f) (hG : IsWeakGradient f G)
    (hH : IsWeakHessian f H) {z : Rd d} (hz : localMaximalFunction.full H z ≠ ⊤) (i : Fin d) :
    IsLebesguePoint (fun w => Rd.coord i (G w)) z :=
  theorem_2_3.isLebesguePoint_of_maximal_lt_top hd (theorem_2_1_second.memW_coord hf hG hH i)
    (theorem_2_1_second.isWeakGradient_coord hG hH i) one_pos
    (lt_of_le_of_lt (theorem_2_3.maximal_coord_hessian_le i 1 z)
      (lt_of_le_of_lt (localMaximalFunction_le_full 1 H z) (lt_top_iff_ne_top.2 hz)))

/-- **Subgoal** (Proposition 5.5, Lebesgue points): for `f ∈ W^{2,1}`, `M|∇²f|(z) < ∞` makes `z` a
Lebesgue point of `f`. -/
theorem isLebesguePoint_of_full_ne_top (hd : 0 < d) {f : Rd d → ℝ} {G : Rd d → Rd d}
    {H : Rd d → (Rd d →L[ℝ] Rd d)} (hf : MemW 2 1 f) (hG : IsWeakGradient f G)
    (hH : IsWeakHessian f H) {z : Rd d} (hz : localMaximalFunction.full H z ≠ ⊤) :
    IsLebesguePoint f z := by
  have hf1 : MemW 1 1 f := ⟨hf.1, fun α h => hf.2 α (h.trans (by norm_num))⟩
  have hGi := theorem_2_1_first.coord_integrable hf1 hG
  obtain ⟨R', hR', hM'⟩ := theorem_2_3.maximal_lt_top_of_isLebesguePoint
    (fun i => (hGi i).locallyIntegrable) (isLebesguePoint_coord_of_full_ne_top hd hf hG hH hz)
  exact theorem_2_3.isLebesguePoint_of_maximal_lt_top hd hf1 hG hR' hM'

/-- **Subgoal** (Proposition 5.5, Theorem 2.3 at points with `M|∇²f| < ∞`): the Taylor remainder
`|f(y) - f(x) - ∇f(x)·(y - x)| ≤ C_d (M|∇²f|(x) + M|∇²f|(y)) |x - y|²`. -/
theorem taylor_le (hd : 0 < d) : ∃ C : ℝ≥0, ∀ (f : Rd d → ℝ) (G : Rd d → Rd d)
    (H : Rd d → (Rd d →L[ℝ] Rd d)), MemW 2 1 f → IsWeakGradient f G → IsWeakHessian f H →
    ∀ x y : Rd d, localMaximalFunction.full H x ≠ ⊤ → localMaximalFunction.full H y ≠ ⊤ →
      ENNReal.ofReal |preciseRepresentative f y - preciseRepresentative f x -
          ⟪preciseRepresentative.vec G x, y - x⟫| ≤
        C * (localMaximalFunction.full H x + localMaximalFunction.full H y) * edist x y ^ 2 := by
  obtain ⟨C, hC⟩ := theorem_2_3_second d
  refine ⟨C, fun f G H hf hG hH x y hx hy => ?_⟩
  refine (hC f G H hf hG hH x y (isLebesguePoint_of_full_ne_top hd hf hG hH hx)
    (isLebesguePoint_of_full_ne_top hd hf hG hH hy)
    (isLebesguePoint_coord_of_full_ne_top hd hf hG hH hx)).trans ?_
  exact mul_le_mul' (mul_le_mul' le_rfl (add_le_add (localMaximalFunction_le_full _ _ _)
    (localMaximalFunction_le_full _ _ _))) le_rfl

/-- **Subgoal** (Proposition 5.5, Theorem 2.3 applied in both directions):
`|(∇f(y) - ∇f(x))·(y - x)| ≤ 2 C_d (M|∇²f|(x) + M|∇²f|(y)) |x - y|²`. -/
theorem cov_le (hd : 0 < d) : ∃ C : ℝ≥0, ∀ (f : Rd d → ℝ) (G : Rd d → Rd d)
    (H : Rd d → (Rd d →L[ℝ] Rd d)), MemW 2 1 f → IsWeakGradient f G → IsWeakHessian f H →
    ∀ x y : Rd d, localMaximalFunction.full H x ≠ ⊤ → localMaximalFunction.full H y ≠ ⊤ →
      ENNReal.ofReal |⟪preciseRepresentative.vec G y - preciseRepresentative.vec G x, y - x⟫| ≤
        2 * C * (localMaximalFunction.full H x + localMaximalFunction.full H y) *
          edist x y ^ 2 := by
  obtain ⟨C, hC⟩ := taylor_le hd
  refine ⟨C, fun f G H hf hG hH x y hx hy => ?_⟩
  have h1 := hC f G H hf hG hH x y hx hy
  have h2 := hC f G H hf hG hH y x hy hx
  rw [edist_comm y x, add_comm (localMaximalFunction.full H y)] at h2
  set a := preciseRepresentative f y - preciseRepresentative f x -
    ⟪preciseRepresentative.vec G x, y - x⟫
  set b := preciseRepresentative f x - preciseRepresentative f y -
    ⟪preciseRepresentative.vec G y, x - y⟫
  have hid : ⟪preciseRepresentative.vec G y - preciseRepresentative.vec G x, y - x⟫ = a + b := by
    simp only [a, b]
    rw [inner_sub_left, show x - y = -(y - x) by abel, inner_neg_right]; ring
  rw [hid]
  calc ENNReal.ofReal |a + b| ≤ ENNReal.ofReal (|a| + |b|) :=
        ENNReal.ofReal_le_ofReal (abs_add_le _ _)
    _ = ENNReal.ofReal |a| + ENNReal.ofReal |b| :=
        ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)
    _ ≤ _ := add_le_add h1 h2
    _ = _ := by ring

/-- **Subgoal** (Proposition 5.5, absolute continuity of the laws at positive times): for `t > 0`
and a Lebesgue-null set `N`, `B(t) ∉ N` `ℙ_x`-a.s. -/
theorem ae_notMem_of_null (x : Rd d) {t : ℝ} (ht : 0 < t) (htT : t ≤ T) {N : Set (Rd d)}
    (hN : volume N = 0) :
    ∀ᵐ ω ∂CanonicalWienerSpace.P (T := T) x, CanonicalWienerSpace.B t ω ∉ N := by
  have hlaw := appendix_B.hasLaw_increment_heatKernel (T := T) x le_rfl ht htT
  have hB0 := brownianHitting.ae_B_zero (T := T) (ht.le.trans htT) x
  have hDm : Measurable fun ω : CanonicalWienerSpace d T =>
      CanonicalWienerSpace.B t ω - CanonicalWienerSpace.B 0 ω :=
    (proposition_5_3.measurable_B t).sub (proposition_5_3.measurable_B 0)
  have hN' : volume ((fun u : Rd d => u + x) ⁻¹' N) = 0 := by
    rw [measure_preimage_add_right]; exact hN
  have h1 : ∀ᵐ u ∂(CanonicalWienerSpace.P (T := T) x).map (fun ω =>
      CanonicalWienerSpace.B t ω - CanonicalWienerSpace.B 0 ω),
      u ∉ (fun u : Rd d => u + x) ⁻¹' N := by
    rw [hlaw.map_eq]
    exact measure_eq_zero_iff_ae_notMem.1 (withDensity_absolutelyContinuous _ _ hN')
  filter_upwards [ae_of_ae_map hDm.aemeasurable h1, hB0] with ω h h0 hmem
  apply h
  simp only [mem_preimage, h0, sub_add_cancel]
  exact hmem

/-- **Subgoal** (Proposition 5.5): almost surely no positive partition point of any `π_n` is
mapped by `B` into a fixed Lebesgue-null set. -/
theorem ae_forall_notMem_of_null (x : Rd d) (π : ℕ → Partition T) {N : Set (Rd d)}
    (hN : volume N = 0) :
    ∀ᵐ ω ∂CanonicalWienerSpace.P (T := T) x, ∀ n, ∀ j : Fin ((π n).m + 1), 0 < (π n).t j →
      CanonicalWienerSpace.B ((π n).t j) ω ∉ N := by
  rw [ae_all_iff]; intro n
  rw [ae_all_iff]; intro j
  by_cases hj : 0 < (π n).t j
  · filter_upwards [ae_notMem_of_null x hj ((π n).t_mem j).2 hN] with ω hω _ using hω
  · exact Eventually.of_forall fun ω h => absurd h hj

/-- **Subgoal** (Proposition 5.5): for `h ∈ L^p`, `p > 1`, `Mh < ∞` a.e. -/
theorem volume_full_eq_top {h : Rd d → ℝ} (hm : Measurable h) {p : ℝ} (hp : 1 < p)
    (hh : ∫⁻ z, ‖h z‖ₑ ^ p ≠ ∞) :
    volume {z | localMaximalFunction.full h z = ⊤} = 0 := by
  have hfin : ∫⁻ z, localMaximalFunction.full h z ^ p ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ (hardyLittlewood.lintegral_rpow_le_full hm hp)
    refine ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (by finiteness)) ?_) hh
    exact ENNReal.div_ne_top (ENNReal.rpow_ne_top_of_nonneg (by linarith) (by simp))
      (by simp [hp])
  have h0 := ae_lt_top ((localMaximalFunction.measurable_full h).pow_const p) hfin
  rw [ae_iff] at h0
  refine measure_mono_null (fun z hz => ?_) h0
  simp only [mem_ofPred_eq, not_lt, top_le_iff] at hz ⊢
  rw [hz, ENNReal.top_rpow_of_pos (by linarith)]


/-- **Subgoal** (Proposition 5.5): the finite-valued version `g = M|∇²H|` (`⊤ ↦ 0`). -/
def maxFn {F : Type*} [NormedAddCommGroup F] (H : Rd d → F) (z : Rd d) : ℝ :=
  (localMaximalFunction.full H z).toReal

/-- **Subgoal** (Proposition 5.5): covariation remainder sums over `i ≥ 1`,
`∑_{i ≥ 1} |(∇f(b_{i+1}) - ∇f(b_i))·Δ_i B|`. -/
def covRemSum (G : Rd d → Rd d) (π : Partition T) (ω : CanonicalWienerSpace d T) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin π.m => 1 ≤ i.val),
    |⟪preciseRepresentative.vec G (CanonicalWienerSpace.B (π.right i) ω) -
        preciseRepresentative.vec G (CanonicalWienerSpace.B (π.left i) ω),
      CanonicalWienerSpace.B (π.right i) ω - CanonicalWienerSpace.B (π.left i) ω⟫|

/-- **Subgoal** (Proposition 5.5): Taylor remainder sums over `i ≥ 1`,
`∑_{i ≥ 1} |f(b_{i+1}) - f(b_i) - ∇f(b_i)·Δ_i B|`. -/
def taylorRemSum (f : Rd d → ℝ) (G : Rd d → Rd d) (π : Partition T)
    (ω : CanonicalWienerSpace d T) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin π.m => 1 ≤ i.val),
    |preciseRepresentative f (CanonicalWienerSpace.B (π.right i) ω) -
        preciseRepresentative f (CanonicalWienerSpace.B (π.left i) ω) -
      ⟪preciseRepresentative.vec G (CanonicalWienerSpace.B (π.left i) ω),
        CanonicalWienerSpace.B (π.right i) ω - CanonicalWienerSpace.B (π.left i) ω⟫|

/-- **Subgoal** (Proposition 5.5): `0 ≤ u_n ≤ C v_n`, `v` bounded above with `limsup v ≤ L` give
`u` bounded above with `limsup u ≤ C L`. -/
theorem limsup_le_of_le_mul {u v : ℕ → ℝ} {C L : ℝ} (hC : 0 ≤ C) (hu0 : ∀ n, 0 ≤ u n)
    (huv : ∀ n, u n ≤ C * v n) (hv : IsBoundedUnder (· ≤ ·) atTop v)
    (hvL : limsup v atTop ≤ L) :
    IsBoundedUnder (· ≤ ·) atTop u ∧ limsup u atTop ≤ C * L := by
  have hev : ∀ ε > 0, ∀ᶠ n in atTop, u n ≤ C * L + ε := by
    intro ε hε
    have hδ : 0 < ε / (C + 1) := by positivity
    filter_upwards [eventually_lt_of_limsup_lt (lt_of_le_of_lt hvL (lt_add_of_pos_right L hδ)) hv]
      with n hn
    have h1 : C * (ε / (C + 1)) ≤ ε := by
      rw [mul_div_assoc', div_le_iff₀ (by linarith)]; nlinarith
    calc u n ≤ C * v n := huv n
      _ ≤ C * (L + ε / (C + 1)) := mul_le_mul_of_nonneg_left hn.le hC
      _ ≤ C * L + ε := by rw [mul_add]; linarith
  exact ⟨isBoundedUnder_of_eventually_le (hev 1 one_pos),
    le_of_forall_pos_le_add fun ε hε =>
      limsup_le_of_le (isCoboundedUnder_le_of_le atTop hu0) (hev ε hε)⟩

/-- **Subgoal** (Proposition 5.5): the real form of an `[0, ∞]`-valued remainder bound with
finite maximal functions. -/
theorem abs_le_of_ofReal_le {c : ℝ} {K Mx My : ℝ≥0∞} {x y : Rd d}
    (h : ENNReal.ofReal |c| ≤ K * (Mx + My) * edist x y ^ 2) (hK : K ≠ ⊤) (hx : Mx ≠ ⊤)
    (hy : My ≠ ⊤) : |c| ≤ K.toReal * ‖y - x‖ ^ 2 * (Mx.toReal + My.toReal) := by
  have hfin : K * (Mx + My) * edist x y ^ 2 ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top hK (ENNReal.add_ne_top.2 ⟨hx, hy⟩))
      (ENNReal.pow_ne_top (edist_ne_top x y))
  rw [ENNReal.ofReal_le_iff_le_toReal hfin, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_add hx hy, ENNReal.toReal_pow, edist_dist, ENNReal.toReal_ofReal dist_nonneg,
    dist_eq_norm, norm_sub_rev] at h
  linarith

/-- **Subgoal** (Proposition 5.5): `t_i > 0` for `i ≥ 1`. -/
theorem pos_left_of_one_le (π : Partition T) (i : Fin π.m) (hi : 1 ≤ i.val) : 0 < π.left i := by
  have h := π.strictMono (show (0 : Fin (π.m + 1)) < i.castSucc by rw [Fin.lt_def]; simp; omega)
  rwa [π.t_zero] at h

/-- **Subgoal** (Proposition 5.5, eq. (endpoint-control)): under eq. (16) with `r = min(p, 2)` and
`M₂ < ∞`, for `f ∈ W^{2,1}` with `∇²f ∈ L^p` and `g = M|∇²f|` (finite-valued version), outside a
polar set, almost surely the covariation and Taylor remainder sums over `i ≥ 1` satisfy
`limsup_n ∑_{i ≥ 1} |…| ≤ C d (1 + M₂) ∫_0^T g(B(s)) ds` (Theorem 2.3 in both directions + Lemma C.1;
all positive partition points are a.s. points where `M|∇²f| < ∞`, hence Lebesgue points of `f` and
`∇f`). -/
theorem exists_polar_ae_limsup_le (hd : 0 < d) (hT : 0 < T) {p : ℝ} (hp : 1 < p)
    {π : ℕ → Partition T} (hπ : MeshSummable π (min p 2))
    (hM : BddAbove (successiveRatioBound.ratios π)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : Rd d → ℝ) (G : Rd d → Rd d) (H : Rd d → (Rd d →L[ℝ] Rd d)),
      MemW 2 1 f → IsWeakGradient f G → IsWeakHessian f H → Measurable (fun z => ‖H z‖) →
      ∫⁻ z, ‖H z‖ₑ ^ p ≠ ∞ →
      ∃ E : Set (Rd d), IsBrownianPolar d T E ∧ ∀ x ∉ E,
        ∀ᵐ ω ∂CanonicalWienerSpace.P (T := T) x,
          (IsBoundedUnder (· ≤ ·) atTop (fun n => covRemSum G (π n) ω) ∧
            limsup (fun n => covRemSum G (π n) ω) atTop ≤
              C * (d * (1 + successiveRatioBound π) *
                ∫ s in (0 : ℝ)..T, maxFn H (CanonicalWienerSpace.B s ω))) ∧
          (IsBoundedUnder (· ≤ ·) atTop (fun n => taylorRemSum f G (π n) ω) ∧
            limsup (fun n => taylorRemSum f G (π n) ω) atTop ≤
              C * (d * (1 + successiveRatioBound π) *
                ∫ s in (0 : ℝ)..T, maxFn H (CanonicalWienerSpace.B s ω))) := by
  obtain ⟨C₀, hC₀⟩ := cov_le hd
  obtain ⟨C₁, hC₁⟩ := taylor_le hd
  refine ⟨2 * C₀ + C₁, by positivity, fun f G H hf hG hH hHm hHp => ?_⟩
  set g : Rd d → ℝ := maxFn H with hgdef
  have hgfull : ∀ z, localMaximalFunction.full H z = localMaximalFunction.full (fun z => ‖H z‖) z :=
    fun z => (full_norm H z).symm
  have hgm : Measurable g := by
    have : g = fun z => (localMaximalFunction.full (fun z => ‖H z‖) z).toReal := by
      funext z; simp only [hgdef, maxFn, hgfull]
    rw [this]; exact (localMaximalFunction.measurable_full _).ennreal_toReal
  have hg0 : ∀ z, 0 ≤ g z := fun z => ENNReal.toReal_nonneg
  have hp0 : (0 : ℝ) < p := by linarith
  have hgLp : MemLp g (ENNReal.ofReal p) := by
    rw [memLp_iff, eLpNorm_eq_lintegral_rpow_enorm_toReal
      (by rw [Ne, ENNReal.ofReal_eq_zero, not_le]; exact hp0) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hp0.le]
    rotate_left
    · exact hgm.aestronglyMeasurable
    refine ENNReal.rpow_lt_top_of_nonneg (by positivity) ?_
    have hfin : ∫⁻ z, localMaximalFunction.full (fun z => ‖H z‖) z ^ p ≠ ∞ := by
      refine ne_top_of_le_ne_top ?_ (hardyLittlewood.lintegral_rpow_le_full hHm hp)
      refine ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (by finiteness)) ?_) (by simpa [enorm_norm] using hHp)
      exact ENNReal.div_ne_top (ENNReal.rpow_ne_top_of_nonneg (by linarith) (by simp))
        (by simp [hp])
    refine ne_top_of_le_ne_top hfin (lintegral_mono fun z => ?_)
    simp only [hgdef, maxFn, hgfull]
    rw [Real.enorm_eq_ofReal ENNReal.toReal_nonneg]
    exact ENNReal.rpow_le_rpow ENNReal.ofReal_toReal_le hp0.le
  set N := {z | localMaximalFunction.full (fun z => ‖H z‖) z = ⊤}
  have hN : volume N = 0 := volume_full_eq_top hHm hp (by simpa [enorm_norm] using hHp)
  obtain ⟨E, hE, H1⟩ := lemma_C_1 hd hT hp hπ hM hgm hg0 hgLp
  refine ⟨E, hE, fun x hx => ?_⟩
  filter_upwards [H1 x hx, ae_forall_notMem_of_null x π hN] with ω hC hgood
  obtain ⟨hb, hl⟩ := hC
  have hfin : ∀ n (j : Fin ((π n).m + 1)), 0 < (π n).t j →
      localMaximalFunction.full H (CanonicalWienerSpace.B ((π n).t j) ω) ≠ ⊤ := by
    intro n j hj h
    exact hgood n j hj (by simp only [N, mem_ofPred_eq]; rw [← hgfull]; exact h)
  have hfl : ∀ n (i : Fin (π n).m), 1 ≤ i.val →
      localMaximalFunction.full H (CanonicalWienerSpace.B ((π n).left i) ω) ≠ ⊤ := fun n i hi =>
    hfin n i.castSucc (pos_left_of_one_le (π n) i hi)
  have hfr : ∀ n (i : Fin (π n).m), 1 ≤ i.val →
      localMaximalFunction.full H (CanonicalWienerSpace.B ((π n).right i) ω) ≠ ⊤ := fun n i hi =>
    hfin n i.succ ((pos_left_of_one_le (π n) i hi).trans ((π n).left_lt_right i))
  have hCC : (0 : ℝ) ≤ 2 * C₀ + C₁ := by positivity
  refine ⟨limsup_le_of_le_mul hCC (fun n => Finset.sum_nonneg fun i _ => abs_nonneg _)
    (fun n => ?_) hb hl, limsup_le_of_le_mul hCC
    (fun n => Finset.sum_nonneg fun i _ => abs_nonneg _) (fun n => ?_) hb hl⟩
  · unfold covRemSum
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => ?_
    have hi' : 1 ≤ i.val := (Finset.mem_filter.1 hi).2
    have h := abs_le_of_ofReal_le (hC₀ f G H hf hG hH _ _ (hfl n i hi') (hfr n i hi'))
      (ENNReal.mul_ne_top (by norm_num) ENNReal.coe_ne_top) (hfl n i hi') (hfr n i hi')
    refine h.trans ?_
    have hnn : 0 ≤ ‖CanonicalWienerSpace.B ((π n).right i) ω -
        CanonicalWienerSpace.B ((π n).left i) ω‖ ^ 2 *
          (g (CanonicalWienerSpace.B ((π n).left i) ω) + g (CanonicalWienerSpace.B ((π n).right i) ω)) :=
      mul_nonneg (sq_nonneg _) (add_nonneg (hg0 _) (hg0 _))
    have hK : (2 * (C₀ : ℝ≥0∞)).toReal = 2 * (C₀ : ℝ) := by simp
    rw [hK]
    simp only [hgdef, maxFn] at hnn ⊢
    nlinarith [NNReal.coe_nonneg C₁]
  · unfold taylorRemSum
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => ?_
    have hi' : 1 ≤ i.val := (Finset.mem_filter.1 hi).2
    have h := abs_le_of_ofReal_le (hC₁ f G H hf hG hH _ _ (hfl n i hi') (hfr n i hi'))
      ENNReal.coe_ne_top (hfl n i hi') (hfr n i hi')
    refine h.trans ?_
    have hnn : 0 ≤ ‖CanonicalWienerSpace.B ((π n).right i) ω -
        CanonicalWienerSpace.B ((π n).left i) ω‖ ^ 2 *
          (g (CanonicalWienerSpace.B ((π n).left i) ω) + g (CanonicalWienerSpace.B ((π n).right i) ω)) :=
      mul_nonneg (sq_nonneg _) (add_nonneg (hg0 _) (hg0 _))
    simp only [ENNReal.coe_toReal]
    simp only [hgdef, maxFn] at hnn ⊢
    nlinarith [NNReal.coe_nonneg C₀]

end proposition_5_5

end WeakPathwiseIto
