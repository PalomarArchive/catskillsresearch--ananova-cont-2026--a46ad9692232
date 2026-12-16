/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache-2.0 license as described in file LICENSE.
-/
module

public import Mathlib
public import WeakPathwiseIto.Appendix.AppendixBEq41Rewards
public import WeakPathwiseIto.Stochastic.VonBahrEsseen

/-!
# Theorem 5.2 (v3), Appendix B, eqs. (39)–(41): the original authors' proof

This file follows the martingale argument of Ananova–Cont (v3, Appendix B) for eqs. (39)–(41):

* the martingale differences `D_i(h) = Y_i(h) - E_x[Y_i(h) | 𝓕_{t_i}]` (genuine conditional
  expectations, `condExp`, for the filtration `𝓕_{t_0} ≤ … ≤ 𝓕_{t_m}` of the partition);
* eq. (39) (`vonBahrEsseen.eq_39`), conditional Jensen (`vonBahrEsseen.lintegral_rpow_sub_condExp_le`),
  eq. (38) and Borel–Cantelli give eq. (40) (`appendix_B_original.eq_40`):
  `max_{k ≤ m(n)} |∑_{i<k} D_i(h)| → 0` almost surely;
* the conditional means are identified with the explicit Gaussian integrals
  `E_x[Y_i | 𝓕_{t_i}] = ∫ p_{Δt_i}(u) Φ_{Δt_i}(b_i, u) du` and
  `E_x[V_i | 𝓕_{t_i}] = ∫_0^{Δt_i} P_u(Mh)(b_i) du`, bounded by eq. (37) (`a = 1`), `s = cu` and
  eq. (35): `E_x[Y_i | 𝓕_{t_i}] ≤ C E_x[V_i(h) | 𝓕_{t_i}]`, `V_i(h) = ∫_{t_i}^{t_{i+1}} Mh(B(s)) ds`;
* Jensen (Hölder) `∑_i E_x V_i^r ≤ |π_n|^{r-1} E_x ∫_0^T (Mh)^r(B)`, eq. (39) and Borel–Cantelli for
  the martingale differences of `V_i(h)`, and the combination give eq. (41)
  (`appendix_B_original.eq_41`).

**Route notes.** (i) eq. (39) is proved by von Bahr–Esseen + Doob `L^r` instead of discrete BDG
(see `Stochastic/VonBahrEsseen.lean`); (ii) the conditional means are computed explicitly against
the Gaussian increment law (Markov property, `lintegral_past_increment` and
`lintegral_mul_timeIntegral_eq`) and identified with `condExp` by the defining property.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Set ProbabilityTheory
open scoped ENNReal NNReal

namespace WeakPathwiseIto

namespace appendix_B_original

open appendix_B

/-! ### Generic martingale step (eqs. (39)–(40) on an abstract probability space) -/

section generic

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

/-- **Subgoal** (Theorem 5.2, Appendix B, eq. (40), abstract form): let, for each `n`, `X^n_i` be
`𝓕^n_{i+1}`-measurable and in `L^r`, `1 < r ≤ 2`, with `∑_n ∑_{i<m(n)} E|X^n_i|^r < ∞`. Then the
martingale differences `D^n_i = X^n_i - E[X^n_i | 𝓕^n_i]` satisfy
`max_{k ≤ m(n)} |∑_{i<k} D^n_i| → 0` almost surely (eq. (39), conditional Jensen, Borel–Cantelli). -/
theorem ae_tendsto_sup_sum_sub_condExp [IsFiniteMeasure μ] {𝓕 : ℕ → Filtration ℕ mΩ}
    {X : ℕ → ℕ → Ω → ℝ} {m : ℕ → ℕ} {r : ℝ} (hr1 : 1 < r) (hr2 : r ≤ 2)
    (hXm : ∀ n i, StronglyMeasurable[𝓕 n (i + 1)] (X n i))
    (hXr : ∀ n i, MemLp (X n i) (ENNReal.ofReal r) μ)
    (hsum : ∑' n, ∑ i ∈ Finset.range (m n), ∫⁻ ω, ‖X n i ω‖ₑ ^ r ∂μ ≠ ∞) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => ⨆ k ∈ Finset.range (m n + 1),
      ‖∑ i ∈ Finset.range k, (X n i ω - (μ[X n i | 𝓕 n i]) ω)‖ₑ) atTop (𝓝 0) := by
  have hr0 : 0 < r := by linarith
  have hr1' : (1 : ℝ≥0∞) ≤ ENNReal.ofReal r := by simp [hr1.le]
  set D : ℕ → ℕ → Ω → ℝ := fun n i => X n i - μ[X n i | 𝓕 n i] with hD
  have hDm : ∀ n i, StronglyMeasurable[𝓕 n (i + 1)] (D n i) := fun n i =>
    (hXm n i).sub (stronglyMeasurable_condExp.mono ((𝓕 n).mono (Nat.le_succ i)))
  have hDr : ∀ n i, MemLp (D n i) (ENNReal.ofReal r) μ := fun n i =>
    (hXr n i).sub ((hXr n i).condExp hr1')
  have hD0 : ∀ n i, μ[D n i | 𝓕 n i] =ᵐ[μ] 0 := by
    intro n i
    have hi := (hXr n i).integrable hr1'
    filter_upwards [condExp_sub hi integrable_condExp (𝓕 n i)] with ω hω
    rw [hω, condExp_of_stronglyMeasurable ((𝓕 n).le i) stronglyMeasurable_condExp
      integrable_condExp]
    simp
  set S : ℕ → Ω → ℝ≥0∞ := fun n ω =>
    ⨆ k ∈ Finset.range (m n + 1), ‖∑ i ∈ Finset.range k, D n i ω‖ₑ with hS
  have hSm : ∀ n, Measurable (S n) := by
    intro n
    refine Measurable.iSup fun k => Measurable.iSup fun _ => ?_
    exact (Finset.measurable_sum _ fun i _ =>
      ((hDm n i).mono ((𝓕 n).le _)).measurable).enorm
  have hc1 : ENNReal.ofReal (r / (r - 1)) ^ r ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg hr0.le ENNReal.ofReal_ne_top
  have hc2 : (2 : ℝ≥0∞) ^ r ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg hr0.le (by simp)
  have hmom : ∀ n, ∫⁻ ω, S n ω ^ r ∂μ ≤ ENNReal.ofReal (r / (r - 1)) ^ r * (2 * (2 ^ r *
      ∑ i ∈ Finset.range (m n), ∫⁻ ω, ‖X n i ω‖ₑ ^ r ∂μ)) := by
    intro n
    refine (vonBahrEsseen.eq_39 hr1 hr2 (hDm n) (hDr n) (hD0 n) (m n)).trans ?_
    refine mul_le_mul' le_rfl (mul_le_mul' le_rfl ?_)
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ =>
      vonBahrEsseen.lintegral_rpow_sub_condExp_le hr1.le (hXr n i)
  have htsum : ∑' n, ∫⁻ ω, S n ω ^ r ∂μ < ∞ := by
    refine lt_of_le_of_lt (ENNReal.tsum_le_tsum hmom) ?_
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]
    exact (ENNReal.mul_ne_top hc1 (ENNReal.mul_ne_top (by simp)
      (ENNReal.mul_ne_top hc2 hsum))).lt_top
  have hae := ae_tendsto_zero_of_tsum_lintegral_lt_top
    (fun n => ((hSm n).pow_const r).aemeasurable) htsum
  filter_upwards [hae] with ω hω
  have h1 : Tendsto (fun n => (S n ω ^ r) ^ r⁻¹) atTop (𝓝 0) := by
    have := ((ENNReal.continuous_rpow_const (y := r⁻¹)).tendsto 0).comp hω
    rwa [ENNReal.zero_rpow_of_pos (inv_pos.2 hr0)] at this
  exact h1.congr fun n => ENNReal.rpow_rpow_inv hr0.ne' _

/-- **Subgoal** (Theorem 5.2, Appendix B): identification of a conditional expectation by its
defining property: if `M` is `𝓖`-measurable and `∫_A Y = ∫_A M` for all `A ∈ 𝓖`, `E Y < ∞`, then
`E[Y | 𝓖] = M` a.s. (as real numbers). -/
theorem condExp_toReal_ae_eq [IsFiniteMeasure μ] {m : MeasurableSpace Ω} (hm : m ≤ mΩ)
    {Y M : Ω → ℝ≥0∞} (hY : Measurable[mΩ] Y) (hM : Measurable[m] M) (hYfin : ∫⁻ ω, Y ω ∂μ ≠ ∞)
    (hset : ∀ A, MeasurableSet[m] A → ∫⁻ ω in A, Y ω ∂μ = ∫⁻ ω in A, M ω ∂μ) :
    μ[fun ω => (Y ω).toReal | m] =ᵐ[μ] fun ω => (M ω).toReal := by
  have hM0 : Measurable[mΩ] M := hM.mono hm le_rfl
  have hMfin : ∫⁻ ω, M ω ∂μ ≠ ∞ := by
    have := hset univ MeasurableSet.univ
    rw [Measure.restrict_univ] at this
    rwa [← this]
  have hYi : Integrable (fun ω => (Y ω).toReal) μ :=
    integrable_toReal_of_lintegral_ne_top hY.aemeasurable hYfin
  have hMi : Integrable (fun ω => (M ω).toReal) μ :=
    integrable_toReal_of_lintegral_ne_top hM0.aemeasurable hMfin
  have hYlt := ae_lt_top' hY.aemeasurable hYfin
  have hMlt := ae_lt_top' hM0.aemeasurable hMfin
  refine (ae_eq_condExp_of_forall_setIntegral_eq hm hYi (fun s _ _ => hMi.integrableOn)
    (fun s hs _ => ?_) (Measurable.ennreal_toReal hM).aestronglyMeasurable).symm
  rw [integral_toReal hM0.aemeasurable.restrict (ae_restrict_of_ae hMlt),
    integral_toReal hY.aemeasurable.restrict (ae_restrict_of_ae hYlt), hset s hs]

/-- **Subgoal**: `‖t.toReal‖ₑ ≤ t`. -/
theorem enorm_toReal_le (t : ℝ≥0∞) : ‖t.toReal‖ₑ ≤ t := by
  rw [Real.enorm_of_nonneg ENNReal.toReal_nonneg]
  exact ENNReal.ofReal_toReal_le

/-- **Subgoal**: `a ≤ 1 + a^p` for `p ≥ 1`. -/
theorem le_one_add_rpow (a : ℝ≥0∞) {p : ℝ} (hp : 1 ≤ p) : a ≤ 1 + a ^ p := by
  by_cases ha : a ≤ 1
  · exact ha.trans le_self_add
  · have ha' : 1 ≤ a := (not_le.1 ha).le
    calc a = a ^ (1 : ℝ) := (ENNReal.rpow_one a).symm
      _ ≤ a ^ p := ENNReal.rpow_le_rpow_of_exponent_le ha' hp
      _ ≤ _ := le_add_self

/-- **Subgoal**: on a probability space, `E Y ≤ 1 + E Y^p` (`p ≥ 1`). -/
theorem lintegral_ne_top_of_rpow [IsProbabilityMeasure μ] {Y : Ω → ℝ≥0∞} {p : ℝ} (hp : 1 ≤ p)
    (hfin : ∫⁻ ω, Y ω ^ p ∂μ ≠ ∞) : ∫⁻ ω, Y ω ∂μ ≠ ∞ := by
  refine ne_top_of_le_ne_top (b := ∫⁻ ω, (1 + Y ω ^ p) ∂μ) ?_ (lintegral_mono fun ω =>
    le_one_add_rpow _ hp)
  rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, one_mul]
  exact ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, hfin⟩

/-- **Subgoal**: `Y.toReal ∈ L^r` when `E Y^r < ∞`. -/
theorem memLp_toReal_of_lintegral_rpow {Y : Ω → ℝ≥0∞} (hY : Measurable Y) {r : ℝ} (hr : 0 < r)
    (hfin : ∫⁻ ω, Y ω ^ r ∂μ ≠ ∞) : MemLp (fun ω => (Y ω).toReal) (ENNReal.ofReal r) μ := by
  have h := vonBahrEsseen.lintegral_enorm_rpow_eq_eLpNorm (μ := μ) (f := fun ω => (Y ω).toReal) hr
    hY.ennreal_toReal.aestronglyMeasurable
  have h2 : eLpNorm (fun ω => (Y ω).toReal) (ENNReal.ofReal r) μ ^ r ≠ ∞ := by
    rw [← h]
    exact ne_top_of_le_ne_top hfin (lintegral_mono fun ω =>
      ENNReal.rpow_le_rpow (enorm_toReal_le _) hr.le)
  have hlt : eLpNorm (fun ω => (Y ω).toReal) (ENNReal.ofReal r) μ < ∞ :=
    (ENNReal.rpow_lt_top_iff_of_pos hr).1 h2.lt_top
  exact hlt

/-- **Subgoal** (Hölder/Jensen on an interval): `(∫_s f)^r ≤ |s|^{r-1} ∫_s f^r`, `r > 1`. -/
theorem rpow_setLIntegral_le {s : Set ℝ} {f : ℝ → ℝ≥0∞} (hf : AEMeasurable f (volume.restrict s))
    {r : ℝ} (hr : 1 < r) :
    (∫⁻ t in s, f t) ^ r ≤ volume s ^ (r - 1) * ∫⁻ t in s, f t ^ r := by
  have hr0 : 0 < r := by linarith
  have hq : r.HolderConjugate (r / (r - 1)) := (Real.holderConjugate_iff_eq_conjExponent hr).2 rfl
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict s) hq hf
    (aemeasurable_const (b := (1 : ℝ≥0∞)))
  simp only [Pi.mul_apply, mul_one, ENNReal.one_rpow, lintegral_const, Measure.restrict_apply_univ,
    one_mul] at h
  refine (ENNReal.rpow_le_rpow h hr0.le).trans (le_of_eq ?_)
  rw [ENNReal.mul_rpow_of_nonneg _ _ hr0.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
    one_div_mul_cancel hr0.ne', ENNReal.rpow_one, mul_comm]
  congr 2
  field_simp

end generic

/-! ### The filtration of a partition and finite sequences -/

variable {d : ℕ} {T : ℝ}

/-- The filtration `𝓕_{t_0} ≤ 𝓕_{t_1} ≤ … ≤ 𝓕_{t_m}` of a partition (constant from `i = m` on). -/
def partFiltration (π : Partition T) :
    Filtration ℕ (inferInstance : MeasurableSpace (CanonicalWienerSpace d T)) where
  seq i := IsItoIntegral.naturalSigma d T (π.t ⟨min i π.m, Nat.lt_succ_of_le (min_le_right _ _)⟩)
  mono' _ _ hij := itoL2.naturalSigma_mono (π.strictMono.monotone
    (Fin.mk_le_mk.2 (min_le_min_right _ hij)))
  le' _ := itoL2.naturalSigma_le _

/-- **Subgoal**: `𝓕^π_i = 𝓕_{t_i}` for `i < m`. -/
theorem partFiltration_of_lt (π : Partition T) {i : ℕ} (hi : i < π.m) :
    partFiltration (d := d) π i = IsItoIntegral.naturalSigma d T (π.left ⟨i, hi⟩) := by
  change IsItoIntegral.naturalSigma d T (π.t ⟨min i π.m, _⟩) = _
  unfold Partition.left
  congr 2
  ext
  simp [min_eq_left hi.le]

/-- **Subgoal**: `𝓕^π_{i+1} = 𝓕_{t_{i+1}}` for `i < m`. -/
theorem partFiltration_succ_of_lt (π : Partition T) {i : ℕ} (hi : i < π.m) :
    partFiltration (d := d) π (i + 1) = IsItoIntegral.naturalSigma d T (π.right ⟨i, hi⟩) := by
  change IsItoIntegral.naturalSigma d T (π.t ⟨min (i + 1) π.m, _⟩) = _
  unfold Partition.right
  congr 2
  ext
  simp [min_eq_left (Nat.succ_le_of_lt hi)]

/-- A family indexed by the intervals of `π`, extended by `0` to all `i ∈ ℕ`. -/
def finSeq (π : Partition T) (f : Fin π.m → CanonicalWienerSpace d T → ℝ) (i : ℕ)
    (ω : CanonicalWienerSpace d T) : ℝ :=
  if h : i < π.m then f ⟨i, h⟩ ω else 0

/-- **Subgoal**: sums over `range m` of a `finSeq`. -/
theorem sum_range_eq_sum_fin {M : Type*} [AddCommMonoid M] (π : Partition T) (F : ℕ → M)
    (g : Fin π.m → M) (hF : ∀ i : Fin π.m, F i = g i) :
    ∑ i ∈ Finset.range π.m, F i = ∑ i, g i := by
  rw [← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_congr rfl fun i _ => hF i

/-- **Subgoal**. -/
theorem finSeq_fin (π : Partition T) (f : Fin π.m → CanonicalWienerSpace d T → ℝ) (i : Fin π.m) :
    finSeq π f i = f i := by
  funext ω
  simp [finSeq, i.2]

/-- **Subgoal**: adaptedness of a `finSeq`. -/
theorem stronglyMeasurable_finSeq (π : Partition T) {f : Fin π.m → CanonicalWienerSpace d T → ℝ}
    (hf : ∀ i, Measurable[IsItoIntegral.naturalSigma d T (π.right i)] (f i)) (i : ℕ) :
    StronglyMeasurable[partFiltration (d := d) π (i + 1)] (finSeq π f i) := by
  by_cases hi : i < π.m
  · have : finSeq π f i = f ⟨i, hi⟩ := by funext ω; simp [finSeq, hi]
    rw [this, partFiltration_succ_of_lt π hi]
    exact (hf _).stronglyMeasurable
  · have : finSeq π f i = fun _ => 0 := by funext ω; simp [finSeq, hi]
    rw [this]
    exact stronglyMeasurable_const

/-- **Subgoal**. -/
theorem memLp_finSeq (π : Partition T) {f : Fin π.m → CanonicalWienerSpace d T → ℝ}
    {p : ℝ≥0∞} {μ : Measure (CanonicalWienerSpace d T)} (hf : ∀ i, MemLp (f i) p μ) (i : ℕ) :
    MemLp (finSeq π f i) p μ := by
  by_cases hi : i < π.m
  · have : finSeq π f i = f ⟨i, hi⟩ := by funext ω; simp [finSeq, hi]
    rw [this]
    exact hf _
  · have : finSeq π f i = 0 := by funext ω; simp [finSeq, hi]
    rw [this]
    exact MemLp.zero

/-! ### The interval rewards and their conditional means -/

/-- `Y_i` as a sequence of real random variables (eq. (36)). -/
def rewardSeq (Φ : ℝ → Rd d × Rd d → ℝ≥0∞) (π : Partition T) : ℕ → CanonicalWienerSpace d T → ℝ :=
  finSeq π fun i ω => (reward Φ π i ω).toReal

/-- `V_i(G) = ∫_{t_i}^{t_{i+1}} G(B(s)) ds` as a sequence of real random variables. -/
def timeSeq (G : Rd d → ℝ≥0∞) (π : Partition T) : ℕ → CanonicalWienerSpace d T → ℝ :=
  finSeq π fun i ω => (timeIntegral G π i ω).toReal

/-- The conditional mean `E_x[Y_i | 𝓕_{t_i}] = ∫ p_{Δt_i}(u) Φ_{Δt_i}(b_i, u) du` (Markov property). -/
def rewardMean (Φ : ℝ → Rd d × Rd d → ℝ≥0∞) (π : Partition T) (i : Fin π.m)
    (ω : CanonicalWienerSpace d T) : ℝ≥0∞ :=
  ∫⁻ u, ENNReal.ofReal (heatKernel d (π.right i - π.left i) u) *
    Φ (π.right i - π.left i) (CanonicalWienerSpace.B (π.left i) ω, u)

/-- **Subgoal**: `Y_i` is `𝓕_{t_{i+1}}`-measurable. -/
theorem measurable_reward_naturalSigma {Φ : ℝ → Rd d × Rd d → ℝ≥0∞} (hΦ : ∀ τ, Measurable (Φ τ))
    (π : Partition T) (i : Fin π.m) :
    Measurable[IsItoIntegral.naturalSigma d T (π.right i)] (reward Φ π i) := by
  have h1 : Measurable[IsItoIntegral.naturalSigma d T (π.right i)]
      (CanonicalWienerSpace.B (d := d) (T := T) (π.left i)) :=
    itoL2.measurable_B_naturalSigma (π.t_mem i.castSucc) (π.left_lt_right i).le
  have h2 : Measurable[IsItoIntegral.naturalSigma d T (π.right i)]
      (CanonicalWienerSpace.B (d := d) (T := T) (π.right i)) :=
    itoL2.measurable_B_naturalSigma (π.t_mem i.succ) le_rfl
  exact (hΦ _).comp (h1.prodMk (h2.sub h1))

/-- **Subgoal**: the conditional mean is `𝓕_{t_i}`-measurable. -/
theorem measurable_rewardMean {Φ : ℝ → Rd d × Rd d → ℝ≥0∞} (hΦ : ∀ τ, Measurable (Φ τ))
    (π : Partition T) (i : Fin π.m) :
    Measurable[IsItoIntegral.naturalSigma d T (π.left i)] (rewardMean Φ π i) := by
  have hB : Measurable[IsItoIntegral.naturalSigma d T (π.left i)]
      (CanonicalWienerSpace.B (d := d) (T := T) (π.left i)) :=
    itoL2.measurable_B_naturalSigma (π.t_mem i.castSucc) le_rfl
  have hF : Measurable fun y : Rd d => ∫⁻ u, ENNReal.ofReal (heatKernel d (π.right i - π.left i) u) *
      Φ (π.right i - π.left i) (y, u) :=
    (((measurable_heatKernel (d := d) (π.right i - π.left i)).comp measurable_snd).mul
      (hΦ _)).lintegral_prod_right'
  exact hF.comp hB

/-- **Subgoal** (Markov property): `∫_A Y_i dP_x = ∫_A E_x[Y_i | 𝓕_{t_i}] dP_x` for
`A ∈ 𝓕_{t_i}`. -/
theorem setLIntegral_reward_eq (x : Rd d) {Φ : ℝ → Rd d × Rd d → ℝ≥0∞}
    (hΦ : ∀ τ, Measurable (Φ τ)) (π : Partition T) (i : Fin π.m) {A : Set (CanonicalWienerSpace d T)}
    (hA : MeasurableSet[IsItoIntegral.naturalSigma d T (π.left i)] A) :
    ∫⁻ ω in A, reward Φ π i ω ∂CanonicalWienerSpace.P (T := T) x =
      ∫⁻ ω in A, rewardMean Φ π i ω ∂CanonicalWienerSpace.P (T := T) x := by
  have hA0 : MeasurableSet A := itoL2.naturalSigma_le _ _ hA
  rw [← lintegral_indicator hA0, ← lintegral_indicator hA0]
  have hZ : Measurable[IsItoIntegral.naturalSigma d T (π.left i)] fun ω =>
      (A.indicator (fun _ => (1 : ℝ≥0∞)) ω, CanonicalWienerSpace.B (d := d) (T := T) (π.left i) ω) :=
    (measurable_const.indicator hA).prodMk
      (itoL2.measurable_B_naturalSigma (π.t_mem i.castSucc) le_rfl)
  have hΨ : Measurable fun q : (ℝ≥0∞ × Rd d) × Rd d =>
      q.1.1 * Φ (π.right i - π.left i) (q.1.2, q.2) :=
    measurable_fst.fst.mul ((hΦ _).comp (measurable_fst.snd.prodMk measurable_snd))
  have h := lintegral_past_increment (s := π.left i) (t := π.right i) x (π.t_mem i.castSucc).1
    (π.left_lt_right i) (π.t_mem i.succ).2 hZ hΨ
  simp only at h
  calc ∫⁻ ω, A.indicator (reward Φ π i) ω ∂CanonicalWienerSpace.P (T := T) x
      = ∫⁻ ω, A.indicator (fun _ => (1 : ℝ≥0∞)) ω * Φ (π.right i - π.left i)
          (CanonicalWienerSpace.B (π.left i) ω,
            CanonicalWienerSpace.B (π.right i) ω - CanonicalWienerSpace.B (π.left i) ω)
          ∂CanonicalWienerSpace.P (T := T) x := by
        refine lintegral_congr fun ω => ?_
        by_cases hω : ω ∈ A <;> simp [hω, reward]
    _ = _ := h
    _ = ∫⁻ ω, A.indicator (rewardMean Φ π i) ω ∂CanonicalWienerSpace.P (T := T) x := by
        refine lintegral_congr fun ω => ?_
        by_cases hω : ω ∈ A <;> simp [hω, rewardMean]

/-- **Subgoal** (Markov property for time integrals):
`∫_A V_i(G) dP_x = ∫_A ∫_0^{Δt_i} P_u G(b_i) du dP_x` for `A ∈ 𝓕_{t_i}`. -/
theorem setLIntegral_timeIntegral_eq (x : Rd d) (π : Partition T) (i : Fin π.m)
    {G : Rd d → ℝ≥0∞} (hG : Measurable G) {A : Set (CanonicalWienerSpace d T)}
    (hA : MeasurableSet[IsItoIntegral.naturalSigma d T (π.left i)] A) :
    ∫⁻ ω in A, timeIntegral G π i ω ∂CanonicalWienerSpace.P (T := T) x =
      ∫⁻ ω in A, heatMean G π i ω ∂CanonicalWienerSpace.P (T := T) x := by
  have hA0 : MeasurableSet A := itoL2.naturalSigma_le _ _ hA
  rw [← lintegral_indicator hA0, ← lintegral_indicator hA0]
  have h := lintegral_mul_timeIntegral_eq x π i (Z := A.indicator fun _ => (1 : ℝ≥0∞))
    (measurable_const.indicator hA) hG
  calc ∫⁻ ω, A.indicator (timeIntegral G π i) ω ∂CanonicalWienerSpace.P (T := T) x
      = ∫⁻ ω, A.indicator (fun _ => (1 : ℝ≥0∞)) ω * timeIntegral G π i ω
          ∂CanonicalWienerSpace.P (T := T) x := by
        refine lintegral_congr fun ω => ?_
        by_cases hω : ω ∈ A <;> simp [hω]
    _ = _ := h
    _ = _ := by
        refine lintegral_congr fun ω => ?_
        by_cases hω : ω ∈ A <;> simp [hω]

/-- **Subgoal** (conditional means, before eq. (41)): if the one-step mean of `Φ` obeys eq. (37)
with `a = 1` and `g = |h|`, then `E_x[Y_i | 𝓕_{t_i}] ≤ C C' ∫_0^{Δt_i} P_u(Mh)(b_i) du`
(substitution `s = 16u` and eq. (35)); `C'` depends only on `d`. -/
theorem rewardMean_le (hd : 0 < d) :
    ∃ C' : ℝ≥0∞, C' ≠ ⊤ ∧ ∀ {Φ : ℝ → Rd d × Rd d → ℝ≥0∞}, (∀ τ, Measurable (Φ τ)) →
      ∀ {C : ℝ} {h : Rd d → ℝ}, Measurable h →
      (∀ τ : ℝ, 0 < τ → ∀ y : Rd d, ∫⁻ u, ENNReal.ofReal (heatKernel d τ u) * Φ τ (y, u) ≤
        ENNReal.ofReal C * ∫⁻ s in Ioc 0 (16 * τ),
          brownianHitting.heatSemigroup d s (fun z => ‖h z‖ₑ) y) →
      ∀ (π : Partition T) (i : Fin π.m) (ω : CanonicalWienerSpace d T),
        rewardMean Φ π i ω ≤
          ENNReal.ofReal C * C' * heatMean (localMaximalFunction.full h) π i ω := by
  obtain ⟨C₀, hC₀, hM⟩ := semigroup_maximal (d := d) hd (c := 16) (by norm_num)
  refine ⟨16 * C₀, ENNReal.mul_ne_top (by simp) hC₀.ne, ?_⟩
  intro Φ hΦ C h hh hb π i ω
  set τ := π.right i - π.left i
  have hτ : 0 < τ := sub_pos.2 (π.left_lt_right i)
  set y := CanonicalWienerSpace.B (π.left i) ω
  calc rewardMean Φ π i ω = ∫⁻ u, ENNReal.ofReal (heatKernel d τ u) * Φ τ (y, u) := rfl
    _ ≤ ENNReal.ofReal C * ∫⁻ s in Ioc 0 (16 * τ),
          brownianHitting.heatSemigroup d s (fun z => ‖h z‖ₑ) y := hb τ hτ y
    _ = ENNReal.ofReal C * (ENNReal.ofReal 16 * ∫⁻ u in Ioc 0 τ,
          brownianHitting.heatSemigroup d (16 * u) (fun z => ‖h z‖ₑ) y) := by
        rw [setLIntegral_Ioc_mul (by norm_num : (0 : ℝ) < 16) τ]
    _ ≤ ENNReal.ofReal C * (ENNReal.ofReal 16 * ∫⁻ u in Ioc 0 τ,
          C₀ * brownianHitting.heatSemigroup d u (localMaximalFunction.full h) y) := by
        refine mul_le_mul' le_rfl (mul_le_mul' le_rfl (setLIntegral_mono' measurableSet_Ioc
          fun u hu => hM u hu.1 h hh.aestronglyMeasurable y))
    _ = ENNReal.ofReal C * (16 * C₀) * heatMean (localMaximalFunction.full h) π i ω := by
        rw [lintegral_const_mul' _ _ hC₀.ne, ENNReal.ofReal_ofNat]
        unfold heatMean
        ring

/-! ### Eqs. (40) and (41) by the original route -/

/-- **Subgoal**: a term of a finite double series is finite. -/
theorem lintegral_ne_top_of_tsum {π : ℕ → Partition T} {μ : Measure (CanonicalWienerSpace d T)}
    {F : ∀ n, Fin (π n).m → CanonicalWienerSpace d T → ℝ≥0∞}
    (hsum : ∑' n, ∑ i, ∫⁻ ω, F n i ω ∂μ ≠ ∞) (n : ℕ) (i : Fin (π n).m) :
    ∫⁻ ω, F n i ω ∂μ ≠ ∞ := by
  refine ne_top_of_le_ne_top hsum ?_
  calc ∫⁻ ω, F n i ω ∂μ ≤ ∑ i, ∫⁻ ω, F n i ω ∂μ :=
        Finset.single_le_sum (f := fun i => ∫⁻ ω, F n i ω ∂μ) (fun _ _ => zero_le)
          (Finset.mem_univ i)
    _ ≤ _ := ENNReal.le_tsum (f := fun n => ∑ i, ∫⁻ ω, F n i ω ∂μ) n

/-- **Subgoal**: `|a_m| ≤ max_{k ≤ m} |a_k|`. -/
theorem ofReal_abs_le_iSup (m : ℕ) (f : ℕ → ℝ) :
    ENNReal.ofReal |f m| ≤ ⨆ k ∈ Finset.range (m + 1), ‖f k‖ₑ := by
  rw [← Real.enorm_eq_ofReal_abs]
  exact le_iSup₂ (f := fun k (_ : k ∈ Finset.range (m + 1)) => ‖f k‖ₑ) m
    (Finset.self_mem_range_succ m)

/-- **Eq. (40)** (fluctuation-vanishes; Theorem 5.2, Appendix B, original authors' proof). Let
`1 < r ≤ 2` and let `Y_i = Φ_{Δt_i}(b_i, Δ_i B)` be an interval reward with `∑_n ∑_i E_x Y_i^r < ∞`
(eq. (38) with eq. (16); finite outside a polar set by Lemma A.1). Then the martingale differences
`D_i(h) = Y_i - E_x[Y_i | 𝓕_{t_i}]` satisfy, `P_x`-a.s.,
`max_{k ≤ m(n)} |∑_{i<k} D_i(h)| → 0`. Proof: eq. (39), conditional Jensen, Borel–Cantelli. -/
theorem eq_40 (x : Rd d) (π : ℕ → Partition T) {r : ℝ} (hr1 : 1 < r) (hr2 : r ≤ 2)
    {Φ : ℝ → Rd d × Rd d → ℝ≥0∞} (hΦ : ∀ τ, Measurable (Φ τ))
    (hsum : ∑' n, ∑ i, ∫⁻ ω, reward Φ (π n) i ω ^ r ∂CanonicalWienerSpace.P (T := T) x ≠ ∞) :
    ∀ᵐ ω ∂CanonicalWienerSpace.P (T := T) x, Tendsto (fun n =>
      ⨆ k ∈ Finset.range ((π n).m + 1), ‖∑ i ∈ Finset.range k, (rewardSeq Φ (π n) i ω -
        (CanonicalWienerSpace.P (T := T) x)[rewardSeq Φ (π n) i | partFiltration (π n) i] ω)‖ₑ)
      atTop (𝓝 0) := by
  have hP := CanonicalWienerSpace.isProbabilityMeasure_P (T := T) x
  have hr0 : 0 < r := by linarith
  have hYr := lintegral_ne_top_of_tsum (F := fun n i ω => reward Φ (π n) i ω ^ r) hsum
  refine ae_tendsto_sup_sum_sub_condExp hr1 hr2 (𝓕 := fun n => partFiltration (π n))
    (X := fun n => rewardSeq Φ (π n)) (m := fun n => (π n).m) ?_ ?_ ?_
  · intro n i
    exact stronglyMeasurable_finSeq (π n)
      (fun j => (measurable_reward_naturalSigma hΦ (π n) j).ennreal_toReal) i
  · intro n i
    exact memLp_finSeq (π n) (fun j => memLp_toReal_of_lintegral_rpow
      (measurable_reward hΦ (π n) j) hr0 (hYr n j)) i
  · refine ne_top_of_le_ne_top hsum (ENNReal.tsum_le_tsum fun n => ?_)
    rw [sum_range_eq_sum_fin (π n) _
      (fun j => ∫⁻ ω, ‖(reward Φ (π n) j ω).toReal‖ₑ ^ r ∂CanonicalWienerSpace.P (T := T) x)
      (fun j => by simp only [rewardSeq, finSeq_fin])]
    exact Finset.sum_le_sum fun j _ => lintegral_mono fun ω =>
      ENNReal.rpow_le_rpow (enorm_toReal_le _) hr0.le

/-- **Subgoal** (Jensen before eq. (41)): `V_i(G)^r ≤ |π|^{r-1} V_i(G^r)`. -/
theorem timeIntegral_rpow_le (hT : 0 ≤ T) {G : Rd d → ℝ≥0∞} (hG : Measurable G) {r : ℝ}
    (hr : 1 < r) (π : Partition T) (i : Fin π.m) (ω : CanonicalWienerSpace d T) :
    timeIntegral G π i ω ^ r ≤
      ENNReal.ofReal (π.mesh ^ (r - 1)) * timeIntegral (fun z => G z ^ r) π i ω := by
  have hBu := brownianHitting.measurable_B_uncurry (d := d) hT
  unfold timeIntegral
  have h := rpow_setLIntegral_le (s := Ioc (π.left i) (π.right i))
    (f := fun t => G (CanonicalWienerSpace.B t ω))
    (hG.comp (hBu.comp (measurable_id.prodMk measurable_const))).aemeasurable hr
  rw [Real.volume_Ioc] at h
  refine h.trans (mul_le_mul' ?_ le_rfl)
  have h0 : 0 ≤ π.right i - π.left i := sub_nonneg.2 (π.left_lt_right i).le
  rw [ENNReal.ofReal_rpow_of_nonneg h0 (by linarith)]
  exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow h0 (π.gap_le_mesh i) (by linarith))

/-- **Eq. (41)** (occupation-domination; Theorem 5.2, Appendix B, **original authors' proof**), in
the form `Eq41Statement`: for `d ≥ 1`, `T > 0` there is `C' < ∞` (depending only on `d`) such
that, under eq. (37) (`a = 1`), `∑_n ∑_i E_x Y_i^r < ∞`, `∑_n |π_n|^{r-1} < ∞` and
`E_x ∫_0^T (Mh)^r(B) < ∞`, `P_x`-a.s. `limsup_n ∑_i Y_i(h) ≤ C C' ∫_0^T Mh(B(s)) ds`.
Route (paper): `Y_i = D_i(h) + E_x[Y_i | 𝓕_{t_i}]`, eq. (40); `E_x[Y_i | 𝓕_{t_i}] ≤ C E_x[V_i(h) | 𝓕_{t_i}]`;
Jensen `∑_i E_x V_i^r ≤ |π_n|^{r-1} E_x ∫_0^T (Mh)^r(B)`, eq. (39) + Borel–Cantelli for the martingale
differences of `V_i(h)`, and `∑_i V_i(h) ≤ ∫_0^T Mh(B)`. -/
theorem eq_41 (hd : 0 < d) (hT : 0 < T) : Eq41Statement d T := by
  obtain ⟨C', hC', hm⟩ := rewardMean_le (d := d) (T := T) hd
  refine ⟨C', hC', ?_⟩
  intro x π r hr1 hr2 hmesh Φ hΦ C h hh hb hsum hU
  have hP := CanonicalWienerSpace.isProbabilityMeasure_P (T := T) x
  set P := CanonicalWienerSpace.P (T := T) x with hPdef
  set G := localMaximalFunction.full h with hGdef
  have hGm : Measurable G := localMaximalFunction.measurable_full h
  have hr0 : 0 < r := by linarith
  set c := ENNReal.ofReal C * C' with hc
  have hcT : c ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hC'
  -- moments of the rewards
  have hYr := lintegral_ne_top_of_tsum (F := fun n i ω => reward Φ (π n) i ω ^ r) hsum
  have hY1 : ∀ n (i : Fin (π n).m), ∫⁻ ω, reward Φ (π n) i ω ∂P ≠ ∞ := fun n i =>
    lintegral_ne_top_of_rpow hr1.le (hYr n i)
  -- moments of the time integrals V_i(Mh) (Jensen)
  set U := ∫⁻ s in Ioc 0 T, brownianHitting.heatSemigroup d s (fun z => G z ^ r) x with hUdef
  have hVsum : ∀ n, ∑ i, ∫⁻ ω, timeIntegral G (π n) i ω ^ r ∂P ≤
      ENNReal.ofReal ((π n).mesh ^ (r - 1)) * U := by
    intro n
    calc ∑ i, ∫⁻ ω, timeIntegral G (π n) i ω ^ r ∂P
        ≤ ∑ i, ENNReal.ofReal ((π n).mesh ^ (r - 1)) *
            ∫⁻ ω, timeIntegral (fun z => G z ^ r) (π n) i ω ∂P := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [← lintegral_const_mul _ (measurable_timeIntegral (π n) i (hGm.pow_const r))]
          exact lintegral_mono fun ω => timeIntegral_rpow_le hT.le hGm hr1 (π n) i ω
      _ = ENNReal.ofReal ((π n).mesh ^ (r - 1)) *
            ∫⁻ ω, ∑ i, timeIntegral (fun z => G z ^ r) (π n) i ω ∂P := by
          rw [← Finset.mul_sum, lintegral_finsetSum _ fun i _ =>
            measurable_timeIntegral (π n) i (hGm.pow_const r)]
      _ ≤ ENNReal.ofReal ((π n).mesh ^ (r - 1)) *
            ∫⁻ ω, (∫⁻ s in Ioc 0 T, G (CanonicalWienerSpace.B s ω) ^ r) ∂P :=
          mul_le_mul' le_rfl (lintegral_mono fun ω => sum_timeIntegral_le _ (π n) ω)
      _ = _ := by rw [lintegral_timeIntegral_eq x hT.le (hGm.pow_const r)]
  have hVtsum : ∑' n, ∑ i, ∫⁻ ω, timeIntegral G (π n) i ω ^ r ∂P ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hVsum)
    rw [ENNReal.tsum_mul_right]
    exact ENNReal.mul_ne_top hmesh hU
  have hVr := lintegral_ne_top_of_tsum (F := fun n i ω => timeIntegral G (π n) i ω ^ r) hVtsum
  have hV1 : ∀ n (i : Fin (π n).m), ∫⁻ ω, timeIntegral G (π n) i ω ∂P ≠ ∞ := fun n i =>
    lintegral_ne_top_of_rpow hr1.le (hVr n i)
  -- eq. (40) for Y and for V
  have hEY := eq_40 x π hr1 hr2 hΦ hsum
  have hEV := ae_tendsto_sup_sum_sub_condExp (μ := P) hr1 hr2
    (𝓕 := fun n => partFiltration (π n)) (X := fun n => timeSeq G (π n)) (m := fun n => (π n).m)
    (fun n i => stronglyMeasurable_finSeq (π n)
      (fun j => (measurable_timeIntegral_naturalSigma (π n) j hGm).ennreal_toReal) i)
    (fun n i => memLp_finSeq (π n) (fun j => memLp_toReal_of_lintegral_rpow
      (measurable_timeIntegral (π n) j hGm) hr0 (hVr n j)) i)
    (by
      refine ne_top_of_le_ne_top hVtsum (ENNReal.tsum_le_tsum fun n => ?_)
      rw [sum_range_eq_sum_fin (π n) _
        (fun j => ∫⁻ ω, ‖(timeIntegral G (π n) j ω).toReal‖ₑ ^ r ∂P)
        (fun j => by simp only [timeSeq, finSeq_fin])]
      exact Finset.sum_le_sum fun j _ => lintegral_mono fun ω =>
        ENNReal.rpow_le_rpow (enorm_toReal_le _) hr0.le)
  -- conditional means
  have hcY : ∀ᵐ ω ∂P, ∀ n (i : Fin (π n).m),
      (P[rewardSeq Φ (π n) i | partFiltration (π n) i]) ω = (rewardMean Φ (π n) i ω).toReal := by
    rw [ae_all_iff]; intro n; rw [ae_all_iff]; intro i
    have e1 : rewardSeq Φ (π n) i = fun ω => (reward Φ (π n) i ω).toReal := finSeq_fin _ _ i
    have e2 : partFiltration (d := d) (π n) i = IsItoIntegral.naturalSigma d T ((π n).left i) :=
      partFiltration_of_lt (π n) i.2
    rw [e1, e2]
    exact condExp_toReal_ae_eq (itoL2.naturalSigma_le _) (measurable_reward hΦ _ i)
      (measurable_rewardMean hΦ _ i) (hY1 n i) (fun A hA => setLIntegral_reward_eq x hΦ _ i hA)
  have hcV : ∀ᵐ ω ∂P, ∀ n (i : Fin (π n).m),
      (P[timeSeq G (π n) i | partFiltration (π n) i]) ω = (heatMean G (π n) i ω).toReal := by
    rw [ae_all_iff]; intro n; rw [ae_all_iff]; intro i
    have e1 : timeSeq G (π n) i = fun ω => (timeIntegral G (π n) i ω).toReal := finSeq_fin _ _ i
    have e2 : partFiltration (d := d) (π n) i = IsItoIntegral.naturalSigma d T ((π n).left i) :=
      partFiltration_of_lt (π n) i.2
    rw [e1, e2]
    exact condExp_toReal_ae_eq (itoL2.naturalSigma_le _) (measurable_timeIntegral (π n) i hGm)
      (measurable_heatMean_naturalSigma (π n) i le_rfl hGm) (hV1 n i)
      (fun A hA => setLIntegral_timeIntegral_eq x (π n) i hGm hA)
  -- finiteness
  have hfY : ∀ᵐ ω ∂P, ∀ n (i : Fin (π n).m), reward Φ (π n) i ω < ∞ := by
    rw [ae_all_iff]; intro n; rw [ae_all_iff]; intro i
    exact ae_lt_top' (measurable_reward hΦ _ i).aemeasurable (hY1 n i)
  have hfV : ∀ᵐ ω ∂P, ∀ n (i : Fin (π n).m), timeIntegral G (π n) i ω < ∞ := by
    rw [ae_all_iff]; intro n; rw [ae_all_iff]; intro i
    exact ae_lt_top' (measurable_timeIntegral (π n) i hGm).aemeasurable (hV1 n i)
  have hfM : ∀ᵐ ω ∂P, ∀ n (i : Fin (π n).m), rewardMean Φ (π n) i ω < ∞ := by
    rw [ae_all_iff]; intro n; rw [ae_all_iff]; intro i
    have hu := setLIntegral_reward_eq x hΦ (π n) i (A := univ) MeasurableSet.univ
    rw [Measure.restrict_univ] at hu
    exact ae_lt_top' ((measurable_rewardMean hΦ _ i).mono (itoL2.naturalSigma_le _) le_rfl).aemeasurable
      (hu ▸ hY1 n i)
  have hfK : ∀ᵐ ω ∂P, ∀ n (i : Fin (π n).m), heatMean G (π n) i ω < ∞ := by
    rw [ae_all_iff]; intro n; rw [ae_all_iff]; intro i
    have hu := setLIntegral_timeIntegral_eq x (π n) i hGm (A := univ) MeasurableSet.univ
    rw [Measure.restrict_univ] at hu
    exact ae_lt_top' ((measurable_heatMean_naturalSigma (π n) i le_rfl hGm).mono
      (itoL2.naturalSigma_le _) le_rfl).aemeasurable (hu ▸ hV1 n i)
  filter_upwards [hEY, hEV, hcY, hcV, hfY, hfV, hfM, hfK] with ω hY hV hcy hcv hfy hfv hfm hfk
  set L := ∫⁻ s in Ioc 0 T, G (CanonicalWienerSpace.B s ω) with hL
  set aY : ℕ → ℝ := fun n => ∑ i, ((reward Φ (π n) i ω).toReal - (rewardMean Φ (π n) i ω).toReal)
    with haY
  set aV : ℕ → ℝ := fun n => ∑ i, ((timeIntegral G (π n) i ω).toReal -
    (heatMean G (π n) i ω).toReal) with haV
  have eY : ∀ n, ∑ i ∈ Finset.range (π n).m, (rewardSeq Φ (π n) i ω -
      (P[rewardSeq Φ (π n) i | partFiltration (π n) i]) ω) = aY n := fun n =>
    sum_range_eq_sum_fin (π n) _ _ fun i => by
      rw [hcy n i, show rewardSeq Φ (π n) i = _ from finSeq_fin _ _ i]
  have eV : ∀ n, ∑ i ∈ Finset.range (π n).m, (timeSeq G (π n) i ω -
      (P[timeSeq G (π n) i | partFiltration (π n) i]) ω) = aV n := fun n =>
    sum_range_eq_sum_fin (π n) _ _ fun i => by
      rw [hcv n i, show timeSeq G (π n) i = _ from finSeq_fin _ _ i]
  have hsY : ∀ n, ENNReal.ofReal (aY n) ≤ ⨆ k ∈ Finset.range ((π n).m + 1),
      ‖∑ i ∈ Finset.range k, (rewardSeq Φ (π n) i ω -
        (P[rewardSeq Φ (π n) i | partFiltration (π n) i]) ω)‖ₑ := by
    intro n
    have := ofReal_abs_le_iSup (π n).m (fun k => ∑ i ∈ Finset.range k, (rewardSeq Φ (π n) i ω -
      (P[rewardSeq Φ (π n) i | partFiltration (π n) i]) ω))
    simp only [eY n] at this
    exact (ENNReal.ofReal_le_ofReal (le_abs_self _)).trans this
  have hsV : ∀ n, ENNReal.ofReal (-aV n) ≤ ⨆ k ∈ Finset.range ((π n).m + 1),
      ‖∑ i ∈ Finset.range k, (timeSeq G (π n) i ω -
        (P[timeSeq G (π n) i | partFiltration (π n) i]) ω)‖ₑ := by
    intro n
    have := ofReal_abs_le_iSup (π n).m (fun k => ∑ i ∈ Finset.range k, (timeSeq G (π n) i ω -
      (P[timeSeq G (π n) i | partFiltration (π n) i]) ω))
    simp only [eV n] at this
    exact (ENNReal.ofReal_le_ofReal (neg_le_abs _)).trans this
  have hbound : ∀ n, ∑ i, reward Φ (π n) i ω ≤
      (ENNReal.ofReal (aY n) + c * ENNReal.ofReal (-aV n)) + c * L := by
    intro n
    have h1 : ∑ i, reward Φ (π n) i ω = ENNReal.ofReal (∑ i, (reward Φ (π n) i ω).toReal) := by
      rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => ENNReal.toReal_nonneg]
      exact Finset.sum_congr rfl fun i _ => (ENNReal.ofReal_toReal (hfy n i).ne).symm
    have h2 : ∑ i, (reward Φ (π n) i ω).toReal =
        aY n + ∑ i, (rewardMean Φ (π n) i ω).toReal := by
      simp only [haY, Finset.sum_sub_distrib]; ring
    have h3 : ENNReal.ofReal (∑ i, (rewardMean Φ (π n) i ω).toReal) = ∑ i, rewardMean Φ (π n) i ω := by
      rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => ENNReal.toReal_nonneg]
      exact Finset.sum_congr rfl fun i _ => ENNReal.ofReal_toReal (hfm n i).ne
    have h4 : ∑ i, rewardMean Φ (π n) i ω ≤ c * ∑ i, heatMean G (π n) i ω := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => hm hΦ hh hb (π n) i ω
    have h5 : ∑ i, heatMean G (π n) i ω =
        ENNReal.ofReal (∑ i, (timeIntegral G (π n) i ω).toReal + -aV n) := by
      have : ∑ i, (timeIntegral G (π n) i ω).toReal + -aV n = ∑ i, (heatMean G (π n) i ω).toReal := by
        simp only [haV, Finset.sum_sub_distrib]; ring
      rw [this, ENNReal.ofReal_sum_of_nonneg fun _ _ => ENNReal.toReal_nonneg]
      exact Finset.sum_congr rfl fun i _ => (ENNReal.ofReal_toReal (hfk n i).ne).symm
    have h6 : ENNReal.ofReal (∑ i, (timeIntegral G (π n) i ω).toReal) ≤ L := by
      rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => ENNReal.toReal_nonneg]
      refine le_trans (le_of_eq (Finset.sum_congr rfl fun i _ => ENNReal.ofReal_toReal (hfv n i).ne))
        (sum_timeIntegral_le G (π n) ω)
    calc ∑ i, reward Φ (π n) i ω = ENNReal.ofReal (aY n + ∑ i, (rewardMean Φ (π n) i ω).toReal) := by
          rw [h1, h2]
      _ ≤ ENNReal.ofReal (aY n) + ENNReal.ofReal (∑ i, (rewardMean Φ (π n) i ω).toReal) :=
          ENNReal.ofReal_add_le
      _ = ENNReal.ofReal (aY n) + ∑ i, rewardMean Φ (π n) i ω := by rw [h3]
      _ ≤ ENNReal.ofReal (aY n) + c * ∑ i, heatMean G (π n) i ω := add_le_add le_rfl h4
      _ = ENNReal.ofReal (aY n) + c *
            ENNReal.ofReal (∑ i, (timeIntegral G (π n) i ω).toReal + -aV n) := by rw [h5]
      _ ≤ ENNReal.ofReal (aY n) + c * (L + ENNReal.ofReal (-aV n)) :=
          add_le_add le_rfl (mul_le_mul' le_rfl (ENNReal.ofReal_add_le.trans (add_le_add h6 le_rfl)))
      _ = _ := by ring
  have hF : Tendsto (fun n => ENNReal.ofReal (aY n) + c * ENNReal.ofReal (-aV n)) atTop (𝓝 0) := by
    have hup := hY.add (ENNReal.Tendsto.const_mul hV (Or.inr hcT))
    rw [mul_zero, add_zero] at hup
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup (fun n => zero_le)
      (fun n => add_le_add (hsY n) (mul_le_mul' le_rfl (hsV n)))
  calc limsup (fun n => ∑ i, reward Φ (π n) i ω) atTop
      ≤ limsup (fun n => (ENNReal.ofReal (aY n) + c * ENNReal.ofReal (-aV n)) + c * L) atTop :=
        limsup_le_limsup (Eventually.of_forall hbound)
    _ = 0 + c * L := (hF.add tendsto_const_nhds).limsup_eq
    _ = c * L := zero_add _

end appendix_B_original

end WeakPathwiseIto
