/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache-2.0 license as described in file LICENSE.
-/
module

public import Mathlib
public import WeakPathwiseIto.Appendix.AppendixBEq41
public import WeakPathwiseIto.Appendix.AppendixBMoments
public import WeakPathwiseIto.Appendix.AppendixBSums
public import WeakPathwiseIto.Appendix.LemmaA1
public import WeakPathwiseIto.Main.MeshSummability
public import WeakPathwiseIto.Sobolev.HardyLittlewood

/-!
# Theorem 5.2 (v3), Appendix B, eq. (41) for the three interval rewards (alternative proof)

The general `appendix_B.eq_41` is specialised to the three rewards of eq. (36),
`Y_i(h) = ∫ h L^{n,i}`, `Δt_i h(b_{i+1})` and `|Δ_i B|^2 h(b_{i+1})` (for `h ≥ 0`; for a real
`h` we use `|h|`). For `h ∈ L^r`, `1 < r ≤ 2`, and partitions with eq. (16), there is a polar set
`E_h` such that for `x ∉ E_h`, `P_x`-a.s., `limsup_n ∑_i Y_i(h) ≤ C ∫_0^T Mh(B(s)) ds`, with `C`
depending only on `d` (independent of `h`, `r` and `π`). The hypotheses of `eq_41` (summed
`r`-th moments, eq. (38); finiteness of the potential of `(Mh)^r`) are discharged here: eq. (38) via
`sum_lintegral_reward_le` and eq. (16), the potentials by Lemma A.1 off a polar set, and the
truncation levels are `K_n = |π_n|^{-1}`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Set ProbabilityTheory
open scoped ENNReal NNReal
open WeakPathwiseIto.discreteOccupationDensity

namespace WeakPathwiseIto

namespace appendix_B

variable {d : ℕ} {T : ℝ}

/-- The occupation reward of eq. (36), `Φ_τ(y, u) = ∫ |h(z)| L_{y, y+u}(z) dz`. -/
def occReward (h : Rd d → ℝ) (_τ : ℝ) (q : Rd d × Rd d) : ℝ≥0∞ :=
  ∫⁻ z, ‖h z‖ₑ * ENNReal.ofReal (piece q.1 (q.1 + q.2) z)

/-- The right-endpoint time reward of eq. (36), `Φ_τ(y, u) = τ |h(y + u)|`. -/
def timeReward (h : Rd d → ℝ) (τ : ℝ) (q : Rd d × Rd d) : ℝ≥0∞ :=
  ENNReal.ofReal τ * ‖h (q.1 + q.2)‖ₑ

/-- The right-endpoint quadratic reward of eq. (36), `Φ_τ(y, u) = |u|^2 |h(y + u)|`. -/
def qvReward (h : Rd d → ℝ) (_τ : ℝ) (q : Rd d × Rd d) : ℝ≥0∞ :=
  ENNReal.ofReal (‖q.2‖ ^ 2) * ‖h (q.1 + q.2)‖ₑ

section rewards

variable (h : Rd d → ℝ) (π : Partition T) (i : Fin π.m) (ω : CanonicalWienerSpace d T)

/-- **Subgoal** (eq. (36)): the occupation reward is `∫ |h| L^{n,i}`. -/
theorem reward_occReward : reward (occReward h) π i ω =
    ∫⁻ z, ‖h z‖ₑ * ENNReal.ofReal (piece (CanonicalWienerSpace.B (π.left i) ω)
      (CanonicalWienerSpace.B (π.right i) ω) z) := by
  simp only [reward, occReward, add_sub_cancel]

/-- **Subgoal** (eq. (36)): the time reward is `Δt_i |h(b_{i+1})|`. -/
theorem reward_timeReward : reward (timeReward h) π i ω =
    ENNReal.ofReal (π.right i - π.left i) * ‖h (CanonicalWienerSpace.B (π.right i) ω)‖ₑ := by
  simp only [reward, timeReward, add_sub_cancel]

/-- **Subgoal** (eq. (36)): the quadratic reward is `|Δ_i B|^2 |h(b_{i+1})|`. -/
theorem reward_qvReward : reward (qvReward h) π i ω =
    ENNReal.ofReal (‖CanonicalWienerSpace.B (π.right i) ω - CanonicalWienerSpace.B (π.left i) ω‖ ^ 2) *
      ‖h (CanonicalWienerSpace.B (π.right i) ω)‖ₑ := by
  simp only [reward, qvReward, add_sub_cancel]

end rewards

/-- **Subgoal** (eq. (36)): `𝓛_{y, y+u}(z) = 𝓛_{0,u}(z - y)`. -/
theorem piece_eq_zero_sub (y u z : Rd d) : piece y (y + u) z = piece 0 u (z - y) := by
  have := piece_add y u (z - y)
  rwa [add_sub_cancel] at this

/-- **Subgoal** (eq. (36)): the occupation reward is Borel in `(y, u)`. -/
theorem measurable_occReward {h : Rd d → ℝ} (hh : Measurable h) (τ : ℝ) :
    Measurable (occReward h τ) := by
  have hf : Measurable fun p : (Rd d × Rd d) × Rd d =>
      ‖h p.2‖ₑ * ENNReal.ofReal (piece 0 p.1.2 (p.2 - p.1.1)) :=
    (hh.comp measurable_snd).enorm.mul (ENNReal.measurable_ofReal.comp
      (measurable_piece_zero_uncurry.comp ((measurable_snd.comp measurable_fst).prodMk
        (measurable_snd.sub (measurable_fst.comp measurable_fst)))))
  have := hf.lintegral_prod_right' (ν := (volume : Measure (Rd d)))
  unfold occReward
  simp only [piece_eq_zero_sub]
  exact this

/-- **Subgoal** (eq. (36)): the time reward is Borel in `(y, u)`. -/
theorem measurable_timeReward {h : Rd d → ℝ} (hh : Measurable h) (τ : ℝ) :
    Measurable (timeReward h τ) :=
  measurable_const.mul (hh.comp (measurable_fst.add measurable_snd)).enorm

/-- **Subgoal** (eq. (36)): the quadratic reward is Borel in `(y, u)`. -/
theorem measurable_qvReward {h : Rd d → ℝ} (hh : Measurable h) (τ : ℝ) :
    Measurable (qvReward h τ) :=
  (ENNReal.measurable_ofReal.comp ((measurable_norm.comp measurable_snd).pow_const 2)).mul
    (hh.comp (measurable_fst.add measurable_snd)).enorm

/-- **Subgoal** (Definition 2.8): the union of two polar sets is polar. -/
theorem isBrownianPolar_union {A B : Set (Rd d)} (hA : IsBrownianPolar d T A)
    (hB : IsBrownianPolar d T B) : IsBrownianPolar d T (A ∪ B) := by
  intro x
  refine measure_mono_null (fun ω hω => ?_) (measure_union_null (hA x) (hB x))
  obtain ⟨t, ht, hm | hm⟩ := hω
  · exact Or.inl ⟨t, ht, hm⟩
  · exact Or.inr ⟨t, ht, hm⟩

/-- **Subgoal** (Lemma A.1 for `[0, ∞]`-valued functions): if `G` is Borel with `∫ G < ∞`, then
off a polar set `∫_0^U P_s G(x) ds < ∞` for every `U > 0`. -/
theorem exists_polar_setLIntegral_heatSemigroup_lt_top (T : ℝ) {G : Rd d → ℝ≥0∞}
    (hG : Measurable G) (hfin : ∫⁻ z, G z ≠ ∞) :
    ∃ E : Set (Rd d), IsBrownianPolar d T E ∧ ∀ U : ℝ, 0 < U → ∀ x ∉ E,
      ∫⁻ s in Ioc 0 U, brownianHitting.heatSemigroup d s G x < ⊤ := by
  have hint : Integrable (fun z => (G z).toReal) := by
    refine ⟨hG.ennreal_toReal.aestronglyMeasurable, ?_⟩
    show ∫⁻ z, ‖(G z).toReal‖ₑ < ∞
    refine lt_of_le_of_lt (lintegral_mono fun z => ?_) hfin.lt_top
    rw [Real.enorm_eq_ofReal ENNReal.toReal_nonneg]
    exact ENNReal.ofReal_toReal_le
  obtain ⟨E, hE, -, hU⟩ := lemma_A_1 T hint
  refine ⟨E, hE, fun U hU0 x hx => ?_⟩
  have hae : (fun z => ‖(G z).toReal‖ₑ) =ᵐ[volume] G := by
    filter_upwards [ae_lt_top hG hfin] with z hz
    rw [Real.enorm_eq_ofReal ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hz.ne]
  have heq : ∀ s, brownianHitting.heatSemigroup d s G x =
      brownianHitting.heatSemigroup d s (fun z => ‖(G z).toReal‖ₑ) x := by
    intro s
    unfold brownianHitting.heatSemigroup
    refine lintegral_congr_ae ?_
    filter_upwards [hae] with z hz
    rw [hz]
  simp_rw [heq]
  exact hU U hU0 x hx

/-- **Subgoal** (eq. (16)): for `T > 0` every partition has positive mesh. -/
theorem mesh_pos (hT : 0 < T) (p : Partition T) : 0 < p.mesh := by
  have hm : p.m ≠ 0 := by
    intro hm
    have h1 := p.t_zero
    have h2 := p.t_last
    have : (Fin.last p.m) = 0 := by ext; simp [hm]
    rw [this, h1] at h2
    linarith
  have i : Fin p.m := ⟨0, Nat.pos_of_ne_zero hm⟩
  exact (sub_pos.2 (p.left_lt_right i)).trans_le (p.gap_le_mesh i)

/-- **Subgoal** (eq. (16)): `∑_n c |π_n|^{r-1} < ∞` (the index shift in `MeshSummable` is
harmless). -/
theorem tsum_ofReal_mesh_rpow_ne_top {π : ℕ → Partition T} {r : ℝ} (hπ : MeshSummable π r)
    {c : ℝ} (hc : 0 ≤ c) : ∑' n, ENNReal.ofReal (c * (π n).mesh ^ (r - 1)) ≠ ∞ := by
  have hs : Summable fun n => c * (π n).mesh ^ (r - 1) :=
    ((summable_nat_add_iff 1).1 (show Summable fun n => (π (n + 1)).mesh ^ (r - 1) from hπ)).mul_left c
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => mul_nonneg hc
    (Real.rpow_nonneg (π n).mesh_nonneg _)) hs]
  exact ENNReal.ofReal_ne_top

/-- The statement of eq. (41) in the general reward form (Theorem 5.2, Appendix B), shared by the
alternative proof (`eq_41_statement`) and the original authors' proof (`appendix_B_original.eq_41`):
there is `C' < ∞` (depending only on `d`) such that for every `x`, every sequence of partitions with
`∑_n |π_n|^{r-1} < ∞` (`1 < r ≤ 2`), every interval reward `Y_i = Φ_{Δt_i}(b_i, Δ_i B)` whose one-step
mean obeys eq. (37) with `a = 1`, `g = |h|` and constant `C`, with `∑_n ∑_i E_x Y_i^r < ∞` (eq. (38)) and
`∫_0^T P_s((Mh)^r)(x) ds < ∞`, `P_x`-a.s. `limsup_n ∑_i Y_i ≤ C C' ∫_0^T Mh(B(s)) ds`. -/
def Eq41Statement (d : ℕ) (T : ℝ) : Prop :=
  ∃ C' : ℝ≥0∞, C' ≠ ⊤ ∧ ∀ (x : Rd d) (π : ℕ → Partition T) {r : ℝ}, 1 < r → r ≤ 2 →
    (∑' n, ENNReal.ofReal ((π n).mesh ^ (r - 1)) ≠ ∞) →
    ∀ {Φ : ℝ → Rd d × Rd d → ℝ≥0∞}, (∀ τ, Measurable (Φ τ)) →
    ∀ {C : ℝ} {h : Rd d → ℝ}, Measurable h →
    (∀ τ : ℝ, 0 < τ → ∀ y : Rd d, ∫⁻ u, ENNReal.ofReal (heatKernel d τ u) * Φ τ (y, u) ≤
      ENNReal.ofReal C * ∫⁻ s in Ioc 0 (16 * τ),
        brownianHitting.heatSemigroup d s (fun z => ‖h z‖ₑ) y) →
    (∑' n, ∑ i, ∫⁻ ω, reward Φ (π n) i ω ^ r ∂CanonicalWienerSpace.P (T := T) x ≠ ∞) →
    (∫⁻ s in Ioc 0 T, brownianHitting.heatSemigroup d s
      (fun z => localMaximalFunction.full h z ^ r) x ≠ ∞) →
    ∀ᵐ ω ∂CanonicalWienerSpace.P (T := T) x,
      limsup (fun n => ∑ i, reward Φ (π n) i ω) atTop ≤
        ENNReal.ofReal C * C' *
          ∫⁻ s in Ioc 0 T, localMaximalFunction.full h (CanonicalWienerSpace.B s ω)

/-- **Eq. (41)** in the form `Eq41Statement`, by the alternative proof (`appendix_B.eq_41` with
`K_n = |π_n|^{-1}`). -/
theorem eq_41_statement (hd : 0 < d) (hT : 0 < T) : Eq41Statement d T := by
  obtain ⟨C', hC', h41⟩ := eq_41 (T := T) hd
  refine ⟨C', hC', ?_⟩
  intro x π r hr hr2 hmesh' Φ hΦ C h hh hb1 hsum hU
  have hmesh := mesh_pos hT
  have hK1 : ∀ n, ENNReal.ofReal ((π n).mesh⁻¹) ^ (1 - r) =
      ENNReal.ofReal (1 * (π n).mesh ^ (r - 1)) := by
    intro n
    rw [ENNReal.ofReal_rpow_of_pos (inv_pos.2 (hmesh (π n))), Real.inv_rpow (hmesh (π n)).le,
      ← Real.rpow_neg (hmesh (π n)).le, one_mul, neg_sub]
  have hK2 : ∀ n, ENNReal.ofReal (π n).mesh * ENNReal.ofReal ((π n).mesh⁻¹) ^ (2 - r) =
      ENNReal.ofReal (1 * (π n).mesh ^ (r - 1)) := by
    intro n
    have hm := hmesh (π n)
    rw [ENNReal.ofReal_rpow_of_pos (inv_pos.2 hm), ← ENNReal.ofReal_mul hm.le,
      Real.inv_rpow hm.le, ← Real.rpow_neg hm.le, one_mul]
    congr 1
    rw [show (π n).mesh * (π n).mesh ^ (-(2 - r)) = (π n).mesh ^ (1 + -(2 - r)) by
      rw [Real.rpow_add hm, Real.rpow_one]]
    congr 1
    ring
  refine h41 x hT.le π hr.le hr2 hΦ hh hb1 hsum (K := fun n => ENNReal.ofReal ((π n).mesh⁻¹))
    (fun n => by simp [hmesh (π n)]) (fun n => ENNReal.ofReal_ne_top) ?_ ?_ hU
  · simp_rw [hK1]
    simpa using hmesh'
  · simp_rw [hK2]
    simpa using hmesh'

/-- **Eq. (41)** from the one-step bounds (from any proof of eq. (41) in the form `Eq41Statement`). Let `d ≥ 1`, `T > 0`, `1 < r ≤ 2`, `π`
with eq. (16), `h ∈ L^r` Borel, and let the reward `Φ` obey eq. (37) for `a = 1` (constant `C`) and
for `a = r` (constant `C₂`). Then there is a polar set `E` such that for `x ∉ E`, `P_x`-a.s.,
`limsup_n ∑_i Y_i ≤ C C' ∫_0^T Mh(B(s)) ds`, where `C'` depends only on `d`. -/
theorem eq_41_of_moments_of (h41 : Eq41Statement d T) (hT : 0 < T) :
    ∃ C' : ℝ≥0∞, C' ≠ ⊤ ∧ ∀ {r : ℝ}, 1 < r → r ≤ 2 → ∀ (π : ℕ → Partition T), MeshSummable π r →
      ∀ {Φ : ℝ → Rd d × Rd d → ℝ≥0∞}, (∀ τ, Measurable (Φ τ)) →
      ∀ {C C₂ : ℝ}, 0 ≤ C₂ → ∀ {h : Rd d → ℝ}, Measurable h → MemLp h (ENNReal.ofReal r) →
      (∀ τ : ℝ, 0 < τ → ∀ y : Rd d, ∫⁻ u, ENNReal.ofReal (heatKernel d τ u) * Φ τ (y, u) ≤
        ENNReal.ofReal C * ∫⁻ s in Ioc 0 (16 * τ),
          brownianHitting.heatSemigroup d s (fun z => ‖h z‖ₑ) y) →
      (∀ τ : ℝ, 0 < τ → ∀ y : Rd d, ∫⁻ u, ENNReal.ofReal (heatKernel d τ u) * Φ τ (y, u) ^ r ≤
        ENNReal.ofReal (C₂ * τ ^ (r - 1)) * ∫⁻ s in Ioc 0 (16 * τ),
          brownianHitting.heatSemigroup d s (fun z => ‖h z‖ₑ ^ r) y) →
      ∃ E : Set (Rd d), IsBrownianPolar d T E ∧ ∀ x ∉ E,
        ∀ᵐ ω ∂CanonicalWienerSpace.P (T := T) x,
          limsup (fun n => ∑ i, reward Φ (π n) i ω) atTop ≤
            ENNReal.ofReal C * C' *
              ∫⁻ s in Ioc 0 T, localMaximalFunction.full h (CanonicalWienerSpace.B s ω) := by
  obtain ⟨C', hC', h41⟩ := h41
  refine ⟨C', hC', ?_⟩
  intro r hr hr2 π hπ Φ hΦ C C₂ hC₂ h hh hLp hb1 hbr
  have hr0 : (0 : ℝ) < r := by linarith
  have hhr : ∫⁻ z, ‖h z‖ₑ ^ r ≠ ∞ := by
    have h1 := hLp.eLpNorm_lt_top
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by simp [hr0]) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hr0.le] at h1
    have h2 := (ENNReal.rpow_lt_top_iff_of_pos (by positivity : (0 : ℝ) < 1 / r)).1 h1
    exact h2.ne
    exact hLp.aestronglyMeasurable
  have hMr : ∫⁻ z, localMaximalFunction.full h z ^ r ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ (hardyLittlewood.lintegral_rpow_le_full hh hr)
    refine ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (by finiteness)) ?_) hhr
    exact ENNReal.div_ne_top (ENNReal.rpow_ne_top_of_nonneg (by linarith) (by simp))
      (by simp [hr])
  obtain ⟨E₁, hE₁, hU₁⟩ := exists_polar_setLIntegral_heatSemigroup_lt_top T
    (hh.enorm.pow_const r) hhr
  obtain ⟨E₂, hE₂, hU₂⟩ := exists_polar_setLIntegral_heatSemigroup_lt_top T
    ((localMaximalFunction.measurable_full h).pow_const r) hMr
  refine ⟨E₁ ∪ E₂, isBrownianPolar_union hE₁ hE₂, fun x hx => ?_⟩
  have hx₁ : x ∉ E₁ := fun h' => hx (Or.inl h')
  have hx₂ : x ∉ E₂ := fun h' => hx (Or.inr h')
  have hsum : ∑' n, ∑ i, ∫⁻ ω, reward Φ (π n) i ω ^ r ∂CanonicalWienerSpace.P (T := T) x ≠ ∞ := by
    have hA := hU₁ (16 * T) (by positivity) x hx₁
    refine ne_top_of_le_ne_top (b := (∑' n, ENNReal.ofReal (C₂ * (π n).mesh ^ (r - 1))) *
      (ENNReal.ofReal (16 ^ ((d : ℝ) / 2)) * ∫⁻ s in Ioc 0 (16 * T),
        brownianHitting.heatSemigroup d s (fun z => ‖h z‖ₑ ^ r) x)) ?_ ?_
    · exact ENNReal.mul_ne_top (tsum_ofReal_mesh_rpow_ne_top hπ hC₂)
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hA.ne)
    · rw [← ENNReal.tsum_mul_right]
      refine ENNReal.tsum_le_tsum fun n => ?_
      exact sum_lintegral_reward_le (Φ := fun τ q => Φ τ q ^ r) x (π n) hr.le hC₂
        (hh.enorm.pow_const r) (fun τ => (hΦ τ).pow_const r) hbr
  exact h41 x π hr hr2 (by simpa using tsum_ofReal_mesh_rpow_ne_top hπ zero_le_one) hΦ hh hb1 hsum
    (hU₂ T hT x hx₂).ne

/-- **Eq. (41)** from the one-step bounds (alternative proof; wrapper of `eq_41_of_moments_of`). Let `d ≥ 1`, `T > 0`, `1 < r ≤ 2`, `π`
with eq. (16), `h ∈ L^r` Borel, and let the reward `Φ` obey eq. (37) for `a = 1` (constant `C`) and
for `a = r` (constant `C₂`). Then there is a polar set `E` such that for `x ∉ E`, `P_x`-a.s.,
`limsup_n ∑_i Y_i ≤ C C' ∫_0^T Mh(B(s)) ds`, where `C'` depends only on `d`. -/
theorem eq_41_of_moments (hd : 0 < d) (hT : 0 < T) :
    ∃ C' : ℝ≥0∞, C' ≠ ⊤ ∧ ∀ {r : ℝ}, 1 < r → r ≤ 2 → ∀ (π : ℕ → Partition T), MeshSummable π r →
      ∀ {Φ : ℝ → Rd d × Rd d → ℝ≥0∞}, (∀ τ, Measurable (Φ τ)) →
      ∀ {C C₂ : ℝ}, 0 ≤ C₂ → ∀ {h : Rd d → ℝ}, Measurable h → MemLp h (ENNReal.ofReal r) →
      (∀ τ : ℝ, 0 < τ → ∀ y : Rd d, ∫⁻ u, ENNReal.ofReal (heatKernel d τ u) * Φ τ (y, u) ≤
        ENNReal.ofReal C * ∫⁻ s in Ioc 0 (16 * τ),
          brownianHitting.heatSemigroup d s (fun z => ‖h z‖ₑ) y) →
      (∀ τ : ℝ, 0 < τ → ∀ y : Rd d, ∫⁻ u, ENNReal.ofReal (heatKernel d τ u) * Φ τ (y, u) ^ r ≤
        ENNReal.ofReal (C₂ * τ ^ (r - 1)) * ∫⁻ s in Ioc 0 (16 * τ),
          brownianHitting.heatSemigroup d s (fun z => ‖h z‖ₑ ^ r) y) →
      ∃ E : Set (Rd d), IsBrownianPolar d T E ∧ ∀ x ∉ E,
        ∀ᵐ ω ∂CanonicalWienerSpace.P (T := T) x,
          limsup (fun n => ∑ i, reward Φ (π n) i ω) atTop ≤
            ENNReal.ofReal C * C' *
              ∫⁻ s in Ioc 0 T, localMaximalFunction.full h (CanonicalWienerSpace.B s ω) :=
  eq_41_of_moments_of (eq_41_statement hd hT) hT

/-- **Eq. (41)** for the occupation sums (from any proof of eq. (41) in the form `Eq41Statement`): there is `C < ∞` (depending only on `d`)
such that for `1 < r ≤ 2`, `π` with eq. (16) and Borel `h ∈ L^r`, outside a polar set `E_h` of
starting points, almost surely
`limsup_n ∑_i ∫ |h(z)| L_B^{n,i}(z) dz ≤ C ∫_0^T Mh(B(s)) ds`. -/
theorem eq_41_occupation_of (h41 : Eq41Statement d T) (hT : 0 < T) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ {r : ℝ}, 1 < r → r ≤ 2 → ∀ (π : ℕ → Partition T), MeshSummable π r →
      ∀ {h : Rd d → ℝ}, Measurable h → MemLp h (ENNReal.ofReal r) →
      ∃ E : Set (Rd d), IsBrownianPolar d T E ∧ ∀ x ∉ E,
        ∀ᵐ ω ∂CanonicalWienerSpace.P (T := T) x,
          limsup (fun n => ∑ i : Fin (π n).m, ∫⁻ z, ‖h z‖ₑ *
              ENNReal.ofReal (piece (CanonicalWienerSpace.B ((π n).left i) ω)
                (CanonicalWienerSpace.B ((π n).right i) ω) z)) atTop ≤
            C * ∫⁻ s in Ioc 0 T, localMaximalFunction.full h (CanonicalWienerSpace.B s ω) := by
  obtain ⟨C', hC', h41⟩ := eq_41_of_moments_of h41 hT
  obtain ⟨C₁, -, hb₁⟩ := lintegral_occupationReward_le (d := d) (a := 1) le_rfl one_le_two
  refine ⟨ENNReal.ofReal C₁ * C', ENNReal.mul_ne_top ENNReal.ofReal_ne_top hC', ?_⟩
  intro r hr hr2 π hπ h hh hLp
  obtain ⟨C₂, hC₂, hb₂⟩ := lintegral_occupationReward_le (d := d) hr.le hr2
  obtain ⟨E, hE, hx⟩ := h41 hr hr2 π hπ (measurable_occReward hh) hC₂.le hh hLp
    (fun τ hτ y => by
      have := hb₁ τ hτ (fun z => ‖h z‖ₑ) hh.enorm y
      simp only [sub_self, Real.rpow_zero, mul_one, ENNReal.rpow_one] at this
      exact this)
    (fun τ hτ y => hb₂ τ hτ _ hh.enorm y)
  refine ⟨E, hE, fun x hx' => ?_⟩
  filter_upwards [hx x hx'] with ω hω
  simpa only [reward_occReward] using hω

/-- **Eq. (41)** for the occupation sums (alternative proof): there is `C < ∞` (depending only on `d`)
such that for `1 < r ≤ 2`, `π` with eq. (16) and Borel `h ∈ L^r`, outside a polar set `E_h` of
starting points, almost surely
`limsup_n ∑_i ∫ |h(z)| L_B^{n,i}(z) dz ≤ C ∫_0^T Mh(B(s)) ds`. -/
theorem eq_41_occupation (hd : 0 < d) (hT : 0 < T) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ {r : ℝ}, 1 < r → r ≤ 2 → ∀ (π : ℕ → Partition T), MeshSummable π r →
      ∀ {h : Rd d → ℝ}, Measurable h → MemLp h (ENNReal.ofReal r) →
      ∃ E : Set (Rd d), IsBrownianPolar d T E ∧ ∀ x ∉ E,
        ∀ᵐ ω ∂CanonicalWienerSpace.P (T := T) x,
          limsup (fun n => ∑ i : Fin (π n).m, ∫⁻ z, ‖h z‖ₑ *
              ENNReal.ofReal (piece (CanonicalWienerSpace.B ((π n).left i) ω)
                (CanonicalWienerSpace.B ((π n).right i) ω) z)) atTop ≤
            C * ∫⁻ s in Ioc 0 T, localMaximalFunction.full h (CanonicalWienerSpace.B s ω) :=
  eq_41_occupation_of (eq_41_statement hd hT) hT

/-- **Eq. (41)** for the right-endpoint time sums (from any proof of eq. (41) in the form `Eq41Statement`): there is `C < ∞` (depending only
on `d`) such that for `1 < r ≤ 2`, `π` with eq. (16) and Borel `h ∈ L^r`, outside a polar set
`E_h` of starting points, almost surely
`limsup_n ∑_i Δt_i |h(b_{i+1})| ≤ C ∫_0^T Mh(B(s)) ds`. -/
theorem eq_41_time_of (h41 : Eq41Statement d T) (hT : 0 < T) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ {r : ℝ}, 1 < r → r ≤ 2 → ∀ (π : ℕ → Partition T), MeshSummable π r →
      ∀ {h : Rd d → ℝ}, Measurable h → MemLp h (ENNReal.ofReal r) →
      ∃ E : Set (Rd d), IsBrownianPolar d T E ∧ ∀ x ∉ E,
        ∀ᵐ ω ∂CanonicalWienerSpace.P (T := T) x,
          limsup (fun n => ∑ i : Fin (π n).m, ENNReal.ofReal ((π n).right i - (π n).left i) *
              ‖h (CanonicalWienerSpace.B ((π n).right i) ω)‖ₑ) atTop ≤
            C * ∫⁻ s in Ioc 0 T, localMaximalFunction.full h (CanonicalWienerSpace.B s ω) := by
  obtain ⟨C', hC', h41⟩ := eq_41_of_moments_of h41 hT
  set C₁ : ℝ := 32 * (16 ^ ((d : ℝ) / 2) / 8)
  refine ⟨ENNReal.ofReal C₁ * C', ENNReal.mul_ne_top ENNReal.ofReal_ne_top hC', ?_⟩
  intro r hr hr2 π hπ h hh hLp
  obtain ⟨E, hE, hx⟩ := h41 hr hr2 π hπ (measurable_timeReward hh) (C := C₁) (C₂ := C₁)
    (by positivity) hh hLp
    (fun τ hτ y => by
      have := lintegral_timeReward_le hτ zero_le_one hh.enorm y
      simp only [sub_self, Real.rpow_zero, mul_one, ENNReal.rpow_one] at this
      exact this)
    (fun τ hτ y => by
      have := lintegral_timeReward_le hτ (by linarith : (0 : ℝ) ≤ r) hh.enorm y
      rw [show 32 * τ ^ (r - 1) * (16 ^ ((d : ℝ) / 2) / 8) = C₁ * τ ^ (r - 1) by ring] at this
      exact this)
  refine ⟨E, hE, fun x hx' => ?_⟩
  filter_upwards [hx x hx'] with ω hω
  simpa only [reward_timeReward] using hω

/-- **Eq. (41)** for the right-endpoint time sums (alternative proof): there is `C < ∞` (depending only
on `d`) such that for `1 < r ≤ 2`, `π` with eq. (16) and Borel `h ∈ L^r`, outside a polar set
`E_h` of starting points, almost surely
`limsup_n ∑_i Δt_i |h(b_{i+1})| ≤ C ∫_0^T Mh(B(s)) ds`. -/
theorem eq_41_time (hd : 0 < d) (hT : 0 < T) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ {r : ℝ}, 1 < r → r ≤ 2 → ∀ (π : ℕ → Partition T), MeshSummable π r →
      ∀ {h : Rd d → ℝ}, Measurable h → MemLp h (ENNReal.ofReal r) →
      ∃ E : Set (Rd d), IsBrownianPolar d T E ∧ ∀ x ∉ E,
        ∀ᵐ ω ∂CanonicalWienerSpace.P (T := T) x,
          limsup (fun n => ∑ i : Fin (π n).m, ENNReal.ofReal ((π n).right i - (π n).left i) *
              ‖h (CanonicalWienerSpace.B ((π n).right i) ω)‖ₑ) atTop ≤
            C * ∫⁻ s in Ioc 0 T, localMaximalFunction.full h (CanonicalWienerSpace.B s ω) :=
  eq_41_time_of (eq_41_statement hd hT) hT

/-- **Eq. (41)** for the right-endpoint quadratic sums (from any proof of eq. (41) in the form `Eq41Statement`): there is `C < ∞` (depending
only on `d`) such that for `1 < r ≤ 2`, `π` with eq. (16) and Borel `h ∈ L^r`, outside a polar set
`E_h` of starting points, almost surely
`limsup_n ∑_i |Δ_i B|^2 |h(b_{i+1})| ≤ C ∫_0^T Mh(B(s)) ds`. -/
theorem eq_41_qv_of (h41 : Eq41Statement d T) (hT : 0 < T) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ {r : ℝ}, 1 < r → r ≤ 2 → ∀ (π : ℕ → Partition T), MeshSummable π r →
      ∀ {h : Rd d → ℝ}, Measurable h → MemLp h (ENNReal.ofReal r) →
      ∃ E : Set (Rd d), IsBrownianPolar d T E ∧ ∀ x ∉ E,
        ∀ᵐ ω ∂CanonicalWienerSpace.P (T := T) x,
          limsup (fun n => ∑ i : Fin (π n).m,
              ENNReal.ofReal (‖CanonicalWienerSpace.B ((π n).right i) ω -
                CanonicalWienerSpace.B ((π n).left i) ω‖ ^ 2) *
              ‖h (CanonicalWienerSpace.B ((π n).right i) ω)‖ₑ) atTop ≤
            C * ∫⁻ s in Ioc 0 T, localMaximalFunction.full h (CanonicalWienerSpace.B s ω) := by
  obtain ⟨C', hC', h41⟩ := eq_41_of_moments_of h41 hT
  set C₁ : ℝ := 32 * (16 ^ ((d : ℝ) / 2) / 8)
  refine ⟨ENNReal.ofReal C₁ * C', ENNReal.mul_ne_top ENNReal.ofReal_ne_top hC', ?_⟩
  intro r hr hr2 π hπ h hh hLp
  obtain ⟨E, hE, hx⟩ := h41 hr hr2 π hπ (measurable_qvReward hh) (C := C₁) (C₂ := C₁)
    (by positivity) hh hLp
    (fun τ hτ y => by
      have := lintegral_qvReward_le hτ zero_le_one one_le_two hh.enorm y
      simp only [sub_self, Real.rpow_zero, mul_one, ENNReal.rpow_one] at this
      exact this)
    (fun τ hτ y => by
      have := lintegral_qvReward_le hτ (by linarith : (0 : ℝ) ≤ r) hr2 hh.enorm y
      rw [show 32 * τ ^ (r - 1) * (16 ^ ((d : ℝ) / 2) / 8) = C₁ * τ ^ (r - 1) by ring] at this
      exact this)
  refine ⟨E, hE, fun x hx' => ?_⟩
  filter_upwards [hx x hx'] with ω hω
  simpa only [reward_qvReward] using hω

/-- **Eq. (41)** for the right-endpoint quadratic sums (alternative proof): there is `C < ∞` (depending
only on `d`) such that for `1 < r ≤ 2`, `π` with eq. (16) and Borel `h ∈ L^r`, outside a polar set
`E_h` of starting points, almost surely
`limsup_n ∑_i |Δ_i B|^2 |h(b_{i+1})| ≤ C ∫_0^T Mh(B(s)) ds`. -/
theorem eq_41_qv (hd : 0 < d) (hT : 0 < T) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ {r : ℝ}, 1 < r → r ≤ 2 → ∀ (π : ℕ → Partition T), MeshSummable π r →
      ∀ {h : Rd d → ℝ}, Measurable h → MemLp h (ENNReal.ofReal r) →
      ∃ E : Set (Rd d), IsBrownianPolar d T E ∧ ∀ x ∉ E,
        ∀ᵐ ω ∂CanonicalWienerSpace.P (T := T) x,
          limsup (fun n => ∑ i : Fin (π n).m,
              ENNReal.ofReal (‖CanonicalWienerSpace.B ((π n).right i) ω -
                CanonicalWienerSpace.B ((π n).left i) ω‖ ^ 2) *
              ‖h (CanonicalWienerSpace.B ((π n).right i) ω)‖ₑ) atTop ≤
            C * ∫⁻ s in Ioc 0 T, localMaximalFunction.full h (CanonicalWienerSpace.B s ω) :=
  eq_41_qv_of (eq_41_statement hd hT) hT

end appendix_B

end WeakPathwiseIto
