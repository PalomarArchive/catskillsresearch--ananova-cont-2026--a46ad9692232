/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache-2.0 license as described in file LICENSE.
-/
module

public import Mathlib
public import WeakPathwiseIto.Occupation.Lemma42

/-!
# Theorem 5.2 (v3), Appendix B: weighted right-endpoint sums for continuous integrands

Deterministic tools for the Appendix B step in which, for each approximating function `h_j`, the
three partial sums are shown to converge uniformly in `t`. If nonnegative weights `w_i` attached to the cells of `π_n` have cumulative
sums `W_n(s) = ∑_{t_{i+1} ≤ s} w_i → c s` for every `s ∈ [0, T]`, then for every `g` continuous on
`[0, T]`, `∑_{t_{i+1} ≤ t} g(t_{i+1}) w_i → c ∫_0^t g` uniformly in `t ∈ [0, T]`. With
`w_i = Δt_i` (`c = 1`) these are the Riemann sums of the paper; with `w_i = |Δ_i B|^2` (`c = d`,
Brownian quadratic variation) they are the weighted quadratic sums. Uniformity in `t` comes from
monotonicity in `t` for `g ≥ 0` (Pólya's theorem, `tendstoUniformlyOn_of_monotoneOn`) instead of the
paper's step-function approximation.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

namespace WeakPathwiseIto

namespace appendix_B

variable {T : ℝ}

/-- **Subgoal** (Theorem 5.2, Appendix B, uniformity in `t`; Pólya's theorem): functions monotone on
`[0, T]` converging pointwise on `[0, T]` to a continuous limit converge uniformly on `[0, T]`. -/
theorem tendstoUniformlyOn_of_monotoneOn {F : ℕ → ℝ → ℝ} {G : ℝ → ℝ}
    (hF : ∀ n, MonotoneOn (F n) (Icc 0 T)) (hG : ContinuousOn G (Icc 0 T))
    (h : ∀ t ∈ Icc 0 T, Tendsto (fun n => F n t) atTop (𝓝 (G t))) :
    TendstoUniformlyOn F G atTop (Icc 0 T) := by
  rcases lt_or_ge T 0 with hT | hT
  · rw [Icc_eq_empty (by linarith)]
    exact tendstoUniformlyOn_empty
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hε3 : 0 < ε / 3 := by positivity
  obtain ⟨δ, hδ, hδG⟩ := Metric.uniformContinuousOn_iff_le.1
    (isCompact_Icc.uniformContinuousOn_of_continuous hG) (ε / 3) hε3
  obtain ⟨K, hK⟩ := exists_nat_gt (T / δ)
  have hK' : (0 : ℝ) < K := lt_of_le_of_lt (div_nonneg hT hδ.le) hK
  have hK0 : 0 < K := by exact_mod_cast hK'
  set u : ℕ → ℝ := fun k => k * T / K with hu
  have hum : ∀ k ≤ K, u k ∈ Icc 0 T := fun k hk => by
    refine ⟨by positivity, ?_⟩
    rw [hu, div_le_iff₀ hK']
    exact mul_comm (T) K ▸ mul_le_mul_of_nonneg_right (by exact_mod_cast hk) hT
  have hgap : ∀ k, u (k + 1) - u k = T / K := fun k => by
    simp only [hu]; push_cast; ring
  have hTK : T / K ≤ δ := by
    rw [div_le_iff₀ hK']
    rw [div_lt_iff₀ hδ] at hK
    linarith
  have hev : ∀ᶠ n in atTop, ∀ k ∈ Finset.range (K + 1), dist (F n (u k)) (G (u k)) < ε / 3 :=
    (Finset.eventually_all _).2 fun k hk =>
      (h _ (hum k (Finset.mem_range_succ_iff.1 hk))).eventually (Metric.ball_mem_nhds _ hε3)
  filter_upwards [hev] with n hn t ht
  -- the cell `[u k, u (k+1)]` containing `t`
  obtain ⟨k, hkK, hkt, htk⟩ : ∃ k, k + 1 ≤ K ∧ u k ≤ t ∧ t ≤ u (k + 1) := by
    rcases hT.eq_or_lt with hT0 | hT0
    · refine ⟨0, hK0, ?_, ?_⟩ <;> simp [hu, ← hT0] <;> linarith [ht.1, ht.2, hT0]
    set k := min ⌊t * K / T⌋₊ (K - 1)
    have hfl : (⌊t * K / T⌋₊ : ℝ) ≤ t * K / T := Nat.floor_le (by have := ht.1; positivity)
    refine ⟨k, by omega, ?_, ?_⟩
    · have hk : (k : ℝ) ≤ t * K / T := le_trans (by exact_mod_cast min_le_left _ _) hfl
      rw [hu, div_le_iff₀ hK']
      rw [le_div_iff₀ hT0] at hk
      linarith
    · rcases le_total ⌊t * K / T⌋₊ (K - 1) with hle | hle
      · have hk : k = ⌊t * K / T⌋₊ := min_eq_left hle
        have hlt := Nat.lt_floor_add_one (t * K / T)
        rw [← hk, div_lt_iff₀ hT0] at hlt
        simp only [hu]
        rw [le_div_iff₀ hK']
        push_cast
        linarith
      · have hk : k = K - 1 := min_eq_right hle
        have : k + 1 = K := by omega
        rw [this]
        simp only [hu]
        rw [show (K : ℝ) * T / K = T by field_simp]
        exact ht.2
  have h1 := hum k (by omega)
  have h2 := hum (k + 1) hkK
  have hd1 : dist (G (u k)) (G t) ≤ ε / 3 := hδG _ h1 _ ht (by
    rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (by linarith)]
    linarith [hgap k])
  have hd2 : dist (G (u (k + 1))) (G t) ≤ ε / 3 := hδG _ h2 _ ht (by
    rw [Real.dist_eq, abs_of_nonneg (by linarith)]
    linarith [hgap k])
  have hn1 := hn k (Finset.mem_range.2 (by omega))
  have hn2 := hn (k + 1) (Finset.mem_range.2 (by omega))
  have hm1 := hF n h1 ht hkt
  have hm2 := hF n ht h2 htk
  rw [Real.dist_eq] at hd1 hd2 hn1 hn2 ⊢
  rw [abs_lt] at hn1 hn2 ⊢
  rw [abs_le] at hd1 hd2
  constructor <;> linarith

/-- **Subgoal** (Theorem 5.2, Appendix B, Riemann sums): with the grid `s_k = k t / K`, if `g` varies
by at most `η` over distances `≤ t / K` on `[0, t]`, then
`|∑_{k<K} g(s_{k+1}) (c s_{k+1} - c s_k) - c ∫_0^t g| ≤ |c| t η`. -/
theorem abs_grid_sub_integral_le {t : ℝ} (ht : 0 ≤ t) {K : ℕ} (hK : 0 < K) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc 0 t)) {η : ℝ}
    (hη : ∀ x ∈ Icc 0 t, ∀ y ∈ Icc 0 t, |x - y| ≤ t / K → |g x - g y| ≤ η) (c : ℝ) :
    |∑ k ∈ Finset.range K, g ((k + 1 : ℕ) * t / K) * (c * ((k + 1 : ℕ) * t / K) -
        c * ((k : ℕ) * t / K)) - c * ∫ s in (0 : ℝ)..t, g s| ≤ |c| * t * η := by
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  set s : ℕ → ℝ := fun k => (k : ℕ) * t / K with hs
  have hsm : ∀ k ≤ K, s k ∈ Icc 0 t := fun k hk => by
    refine ⟨by positivity, ?_⟩
    rw [hs, div_le_iff₀ hK']
    exact mul_comm t K ▸ mul_le_mul_of_nonneg_right (by exact_mod_cast hk) ht
  have hgap : ∀ k, s (k + 1) - s k = t / K := fun k => by simp only [hs]; push_cast; ring
  have hmono : ∀ k, s k ≤ s (k + 1) := fun k => by linarith [hgap k, div_nonneg ht hK'.le]
  have hint : ∀ k < K, IntervalIntegrable g volume (s k) (s (k + 1)) := fun k hk =>
    (hg.mono (Icc_subset_Icc (hsm k hk.le).1 (hsm (k + 1) hk).2 |>.trans' (by
      rw [uIcc_of_le (hmono k)]))).intervalIntegrable
  have hsum : ∫ x in (0 : ℝ)..t, g x = ∑ k ∈ Finset.range K, ∫ x in s k..s (k + 1), g x := by
    rw [intervalIntegral.sum_integral_adjacent_intervals hint]
    simp [hs, hK'.ne']
  have hη0 : 0 ≤ η := le_trans (abs_nonneg _) (hη 0 ⟨le_rfl, ht⟩ 0 ⟨le_rfl, ht⟩ (by simp; positivity))
  have hcell : ∀ k < K, |g (s (k + 1)) * (t / K) - ∫ x in s k..s (k + 1), g x| ≤ η * (t / K) := by
    intro k hk
    have hc : ∫ x in s k..s (k + 1), g (s (k + 1)) = g (s (k + 1)) * (t / K) := by
      rw [intervalIntegral.integral_const, hgap, smul_eq_mul, mul_comm]
    rw [← hc, ← intervalIntegral.integral_sub intervalIntegrable_const (hint k hk)]
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := s k) (b := s (k + 1))
      (f := fun x => g (s (k + 1)) - g x) (C := η) (fun x hx => by
        rw [uIoc_of_le (hmono k)] at hx
        have hx1 : x ∈ Icc 0 t := ⟨(hsm k hk.le).1.trans hx.1.le, hx.2.trans (hsm (k + 1) hk).2⟩
        rw [Real.norm_eq_abs]
        refine hη _ (hsm (k + 1) hk) _ hx1 ?_
        rw [abs_of_nonneg (by linarith [hx.2])]
        linarith [hx.1, hgap k])
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 (hmono k)), hgap] at this
    linarith
  have e : ∑ k ∈ Finset.range K, g ((k + 1 : ℕ) * t / K) * (c * ((k + 1 : ℕ) * t / K) -
      c * ((k : ℕ) * t / K)) = c * ∑ k ∈ Finset.range K, g (s (k + 1)) * (t / K) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← mul_sub]
    have := hgap k
    simp only [hs] at this ⊢
    rw [this]
    ring
  rw [e, hsum, ← mul_sub, abs_mul, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg c)
  calc |∑ k ∈ Finset.range K, g (s (k + 1)) * (t / K) -
        ∑ k ∈ Finset.range K, ∫ x in s k..s (k + 1), g x|
      ≤ ∑ k ∈ Finset.range K, η * (t / K) := by
        rw [← Finset.sum_sub_distrib]
        exact (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun k hk => hcell k (Finset.mem_range.1 hk))
    _ = t * η := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        field_simp

/-- **Subgoal** (Theorem 5.2, Appendix B, weighted right-endpoint sums at a fixed time): if
nonnegative cell weights have cumulative sums `∑_{t_{i+1} ≤ s} w_i → c s` for every `s ∈ [0, T]`
and `g` is continuous on `[0, T]`, then `∑_{t_{i+1} ≤ t} g(t_{i+1}) w_i → c ∫_0^t g` for
`t ∈ [0, T]`. -/
theorem tendsto_sum_weighted {π : ℕ → Partition T} {w : ∀ n, Fin (π n).m → ℝ}
    (hw : ∀ n i, 0 ≤ w n i) {c : ℝ}
    (hW : ∀ s ∈ Icc 0 T, Tendsto (fun n => ∑ i ∈ Finset.univ.filter (fun i => (π n).right i ≤ s),
      w n i) atTop (𝓝 (c * s)))
    {g : ℝ → ℝ} (hg : ContinuousOn g (Icc 0 T)) {t : ℝ} (ht : t ∈ Icc 0 T) :
    Tendsto (fun n => ∑ i ∈ Finset.univ.filter (fun i => (π n).right i ≤ t),
      g ((π n).right i) * w n i) atTop (𝓝 (c * ∫ s in (0 : ℝ)..t, g s)) := by
  rcases ht.1.eq_or_lt with ht0 | ht0
  · have he : ∀ n, Finset.univ.filter (fun i : Fin (π n).m => (π n).right i ≤ t) = ∅ := by
      intro n
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
        not_le, ← ht0]
      exact lt_of_le_of_lt ((π n).t_mem i.castSucc).1 ((π n).left_lt_right i)
    simp only [he, Finset.sum_empty]
    rw [← ht0, intervalIntegral.integral_same, mul_zero]
    exact tendsto_const_nhds
  set W : ℕ → ℝ → ℝ := fun n s =>
    ∑ i ∈ Finset.univ.filter (fun i => (π n).right i ≤ s), w n i with hWdef
  have hWt := hW t ht
  have hc : 0 ≤ c * t := ge_of_tendsto' hWt fun n => Finset.sum_nonneg fun i _ => hw n i
  set M : ℝ := c * t + 1 with hM
  have hevM : ∀ᶠ n in atTop, W n t ≤ M :=
    hWt.eventually (ge_mem_nhds (by linarith))
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hden : 0 < M + |c| * t + 1 := by positivity
  set η : ℝ := ε / (4 * (M + |c| * t + 1)) with hηdef
  have hη : 0 < η := by positivity
  have hgt : ContinuousOn g (Icc 0 t) := hg.mono (Icc_subset_Icc le_rfl ht.2)
  obtain ⟨δ, hδ, hδg⟩ := Metric.uniformContinuousOn_iff_le.1
    (isCompact_Icc.uniformContinuousOn_of_continuous hgt) η hη
  obtain ⟨K, hK⟩ := exists_nat_gt (t / δ)
  have hK' : (0 : ℝ) < K := lt_of_le_of_lt (div_nonneg ht.1 hδ.le) hK
  have hK0 : 0 < K := by exact_mod_cast hK'
  have hTK : t / K ≤ δ := by
    rw [div_le_iff₀ hK']
    rw [div_lt_iff₀ hδ] at hK
    linarith
  have hηg : ∀ x ∈ Icc 0 t, ∀ y ∈ Icc 0 t, |x - y| ≤ t / K → |g x - g y| ≤ η :=
    fun x hx y hy hxy => by
      have := hδg x hx y hy (by rw [Real.dist_eq]; linarith)
      rwa [Real.dist_eq] at this
  have hsk : ∀ k ≤ K, (k : ℝ) * t / K ∈ Icc 0 t := fun k hk => by
    refine ⟨by positivity, ?_⟩
    rw [div_le_iff₀ hK']
    exact mul_comm t K ▸ mul_le_mul_of_nonneg_right (by exact_mod_cast hk) ht.1
  have hskT : ∀ k ≤ K, (k : ℝ) * t / K ∈ Icc 0 T := fun k hk =>
    ⟨(hsk k hk).1, (hsk k hk).2.trans ht.2⟩
  set G : ℝ := ∑ k ∈ Finset.range K, g ((k + 1 : ℕ) * t / K) *
    (c * ((k + 1 : ℕ) * t / K) - c * ((k : ℕ) * t / K)) with hGdef
  have hGn : Tendsto (fun n => ∑ k ∈ Finset.range K, g ((k + 1 : ℕ) * t / K) *
      (W n ((k + 1 : ℕ) * t / K) - W n ((k : ℕ) * t / K))) atTop (𝓝 G) :=
    tendsto_finsetSum _ fun k hk => tendsto_const_nhds.mul
      ((hW _ (hskT (k + 1) (Finset.mem_range.1 hk))).sub (hW _ (hskT k (Finset.mem_range.1 hk).le)))
  have hevG := hGn.eventually (Metric.ball_mem_nhds G (by positivity : 0 < ε / 4))
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hevM.and hevG)
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨hMn, hGn'⟩ := hN n hn
  rw [Real.dist_eq] at hGn'
  have hr : ∀ i, min ((π n).right i) t ∈ Ioc 0 t := fun i =>
    ⟨lt_min (lt_of_le_of_lt ((π n).t_mem i.castSucc).1 ((π n).left_lt_right i)) ht0,
      min_le_right _ _⟩
  have hw' : ∀ i, 0 ≤ (if (π n).right i ≤ t then w n i else 0) := fun i => by
    split_ifs
    · exact hw n i
    · exact le_rfl
  have hgrid := lemma_4_2.abs_sum_sub_grid_le hr hw' hK0 hηg
  have e1 : ∑ i, g (min ((π n).right i) t) * (if (π n).right i ≤ t then w n i else 0) =
      ∑ i ∈ Finset.univ.filter (fun i => (π n).right i ≤ t), g ((π n).right i) * w n i := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : (π n).right i ≤ t
    · simp [h]
    · simp [h]
  have e2 : ∀ s ≤ t, ∑ i ∈ Finset.univ.filter (fun i => min ((π n).right i) t ≤ s),
      (if (π n).right i ≤ t then w n i else 0) = W n s := by
    intro s hs
    simp only [hWdef]
    rw [Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : (π n).right i ≤ t
    · simp [h]
    · have h' : ¬ (π n).right i ≤ s := fun h' => h (h'.trans hs)
      simp [h, h']
  have e3 : ∑ i, (if (π n).right i ≤ t then w n i else 0) = W n t := by
    simp only [hWdef]
    rw [Finset.sum_filter]
  have eG : ∑ k ∈ Finset.range K, g ((k + 1 : ℕ) * t / K) *
      (∑ i ∈ Finset.univ.filter (fun i => min ((π n).right i) t ≤ (k + 1 : ℕ) * t / K),
          (if (π n).right i ≤ t then w n i else 0) -
        ∑ i ∈ Finset.univ.filter (fun i => min ((π n).right i) t ≤ (k : ℕ) * t / K),
          (if (π n).right i ≤ t then w n i else 0)) =
      ∑ k ∈ Finset.range K, g ((k + 1 : ℕ) * t / K) *
        (W n ((k + 1 : ℕ) * t / K) - W n ((k : ℕ) * t / K)) :=
    Finset.sum_congr rfl fun k hk => by
      rw [e2 _ (hsk (k + 1) (Finset.mem_range.1 hk)).2, e2 _ (hsk k (Finset.mem_range.1 hk).le).2]
  rw [e1, eG, e3] at hgrid
  have hint := abs_grid_sub_integral_le ht.1 hK0 hgt hηg c
  rw [← hGdef] at hint
  rw [Real.dist_eq]
  have hW0 : 0 ≤ W n t := Finset.sum_nonneg fun i _ => hw n i
  have hηM : η * (M + |c| * t) < ε / 4 := by
    rw [hηdef, div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [abs_nonneg c]
  have h1 : η * W n t ≤ η * M := mul_le_mul_of_nonneg_left hMn hη.le
  calc |∑ i ∈ Finset.univ.filter (fun i => (π n).right i ≤ t), g ((π n).right i) * w n i -
        c * ∫ s in (0 : ℝ)..t, g s|
      ≤ |∑ i ∈ Finset.univ.filter (fun i => (π n).right i ≤ t), g ((π n).right i) * w n i -
          ∑ k ∈ Finset.range K, g ((k + 1 : ℕ) * t / K) *
            (W n ((k + 1 : ℕ) * t / K) - W n ((k : ℕ) * t / K))| +
        |∑ k ∈ Finset.range K, g ((k + 1 : ℕ) * t / K) *
            (W n ((k + 1 : ℕ) * t / K) - W n ((k : ℕ) * t / K)) - G| +
        |G - c * ∫ s in (0 : ℝ)..t, g s| := by
          have tri : ∀ a b e f : ℝ, |a - f| ≤ |a - b| + |b - e| + |e - f| := fun a b e f => by
            linarith [abs_sub_le a b f, abs_sub_le b e f]
          exact tri _ _ _ _
    _ < ε := by nlinarith [abs_nonneg c]

/-- **Subgoal** (Theorem 5.2, Appendix B, weighted right-endpoint sums, uniformly in `t`): under the
hypotheses of `tendsto_sum_weighted`, `∑_{t_{i+1} ≤ t} g(t_{i+1}) w_i → c ∫_0^t g` uniformly in
`t ∈ [0, T]` (Pólya for `g^+` and `g^-`). -/
theorem tendstoUniformlyOn_sum_weighted {π : ℕ → Partition T} {w : ∀ n, Fin (π n).m → ℝ}
    (hw : ∀ n i, 0 ≤ w n i) {c : ℝ}
    (hW : ∀ s ∈ Icc 0 T, Tendsto (fun n => ∑ i ∈ Finset.univ.filter (fun i => (π n).right i ≤ s),
      w n i) atTop (𝓝 (c * s)))
    {g : ℝ → ℝ} (hg : ContinuousOn g (Icc 0 T)) :
    TendstoUniformlyOn (fun n t => ∑ i ∈ Finset.univ.filter (fun i => (π n).right i ≤ t),
      g ((π n).right i) * w n i) (fun t => c * ∫ s in (0 : ℝ)..t, g s) atTop (Icc 0 T) := by
  have key : ∀ f : ℝ → ℝ, ContinuousOn f (Icc 0 T) → (∀ s, 0 ≤ f s) →
      TendstoUniformlyOn (fun n t => ∑ i ∈ Finset.univ.filter (fun i => (π n).right i ≤ t),
        f ((π n).right i) * w n i) (fun t => c * ∫ s in (0 : ℝ)..t, f s) atTop (Icc 0 T) := by
    intro f hf hf0
    refine tendstoUniformlyOn_of_monotoneOn (fun n a _ b _ hab => ?_) ?_
      (fun t ht => tendsto_sum_weighted hw hW hf ht)
    · refine Finset.sum_le_sum_of_subset_of_nonneg (fun i => ?_) fun i _ _ =>
        mul_nonneg (hf0 _) (hw n i)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact fun h => h.trans hab
    · rcases lt_or_ge T 0 with hT | hT
      · rw [Icc_eq_empty (by linarith)]
        exact continuousOn_empty _
      have := intervalIntegral.continuousOn_primitive_interval (a := 0) (b := T) (μ := volume)
        (f := f) (by rw [uIcc_of_le hT]; exact hf.integrableOn_Icc)
      rw [uIcc_of_le hT] at this
      exact continuousOn_const.mul this
  have hp := key (fun s => max (g s) 0) (hg.sup continuousOn_const) fun s => le_max_right _ _
  have hm := key (fun s => max (-g s) 0) (hg.neg.sup continuousOn_const)
    fun s => le_max_right _ _
  refine (hp.sub hm).congr (Eventually.of_forall fun n t _ => ?_) |>.congr_right ?_
  · simp only [Pi.sub_apply]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← sub_mul, max_zero_sub_max_neg_zero_eq_self]
  · intro t ht
    simp only [Pi.sub_apply]
    have hgt : ContinuousOn g (Icc 0 t) := hg.mono (Icc_subset_Icc le_rfl ht.2)
    have hi : ∀ f : ℝ → ℝ, ContinuousOn f (Icc 0 t) → IntervalIntegrable f volume 0 t :=
      fun f hf => (hf.mono (by rw [uIcc_of_le ht.1])).intervalIntegrable
    rw [← mul_sub, ← intervalIntegral.integral_sub (hi (fun s => max (g s) 0) (hgt.sup continuousOn_const))
      (hi (fun s => max (-g s) 0) (hgt.neg.sup continuousOn_const))]
    simp only [max_zero_sub_max_neg_zero_eq_self]

end appendix_B

end WeakPathwiseIto
