/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache-2.0 license as described in file LICENSE.
-/
module

public import Mathlib
public import WeakPathwiseIto.Basic.Partition

/-!
# The step-ratio constant `M₂` of Lemma C.1 (v3, Appendix C)

`M₂ := sup_{n, 1 ≤ i < m(n)} Δt_i^n / Δt_{i-1}^n`. As for `MeshSummable` and
`BalancedPartitions`, the partition index runs over `n ≥ 1` (the Lean index `0` is unused).
The paper's hypothesis `M₂ < ∞` is `BddAbove (successiveRatioBound.ratios π)`.
-/

@[expose] public section

noncomputable section

open Set

namespace WeakPathwiseIto

variable {T : ℝ}

/-- **Subgoal** (Lemma C.1, `M₂`): the set of successive step ratios `Δt_i^n / Δt_{i-1}^n`,
`n ≥ 1`, `1 ≤ i < m(n)` (`j = i - 1`). -/
def successiveRatioBound.ratios (π : ℕ → Partition T) : Set ℝ :=
  {q | ∃ n, 1 ≤ n ∧ ∃ i j : Fin (π n).m, j.val + 1 = i.val ∧
    q = ((π n).right i - (π n).left i) / ((π n).right j - (π n).left j)}

/-- **Appendix C** (the constant `M₂` of Lemma C.1):
`M₂ := sup_{n, 1 ≤ i < m(n)} Δt_i^n / Δt_{i-1}^n`. -/
def successiveRatioBound (π : ℕ → Partition T) : ℝ := sSup (successiveRatioBound.ratios π)

namespace successiveRatioBound

/-- **Subgoal** (Lemma C.1, index shift): the interval `i - 1` preceding interval `i`
(`0 ↦ 0`). -/
def prev (π : Partition T) (i : Fin π.m) : Fin π.m :=
  ⟨i.val - 1, lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩

/-- **Subgoal** (Lemma C.1, index shift): for `i ≥ 1`, `t_{(i-1)+1} = t_i`. -/
theorem right_prev (π : Partition T) (i : Fin π.m) (hi : 1 ≤ i.val) :
    π.right (prev π i) = π.left i := by
  unfold Partition.right Partition.left prev
  congr 1; ext; simp; omega

/-- **Subgoal** (Lemma C.1, index shift): `∑_{i ≥ 1} f(i - 1) ≤ ∑_j f(j)` for `f ≥ 0`. -/
theorem sum_prev_le {α : Type*} [AddCommMonoid α] [PartialOrder α] [IsOrderedAddMonoid α]
    (π : Partition T) (f : Fin π.m → α) (hf : ∀ j, 0 ≤ f j) :
    ∑ i ∈ Finset.univ.filter (fun i : Fin π.m => 1 ≤ i.val), f (prev π i) ≤ ∑ j, f j := by
  rw [← Finset.sum_image (f := f) (g := prev π)]
  · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun j _ _ => hf j)
  · intro a ha b hb hab
    rw [Finset.mem_coe, Finset.mem_filter] at ha hb
    have := congrArg Fin.val hab
    change a.val - 1 = b.val - 1 at this
    ext; omega

/-- **Subgoal** (Lemma C.1): `M₂ ≥ 0`. -/
theorem nonneg (π : ℕ → Partition T) : 0 ≤ successiveRatioBound π := by
  refine Real.sSup_nonneg fun q hq => ?_
  obtain ⟨n, -, i, j, -, rfl⟩ := hq
  exact div_nonneg (sub_pos.2 ((π n).left_lt_right i)).le (sub_pos.2 ((π n).left_lt_right j)).le

/-- **Subgoal** (Lemma C.1): if `M₂ < ∞` then `Δt_i^n ≤ M₂ Δt_{i-1}^n` for `n ≥ 1`, `i ≥ 1`. -/
theorem gap_le (π : ℕ → Partition T) (hM : BddAbove (ratios π)) {n : ℕ} (hn : 1 ≤ n)
    (i : Fin (π n).m) (hi : 1 ≤ i.val) :
    (π n).right i - (π n).left i ≤
      successiveRatioBound π * ((π n).right (prev (π n) i) - (π n).left (prev (π n) i)) := by
  have hpos := sub_pos.2 ((π n).left_lt_right (prev (π n) i))
  have hq : ((π n).right i - (π n).left i) /
      ((π n).right (prev (π n) i) - (π n).left (prev (π n) i)) ≤ successiveRatioBound π :=
    le_csSup hM ⟨n, hn, i, prev (π n) i, by simp only [prev]; omega, rfl⟩
  rwa [div_le_iff₀ hpos] at hq

end successiveRatioBound

end WeakPathwiseIto
