/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache-2.0 license as described in file LICENSE.
-/
module

public import Mathlib
public import WeakPathwiseIto.Basic.Partition

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

namespace WeakPathwiseIto

/-- **Eq. (16)** (mesh summability): for `1 < p < ∞` and `r = min(p, 2)`,
`∑_{n ≥ 1} |π_n|^{r-1} < ∞`. -/
def MeshSummable {T : ℝ} (π : ℕ → Partition T) (r : ℝ) : Prop :=
  Summable fun n => (π (n + 1)).mesh ^ (r - 1)

namespace MeshSummable

variable {T : ℝ} {π : ℕ → Partition T}

/-- **Subgoal** (eq. (16)): the mesh is at most `T`. -/
theorem mesh_le (p : Partition T) : p.mesh ≤ T :=
  Real.iSup_le (fun i => by
    have h1 := (p.t_mem i.castSucc).1
    have h2 := (p.t_mem i.succ).2
    simp only [Partition.left, Partition.right]
    linarith) p.nonneg

/-- **Subgoal** (Section 5.2, after eq. (16): summability of the mesh sizes `∑_n |π_n|`): for
`1 < r ≤ 2`, mesh summability implies summability of the mesh sizes. -/
theorem summable_mesh {r : ℝ} (h : MeshSummable π r) (hr : 1 < r) (hr2 : r ≤ 2) :
    Summable fun n => (π (n + 1)).mesh := by
  refine Summable.of_nonneg_of_le (fun n => (π (n + 1)).mesh_nonneg) (fun n => ?_)
    (h.mul_right (T ^ (2 - r)))
  have h0 := (π (n + 1)).mesh_nonneg
  have hT := (π (n + 1)).nonneg
  calc (π (n + 1)).mesh = (π (n + 1)).mesh ^ (r - 1) * (π (n + 1)).mesh ^ (2 - r) := by
        rw [← Real.rpow_add_of_nonneg h0 (by linarith) (by linarith)]
        norm_num
    _ ≤ (π (n + 1)).mesh ^ (r - 1) * T ^ (2 - r) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow h0 (mesh_le _) (by linarith))
          (Real.rpow_nonneg h0 _)

end MeshSummable

end WeakPathwiseIto
