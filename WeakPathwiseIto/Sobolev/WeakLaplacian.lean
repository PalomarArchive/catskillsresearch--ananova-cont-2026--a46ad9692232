/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache-2.0 license as described in file LICENSE.
-/
module

public import Mathlib
public import WeakPathwiseIto.Basic.Rd

/-!
# The weak Laplacian

The weak Laplacian `ΔF = tr ∇²F = ∑_i ∂_i∂_i F` of a function with weak Hessian `H`, evaluated
through a chosen representative `H` (Proposition 5.4 of arXiv:2608.07365v3).
-/

@[expose] public section

noncomputable section

namespace WeakPathwiseIto

/-- The weak Laplacian `ΔF(z) = tr H(z) = ∑_i ⟨H(z) e_i, e_i⟩` computed from a version `H` of the
weak Hessian of `F`. -/
def weakLaplacian {d : ℕ} (H : Rd d → (Rd d →L[ℝ] Rd d)) (z : Rd d) : ℝ :=
  ∑ i, Rd.coord i (H z (Rd.basisVec i))

end WeakPathwiseIto
