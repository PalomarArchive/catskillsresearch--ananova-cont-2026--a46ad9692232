/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache-2.0 license as described in file LICENSE.
-/
module

public import Mathlib
public import WeakPathwiseIto.Main.Proposition53Assembly

/-!
# Brownian quadratic variation under summable mesh (Section 5.2, Appendix B)

v3, Section 5.2: if `∑_n |π_n| < ∞` then Brownian paths belong to `Q^π([0,T]; ℝ^d)` with
`[B]_π(t) = t I_d`, almost surely for every starting point.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal RealInnerProductSpace

namespace WeakPathwiseIto

namespace appendix_B

variable {T : ℝ} {d : ℕ}

/-- **Subgoal** (Appendix B): `|e_i + e_j|^2 = |e_i|^2 + |e_j|^2 + 2 δ_{ij}` with `|e_i| = 1`. -/
theorem norm_basisVec_add_sq (i j : Fin d) :
    ‖Rd.basisVec i + Rd.basisVec j‖ ^ 2 = 2 + 2 * (if i = j then 1 else 0) := by
  have hn : ∀ k : Fin d, ‖Rd.basisVec k‖ = 1 := fun k => by simp [Rd.basisVec]
  have hi : ⟪Rd.basisVec i, Rd.basisVec j⟫ = if i = j then 1 else 0 := by
    simp [Rd.basisVec, EuclideanSpace.inner_single_left]
  rw [norm_add_sq_real, hn, hn, hi]
  ring

/-- **Subgoal** (Section 5.2, Appendix B: Brownian quadratic variation): if `∑_n |π_n| < ∞`, then
for every starting point `x`, almost surely `B ∈ Q^π([0,T]; ℝ^d)` with `[B]_π(t) = t I_d`. -/
theorem ae_hasQuadraticVariation (hT : 0 < T) {π : ℕ → Partition T}
    (hπ : Summable fun n => (π (n + 1)).mesh) (x : Rd d) :
    ∀ᵐ ω ∂CanonicalWienerSpace.P (T := T) x,
      ∃ h : HasQuadraticVariation π (CanonicalWienerSpace.path ω),
        ∀ i j : Fin d, ∀ t, h.covariation i j t = if i = j then t else 0 := by
  have hc := ae_all_iff.2 fun i : Fin d =>
    proposition_5_3.ae_tendsto_discreteQV_inner hT hπ x (Rd.basisVec i)
  have hp := ae_all_iff.2 fun i : Fin d => ae_all_iff.2 fun j : Fin d =>
    proposition_5_3.ae_tendsto_discreteQV_inner hT hπ x (Rd.basisVec i + Rd.basisVec j)
  filter_upwards [hc, hp] with ω hωc hωp
  let hmk : ∀ (c : ℝ), 0 ≤ c → ∀ (y : ℝ → ℝ),
      (∀ t ∈ Icc 0 T, Tendsto (fun n => discreteQuadraticVariation (π n) y t) atTop
        (𝓝 (c * t))) → HasScalarQuadraticVariation π y := fun c hc y hy =>
    { qv := fun t => c * t
      tendsto := hy
      continuousOn := (continuous_const.mul continuous_id).continuousOn
      monotoneOn := fun a _ b _ hab => mul_le_mul_of_nonneg_left hab hc }
  refine ⟨{ coord := fun i => hmk _ (sq_nonneg _) _ (hωc i)
            pair := fun i j => hmk (‖Rd.basisVec i + Rd.basisVec j‖ ^ 2) (sq_nonneg _) _
              fun t ht => by simpa only [Rd.coord, inner_add_right] using hωp i j t ht },
    fun i j t => ?_⟩
  show ((‖Rd.basisVec i + Rd.basisVec j‖ ^ 2 * t) - ‖Rd.basisVec i‖ ^ 2 * t -
    ‖Rd.basisVec j‖ ^ 2 * t) / 2 = _
  have h1 : ∀ k : Fin d, ‖Rd.basisVec k‖ = 1 := fun k => by
    simp [Rd.basisVec]
  rw [norm_basisVec_add_sq, h1, h1]
  split_ifs <;> ring

end appendix_B

end WeakPathwiseIto
