/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache-2.0 license as described in file LICENSE.
-/
module

public import Mathlib
public import WeakPathwiseIto.Basic.Rd
public import WeakPathwiseIto.Sobolev.IsLebesguePoint

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal RealInnerProductSpace

namespace WeakPathwiseIto

/-- The precise representative of eq. (3): `g(x) = lim_{r ↓ 0} ⨍_{B(x,r)} g(y) dy`, wherever this
limit exists and is finite (`preciseRepresentative.Exists`). The paper leaves the value
unspecified at the other points; Lean needs a total function, and we take the `limsup` there
(at points where the limit exists the two agree). -/
def preciseRepresentative {d : ℕ} (g : Rd d → ℝ) (x : Rd d) : ℝ :=
  limsup (fun r : ℝ => ⨍ y in Metric.ball x r, g y) (𝓝[>] 0)

namespace preciseRepresentative

variable {d : ℕ}

/-- The limit in eq. (3) exists and is finite at `x`. -/
def Exists (g : Rd d → ℝ) (x : Rd d) : Prop :=
  ∃ c : ℝ, Tendsto (fun r : ℝ => ⨍ y in Metric.ball x r, g y) (𝓝[>] 0) (𝓝 c)

/-- **Subgoal** (eq. (3)): where the limit exists, the precise representative is that limit. -/
theorem eq_of_tendsto {g : Rd d → ℝ} {x : Rd d} {c : ℝ}
    (h : Tendsto (fun r : ℝ => ⨍ y in Metric.ball x r, g y) (𝓝[>] 0) (𝓝 c)) :
    preciseRepresentative g x = c :=
  h.limsup_eq

/-- **Subgoal** (eq. (3)): where the limit exists, the averages converge to the precise
representative. -/
theorem Exists.tendsto {g : Rd d → ℝ} {x : Rd d} (h : Exists g x) :
    Tendsto (fun r : ℝ => ⨍ y in Metric.ball x r, g y) (𝓝[>] 0) (𝓝 (preciseRepresentative g x)) := by
  obtain ⟨c, hc⟩ := h
  rw [eq_of_tendsto hc]
  exact hc

/-- **Subgoal** (eq. (3) at Lebesgue points): at a Lebesgue point with value `c` of a locally
integrable `g`, the averages in (3) converge to `c`. -/
theorem tendsto_of_isLebesguePoint {g : Rd d → ℝ} (hg : LocallyIntegrable g) {x : Rd d} {c : ℝ}
    (hc : Tendsto (fun r : ℝ => ⨍ y in Metric.ball x r, |g y - c|) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun r : ℝ => ⨍ y in Metric.ball x r, g y) (𝓝[>] 0) (𝓝 c) := by
  have key : ∀ r : ℝ, 0 < r →
      |(⨍ y in Metric.ball x r, g y) - c| ≤ ⨍ y in Metric.ball x r, |g y - c| := by
    intro r hr
    have hfin : volume (Metric.ball x r) ≠ ⊤ := measure_ball_lt_top.ne
    have hpos : volume (Metric.ball x r) ≠ 0 := (Metric.measure_ball_pos volume x hr).ne'
    have hi : IntegrableOn g (Metric.ball x r) :=
      (hg.integrableOn_isCompact (isCompact_closedBall x r)).mono_set Metric.ball_subset_closedBall
    have hreal : volume.real (Metric.ball x r) ≠ 0 := by
      rw [measureReal_def]; exact ENNReal.toReal_ne_zero.2 ⟨hpos, hfin⟩
    rw [setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul]
    have e : (volume.real (Metric.ball x r))⁻¹ * (∫ y in Metric.ball x r, g y) - c =
        (volume.real (Metric.ball x r))⁻¹ * ∫ y in Metric.ball x r, (g y - c) := by
      rw [integral_sub hi (integrableOn_const hfin), setIntegral_const, smul_eq_mul]
      field_simp
    rw [e, abs_mul, abs_inv, abs_of_nonneg measureReal_nonneg]
    exact mul_le_mul_of_nonneg_left abs_integral_le_integral_abs (inv_nonneg.2 measureReal_nonneg)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun r => norm_nonneg _) ?_ hc
  filter_upwards [self_mem_nhdsWithin] with r hr
  rw [Real.norm_eq_abs]
  exact key r hr

/-- **Subgoal** (eq. (3)): the limit in (3) exists at every Lebesgue point of a locally
integrable function. -/
theorem Exists.of_isLebesguePoint {g : Rd d → ℝ} (hg : LocallyIntegrable g) {x : Rd d}
    (h : IsLebesguePoint g x) : Exists g x := by
  obtain ⟨c, hc⟩ := h
  exact ⟨c, tendsto_of_isLebesguePoint hg hc⟩

/-- **Subgoal** (Definition 4.3, continuous functions): for continuous `g` the limit in (3) exists
everywhere. -/
theorem Exists.of_continuous {g : Rd d → ℝ} (hg : Continuous g) (x : Rd d) : Exists g x :=
  Exists.of_isLebesguePoint hg.locallyIntegrable (IsLebesguePoint.of_continuous hg x)

/-- **Subgoal** (Definition 4.3, continuous functions): a continuous function is its own precise
representative. -/
theorem eq_of_continuous {g : Rd d → ℝ} (hg : Continuous g) (x : Rd d) :
    preciseRepresentative g x = g x :=
  eq_of_tendsto (tendsto_of_isLebesguePoint hg.locallyIntegrable
    (IsLebesguePoint.tendsto_of_continuous hg x))

/-- **Subgoal** (Definition 4.3, continuous functions): a continuous function is its own precise
representative. -/
theorem eq_self_of_continuous {g : Rd d → ℝ} (hg : Continuous g) : preciseRepresentative g = g :=
  funext (eq_of_continuous hg)

/-- Coordinatewise precise representative of a vector field `G : ℝ^d → ℝ^d`. -/
def vec (G : Rd d → Rd d) (x : Rd d) : Rd d :=
  ∑ i, preciseRepresentative (fun y => Rd.coord i (G y)) x • Rd.basisVec i

end preciseRepresentative

end WeakPathwiseIto
