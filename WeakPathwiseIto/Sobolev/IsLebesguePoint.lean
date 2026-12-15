/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache-2.0 license as described in file LICENSE.
-/
module

public import Mathlib
public import WeakPathwiseIto.Basic.Rd

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal RealInnerProductSpace

namespace WeakPathwiseIto

/-- `x` is a Lebesgue point of `f`: `⨍_{B(x,r)} |f(y) - c| dy → 0` as `r → 0` for some `c`. -/
def IsLebesguePoint {d : ℕ} (f : Rd d → ℝ) (x : Rd d) : Prop :=
  ∃ c : ℝ, Tendsto (fun r : ℝ => ⨍ y in Metric.ball x r, |f y - c|) (𝓝[>] 0) (𝓝 0)

namespace IsLebesguePoint

variable {d : ℕ}

/-- **Subgoal** (Definition 4.3, continuous functions): every point is a Lebesgue point of a
continuous function, with value `f(x)`. -/
theorem tendsto_of_continuous {f : Rd d → ℝ} (hf : Continuous f) (x : Rd d) :
    Tendsto (fun r : ℝ => ⨍ y in Metric.ball x r, |f y - f x|) (𝓝[>] 0) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hc : ContinuousAt f x := hf.continuousAt
  rw [Metric.continuousAt_iff] at hc
  obtain ⟨δ, hδ, hδε⟩ := hc (ε / 2) (half_pos hε)
  have hmem : Ioo (0 : ℝ) δ ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT hδ
  filter_upwards [hmem] with r hr
  have hfin : volume (Metric.ball x r) ≠ ⊤ := measure_ball_lt_top.ne
  have hpos : volume (Metric.ball x r) ≠ 0 := (Metric.measure_ball_pos volume x hr.1).ne'
  have hreal : 0 < volume.real (Metric.ball x r) := by
    rw [measureReal_def]; exact ENNReal.toReal_pos hpos hfin
  have hint : IntegrableOn (fun y => |f y - f x|) (Metric.ball x r) :=
    ((hf.sub continuous_const).abs.continuousOn.integrableOn_compact (isCompact_closedBall x r)).mono_set
      Metric.ball_subset_closedBall
  have hle : ∫ y in Metric.ball x r, |f y - f x| ≤ ∫ y in Metric.ball x r, ε / 2 := by
    refine setIntegral_mono_on hint (integrableOn_const hfin) measurableSet_ball fun y hy => ?_
    have := hδε (lt_of_lt_of_le (Metric.mem_ball.1 hy) hr.2.le)
    rw [Real.dist_eq] at this
    exact this.le
  rw [Real.dist_eq, sub_zero, setAverage_eq, smul_eq_mul]
  have hnn : 0 ≤ (volume.real (Metric.ball x r))⁻¹ * ∫ y in Metric.ball x r, |f y - f x| :=
    mul_nonneg (inv_nonneg.2 hreal.le) (integral_nonneg fun y => abs_nonneg _)
  rw [abs_of_nonneg hnn]
  rw [setIntegral_const, smul_eq_mul] at hle
  calc (volume.real (Metric.ball x r))⁻¹ * ∫ y in Metric.ball x r, |f y - f x|
      ≤ (volume.real (Metric.ball x r))⁻¹ * (volume.real (Metric.ball x r) * (ε / 2)) :=
        mul_le_mul_of_nonneg_left hle (inv_nonneg.2 hreal.le)
    _ = ε / 2 := by field_simp
    _ < ε := half_lt_self hε

/-- **Subgoal** (Definition 4.3, continuous functions): every point is a Lebesgue point of a
continuous function. -/
theorem of_continuous {f : Rd d → ℝ} (hf : Continuous f) (x : Rd d) : IsLebesguePoint f x :=
  ⟨f x, tendsto_of_continuous hf x⟩

end IsLebesguePoint

end WeakPathwiseIto
