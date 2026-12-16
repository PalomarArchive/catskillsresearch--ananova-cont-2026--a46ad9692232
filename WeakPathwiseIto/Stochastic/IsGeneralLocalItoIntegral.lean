/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache-2.0 license as described in file LICENSE.
-/
module

public import Mathlib
public import WeakPathwiseIto.Main.IsL2ItoIntegral

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal RealInnerProductSpace

namespace WeakPathwiseIto

namespace generalLocalIto

/-- The energy `A(u, ω) = ∫_0^u |θ(s, ω)|² ds` of an integrand `θ`. -/
def energy {d : ℕ} {T : ℝ} (θ : ℝ → CanonicalWienerSpace d T → Rd d) (u : ℝ)
    (ω : CanonicalWienerSpace d T) : ℝ≥0∞ :=
  ∫⁻ s in Ioc 0 u, ‖θ s ω‖ₑ ^ 2

/-- The localizing times `σ_n = inf{t ≥ 0 : ∫_0^t |θ(s)|² ds > n}` (`inf ∅ = ∞`). -/
def localizingTime {d : ℕ} {T : ℝ} (θ : ℝ → CanonicalWienerSpace d T → Rd d) (n : ℕ)
    (ω : CanonicalWienerSpace d T) : ℝ≥0∞ :=
  ⨅ (t : ℝ≥0) (_ : (n : ℝ≥0∞) < energy θ t ω), (t : ℝ≥0∞)

/-- The integrand stopped at `σ_n`: `θ(u) 1_{u ≤ σ_n}`, so that
`∫_0^{t ∧ σ_n} θ dB = ∫_0^t θ(u) 1_{u ≤ σ_n} dB(u)`. -/
def localizedIntegrand {d : ℕ} {T : ℝ} (θ : ℝ → CanonicalWienerSpace d T → Rd d) (n : ℕ)
    (u : ℝ) (ω : CanonicalWienerSpace d T) : Rd d :=
  if ENNReal.ofReal u ≤ localizingTime θ n ω then θ u ω else 0

end generalLocalIto

open generalLocalIto in
/-- `J` is the (general) local Itô integral `J(t) = ∫_0^t θ(s) · dB(s)`, `t ∈ [0, T]`, under
`ℙ_x`, of a progressively measurable integrand `θ` with `∫_0^T |θ(s)|² ds < ∞` almost surely
(the stochastic integral of Proposition 5.4, where no integrability of `E ∫ |θ|²` is
available). It is the standard localization at `σ_n = inf{t : ∫_0^t |θ|² > n}`:
* the stopped integrals `J^n(t) := ∫_0^{t ∧ σ_n} θ dB = ∫_0^t θ 1_{u ≤ σ_n} dB` are `L²` stochastic
  integrals (`IsL2ItoIntegral`; `E ∫_0^T |θ|² 1_{u ≤ σ_n} ≤ n`), taken in versions with continuous
  paths on `[0, T]`;
* `J` has continuous paths on `[0, T]` and `J(t) = J^n(t)` for `t ≤ σ_n`.
Since `σ_n ↑ ∞` a.s. (`∫_0^T |θ|² < ∞`), `J` is determined up to indistinguishability
(`generalLocalIto.ae_eq_of_isGeneralLocalItoIntegral`). -/
def IsGeneralLocalItoIntegral {d : ℕ} {T : ℝ} (x : Rd d)
    (θ : ℝ → CanonicalWienerSpace d T → Rd d) (J : ℝ → CanonicalWienerSpace d T → ℝ) : Prop :=
  IsProgressive θ ∧
    (∀ᵐ ω ∂CanonicalWienerSpace.P (T := T) x, energy θ T ω < ∞) ∧
    ∃ Jn : ℕ → ℝ → CanonicalWienerSpace d T → ℝ,
      (∀ n : ℕ, ∀ t ∈ Icc 0 T, IsL2ItoIntegral x (localizedIntegrand θ n) t (Jn n t)) ∧
      (∀ n : ℕ, ∀ᵐ ω ∂CanonicalWienerSpace.P (T := T) x,
        ContinuousOn (fun t => Jn n t ω) (Icc 0 T)) ∧
      (∀ᵐ ω ∂CanonicalWienerSpace.P (T := T) x, ContinuousOn (fun t => J t ω) (Icc 0 T)) ∧
      (∀ n : ℕ, ∀ᵐ ω ∂CanonicalWienerSpace.P (T := T) x, ∀ t ∈ Icc 0 T,
        ENNReal.ofReal t ≤ localizingTime θ n ω → J t ω = Jn n t ω)

end WeakPathwiseIto
