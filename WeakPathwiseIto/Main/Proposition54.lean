/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache-2.0 license as described in file LICENSE.
-/
module

public import Mathlib
public import WeakPathwiseIto.Main.Proposition54Stochastic

/-!
# Proposition 5.4 (relation with the Föllmer–Protter formula)

Proposition 5.4 of arXiv:2608.07365v3: under the assumptions of Corollary 5.3, outside a polar
set of starting points, almost surely the weak gradient is square integrable along the Brownian
path (eq. (gradient-integrability)), the pathwise integral of Theorem 5.1 is the stochastic Itô
integral (eq. (stochastic-identification)), the generalized covariation is the time integral of
the weak Laplacian (eq. (Laplacian-identification), eq. (25)), and the weak Itô formula
(eq. (weak-Brownian-Ito)) holds, simultaneously for all `t ∈ [0, T]`.

The stochastic integral `∫_0^t ∇F(B(s)) dB(s)` is the general local Itô integral
(`IsGeneralLocalItoIntegral`): no square integrability `E ∫ |∇F(B)|² < ∞` is assumed, and
`∫_0^T |∇F(B(s))|² ds < ∞` a.s. is a conclusion.

ROUTE NOTE: see `Main/Proposition54Stochastic.lean` (no martingale representation theorem; the
limit of `J_m = ∫ ∇F_m(B) dB` is built directly as a general local Itô integral).
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal RealInnerProductSpace

namespace WeakPathwiseIto

variable {d : ℕ} {T : ℝ}

/-- **Proposition 5.4** (relation with the Föllmer–Protter formula). Under the assumptions of
Corollary 5.3 (`π` satisfies eq. (16), `F ∈ W^{2,p}(ℝ^d) ∩ W^{2,1}(ℝ^d)`, `1 < p < ∞`), there
exists a polar set `E` such that for every `x ∉ E`, almost surely under `ℙ_x`,
* eq. (gradient-integrability): `∫_0^T |∇F(B(s))|² ds < ∞`;

and, simultaneously for all `t ∈ [0, T]`,
* eq. (stochastic-identification): `∫_0^t ∇F(B(s)) d^π B(s) = ∫_0^t ∇F(B(s)) dB(s)`;
* eq. (Laplacian-identification): `[∇F(B), B]_π(t) = ∫_0^t ΔF(B(s)) ds`;
* eq. (weak-Brownian-Ito): `F(B(t)) - F(B(0)) = ∫_0^t ∇F(B(s)) dB(s) + ½ ∫_0^t ΔF(B(s)) ds`.

The gradient `G` and the Laplacian `L` may be any finite-valued Borel representatives (`L = tr H`
a.e. for a Borel version `H` of the weak Hessian), and `F` is evaluated through its precise
representative (eq. (3)). The pathwise integral and covariation are those of Theorem 5.1 along the
standard mollifications `F_m = η_m * F` (Corollary 5.3); `∫_0^t ∇F(B(s)) dB(s) = J(t)` is the
(general local) stochastic Itô integral of `∇F(B)`, which exists because of
eq. (gradient-integrability). -/
theorem proposition_5_4 (hd : 0 < d) (hT : 0 < T) {p : ℝ} (hp : 1 < p) {π : ℕ → Partition T}
    (hπ : MeshSummable π (min p 2)) {η : Rd d → ℝ} (hη : IsStandardMollifier η)
    {F : Rd d → ℝ} (hFp : MemW 2 (ENNReal.ofReal p) F) (hF1 : MemW 2 1 F) :
    ∃ E : Set (Rd d), IsBrownianPolar d T E ∧ ∀ x ∉ E,
      ∀ G : Rd d → Rd d, IsWeakGradient F G → Measurable G →
        (∀ᵐ ω ∂CanonicalWienerSpace.P (T := T) x,
          ∫⁻ s in Ioc 0 T, ‖G (CanonicalWienerSpace.B s ω)‖ₑ ^ 2 < ∞) ∧
        ∃ J : ℝ → CanonicalWienerSpace d T → ℝ,
          IsGeneralLocalItoIntegral x (fun s ω => G (CanonicalWienerSpace.path ω s)) J ∧
          ∀ H : Rd d → (Rd d →L[ℝ] Rd d), IsWeakHessian F H → StronglyMeasurable H →
          ∀ L : Rd d → ℝ, Measurable L → L =ᵐ[volume] weakLaplacian H →
            ∀ᵐ ω ∂CanonicalWienerSpace.P (T := T) x,
              ∃ S : ApproximatingSequence π (CanonicalWienerSpace.path ω)
                  (preciseRepresentative F) H,
                S.seq = standardMollification η F ∧ ∀ t ∈ Icc 0 T,
                  weakPathwiseIntegral S t = J t ω ∧
                  weakCovariation S t = ∫ s in (0 : ℝ)..t, L (CanonicalWienerSpace.B s ω) ∧
                  preciseRepresentative F (CanonicalWienerSpace.B t ω) -
                      preciseRepresentative F (CanonicalWienerSpace.B 0 ω) =
                    J t ω + 1 / 2 * ∫ s in (0 : ℝ)..t, L (CanonicalWienerSpace.B s ω) := by
  obtain ⟨E, hE, h⟩ := proposition_5_4.stochastic_part hd hT hp hπ hη hFp hF1
  refine ⟨E, hE, fun x hx G hG hGm => ?_⟩
  obtain ⟨J, hJ, hS⟩ := h x hx G hG hGm
  refine ⟨hJ.2.1, J, hJ, fun H hH hHs L hLm hL => ?_⟩
  set N := {z | L z ≠ weakLaplacian H z} with hN
  have hN0 : volume N = 0 := ae_iff.1 hL
  filter_upwards [hS H hH hHs, corollary_5_3.ae_ae_notMem_of_null hT.le hN0 x] with ω hω hNω
  obtain ⟨S, hSseq, -, hSt⟩ := hω
  have hint : ∀ t ∈ Icc 0 T, ∫ s in (0 : ℝ)..t, L (CanonicalWienerSpace.B s ω) =
      ∫ s in (0 : ℝ)..t, weakLaplacian H (CanonicalWienerSpace.B s ω) := by
    intro t ht
    refine intervalIntegral.integral_congr_ae ?_
    rw [uIoc_of_le ht.1]
    have h' := (ae_restrict_iff' measurableSet_Ioc).1 hNω
    filter_upwards [h'] with s hs hsI
    have := hs (Ioc_subset_Ioc_right ht.2 hsI)
    by_contra hne
    exact this hne
  refine ⟨S, hSseq, fun t ht => ?_⟩
  rw [hint t ht]
  exact hSt t ht

/-- **Proposition 5.4** (consequence used in Proposition 5.5): off the polar set of
Proposition 5.4, `t ↦ F(B(t))` (precise representative) is almost surely continuous on `[0, T]`, by
eq. (weak-Brownian-Ito). -/
theorem proposition_5_4.ae_continuousOn (hd : 0 < d) (hT : 0 < T) {p : ℝ} (hp : 1 < p)
    {π : ℕ → Partition T} (hπ : MeshSummable π (min p 2)) {η : Rd d → ℝ}
    (hη : IsStandardMollifier η) {F : Rd d → ℝ} (hFp : MemW 2 (ENNReal.ofReal p) F)
    (hF1 : MemW 2 1 F) :
    ∃ E : Set (Rd d), IsBrownianPolar d T E ∧ ∀ x ∉ E,
      ∀ G : Rd d → Rd d, IsWeakGradient F G → Measurable G →
      ∀ H : Rd d → (Rd d →L[ℝ] Rd d), IsWeakHessian F H → StronglyMeasurable H →
        ∀ᵐ ω ∂CanonicalWienerSpace.P (T := T) x,
          ContinuousOn (fun t => preciseRepresentative F (CanonicalWienerSpace.B t ω))
            (Icc 0 T) := by
  obtain ⟨E, hE, h⟩ := proposition_5_4.stochastic_part hd hT hp hπ hη hFp hF1
  refine ⟨E, hE, fun x hx G hG hGm H hH hHs => ?_⟩
  obtain ⟨J, -, hS⟩ := h x hx G hG hGm
  filter_upwards [hS H hH hHs] with ω hω
  exact hω.choose_spec.2.1

end WeakPathwiseIto

