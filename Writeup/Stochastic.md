# Stochastic integration infrastructure

Stochastic-integration infrastructure that v3 needs and that neither Mathlib nor the vendored libraries provide: Brownian increments and their law, the elementary and $L^2$ Itô calculus, Doob's weak-type and $L^r$ maximal inequalities, a Lenglart-type energy bound, the general local Itô integral of Proposition 5.4 with its locality and limit theorems, and the von Bahr–Esseen moment inequality used by the original authors' proof of Theorem 5.2. The paper invokes these as standard facts.

@import "Stochastic.svg" {code_block=false, caption="Module dependencies within Stochastic integration infrastructure"}

Subsections follow Lean import order; labels are mathematical English.

- [Brownian increments and elementary Itô calculus](Stochastic/BrownianIncrements.md)
- [The law of Brownian increments and path facts](Stochastic/BrownianLaw.md)
- [Doob's $L^r$ maximal inequality](Stochastic/DoobLr.md)
- [The general local Itô integral](Stochastic/IsGeneralLocalItoIntegral.md)
- [Increments of the $L^2$ Itô integral](Stochastic/ItoIncrement.md)
- [Locality of the Itô integral along an adapted clock](Stochastic/ItoLocality.md)
- [The general local Itô integral: existence and locality](Stochastic/GeneralLocalIto.md)
- [Maximal inequalities and an energy bound for the Itô integral](Stochastic/ItoMaximal.md)
- [Limits of $L^2$ Itô integrals](Stochastic/ItoLimit.md)
- [Itô Riemann sums and $L^2$ Itô integrals](Stochastic/ItoRiemannSums.md)
- [The martingale moment inequality (39)](Stochastic/VonBahrEsseen.md)
