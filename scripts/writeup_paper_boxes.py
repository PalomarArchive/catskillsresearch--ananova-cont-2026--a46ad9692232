# Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
"""Paper paraphrases, module titles, section blurbs and alignment notes
for the WeakPathwiseIto writeup scaffold.

Revised to arXiv:2608.07365v3 (https://arxiv.org/abs/2608.07365v3). Page
numbers are those of the v3 PDF compiled from sources/arXiv-2608.07365v3;
line numbers refer to the v3 TeX files in that directory.
"""

from __future__ import annotations

SECTION_BLURBS = {
    "Preliminaries": (
        "Shared Lean infrastructure used throughout the formalization: the "
        "space $\\mathbb R^d$, partitions of $[0,T]$, cubes and balls, "
        "bounded $C^k$ functions, classical Hessians and weak $L^r$ "
        "convergence. The library root `WeakPathwiseIto.lean` "
        "re-exports every public module."
    ),
    "Section21": (
        "Paper §2.1 (v3 pp. 6–7) recalls weak derivatives, the Sobolev "
        "spaces $W^{k,p}$, precise representatives (eq. (3)), the maximal "
        "functions $M_R$ and $M$, and the pointwise estimates Theorems 2.1 "
        "and 2.3 and Lemma 2.2, following Bojarski–Hajłasz. In v3 the second "
        "estimate of Theorem 2.1 is printed in the corrected form that this "
        "formalization had identified. Infrastructure for later sections "
        "(standard mollifications, the weak Laplacian, weak derivatives on the "
        "line and the $\\mathbb R^1\\cong\\mathbb R$ transfer) also lives here."
    ),
    "Section22": (
        "Paper §2.2 (v3 pp. 7–8) introduces the Bessel kernel and Bessel "
        "potential spaces, the capacity $B_{\\alpha,p}$, the canonical Wiener "
        "space, and polar sets (Definition 2.8), together with Theorems 2.6 "
        "and 2.9. The equivalence of polarity and $B_{1,2}$-nullity is proved "
        "here; the paper's citation of Fukushima for that equivalence does "
        "not support it (see the Introduction)."
    ),
    "Section3": (
        "Paper §3 (v3 pp. 9–10) treats continuous paths of finite quadratic "
        "variation along a sequence of partitions, the Föllmer integral, "
        "pathwise covariation, and the $C^2$ change-of-variable formula "
        "(Proposition 3.1, Corollary 3.2)."
    ),
    "Section4": (
        "Paper §4 (v3 pp. 11–16) defines discrete weighted occupation "
        "densities (eq. (7)), compares them to the weighted occupation "
        "measure (Lemma 4.2), introduces the seminorm $\\|\\cdot\\|_{W^0_{\\omega,\\pi}}$ "
        "and the pathwise Sobolev space $W^2_{\\omega,\\pi}$ (Definition 4.3), "
        "and records Remarks 4.4 (paths with an occupation density, and the "
        "Brownian counterexample) and 4.5 (dimension one)."
    ),
    "Section5": (
        "Paper §5 (v3 pp. 17–24) is the main body: the pathwise Itô formula "
        "in $W^2_{\\omega,\\pi}$ with the trace of the weak Hessian (Theorem 5.1, "
        "eqs. (9)–(15)); mesh summability (16); convergence of weighted "
        "occupation measures along Brownian paths (Theorem 5.2, eqs. (17)–(20), "
        "formalized twice: a novel proof and the original authors' proof); the "
        "Sobolev trace along Brownian paths (Corollary 5.3); the relation with "
        "the Föllmer–Protter formula (Proposition 5.4); convergence of pathwise "
        "Riemann sums under Assumption 1 (Proposition 5.5) and Remark 5.6. The "
        "$L^2$ Itô-integral infrastructure inherited from v2 is also here."
    ),
    "Appendix": (
        "Appendices A–C of v3 (pp. 24–29): Brownian potentials and Gaussian "
        "estimates (eqs. (31)–(35), Lemmas A.1 and A.2), the proof of "
        "Theorem 5.2 (eqs. (36)–(41)), and endpoint estimates for Brownian "
        "paths (Lemma C.1). Appendix B is formalized along two routes: the "
        "novel proof (truncation, $L^2$ orthogonality and Borel–Cantelli) and "
        "the original authors' proof (martingale $L^r$ moments and Doob's "
        "$L^r$ inequality)."
    ),
    "Stochastic": (
        "Stochastic-integration infrastructure that v3 needs and that neither "
        "Mathlib nor the vendored libraries provide: Brownian increments and "
        "their law, the elementary and $L^2$ Itô calculus, Doob's weak-type and "
        "$L^r$ maximal inequalities, a Lenglart-type energy bound, the general "
        "local Itô integral of Proposition 5.4 with its locality and limit "
        "theorems, and the von Bahr–Esseen moment inequality used by the "
        "original authors' proof of Theorem 5.2. The paper invokes these as "
        "standard facts."
    ),
}

MODULE_TITLES = {
    "Basic/Rd": "Euclidean space $\\mathbb R^d$",
    "Basic/Partition": "Partitions of $[0,T]$",
    "Basic/IsCubeOrBall": "Cubes and balls",
    "Basic/ContDiffBounded": "Bounded $C^k$ functions",
    "Basic/SmoothHessian": "The classical Hessian",
    "Basic/WeakLpTendsto": "Weak and weak-$*$ $L^r$ convergence",
    "Sobolev/IsWeakDerivative": "Weak derivatives",
    "Sobolev/WeakDerivativeBasic": "Basic facts about weak derivatives",
    "Sobolev/IsWeakGradient": "The weak gradient",
    "Sobolev/IsWeakHessian": "The weak Hessian",
    "Sobolev/WeakLaplacian": "The weak Laplacian",
    "Sobolev/MemW": "The Sobolev space $W^{k,p}$",
    "Sobolev/IsLebesguePoint": "Lebesgue points",
    "Sobolev/PreciseRepresentative": "The precise representative (eq. (3))",
    "Sobolev/LocalMaximalFunction": "The truncated maximal function $M_R$",
    "Sobolev/HardyLittlewood": "The Hardy–Littlewood maximal inequality",
    "Sobolev/StandardMollification": "Standard mollifications $F_m=\\eta_m*F$",
    "Sobolev/WeakDerivReal": "Weak derivatives on the line",
    "Sobolev/DimOne": "Dimension one: $\\mathbb R^1\\cong\\mathbb R$",
    "Sobolev/Theorem21": "Theorem 2.1",
    "Sobolev/Theorem21First": "Theorem 2.1, first estimate: proof steps",
    "Sobolev/Theorem21Second": "Theorem 2.1, second estimate: proof steps",
    "Sobolev/Lemma22": "Lemma 2.2",
    "Sobolev/Theorem23": "Theorem 2.3",
    "Sobolev/Theorem23Steps": "Theorem 2.3: proof steps",
    "Bessel/BesselKernel": "The Bessel kernel (Definition 2.4)",
    "Bessel/BesselSpace": "Bessel potential spaces (Definition 2.5)",
    "Bessel/NonnegPotential": "The potential $g_\\alpha\\star h$ (Definition 2.7)",
    "Bessel/NonnegPotentialBasic": "Basic facts about nonnegative potentials",
    "Bessel/Young": "Young's inequality for Bessel potentials",
    "Bessel/BesselCapacity": "Bessel capacity (Definition 2.7)",
    "Bessel/CanonicalWienerSpace": "Canonical Wiener space",
    "Bessel/WienerLawExists": "Existence of the Wiener law $\\mathbb P_x$",
    "Bessel/IsBrownianPolar": "Polar sets (Definition 2.8)",
    "Bessel/Capacitability": "Choquet capacitability of $B_{1,2}$",
    "Bessel/FiniteEnergy": "Finite-energy measures on compact sets",
    "Bessel/SecondMoment": "Second-moment hitting bound",
    "Bessel/HittingSteps": "Hitting probabilities and excessive functions",
    "Bessel/Theorem26": "Theorem 2.6",
    "Bessel/Theorem26Steps": "Theorem 2.6: proof steps",
    "Bessel/Theorem29": "Theorem 2.9",
    "Bessel/Theorem29Steps": "Theorem 2.9: proof steps",
    "Smooth/DiscreteQuadraticVariation": "Discrete quadratic variation (eq. (5))",
    "Smooth/HasScalarQuadraticVariation": "Scalar quadratic variation along $\\pi$",
    "Smooth/HasQuadraticVariation": "Matrix quadratic variation",
    "Smooth/PathOscillation": "Vanishing path oscillation (eq. (6))",
    "Smooth/FollmerIntegral": "The Föllmer integral",
    "Smooth/PathwiseCovariation": "Pathwise covariation",
    "Smooth/FollmerItoFormula": "Föllmer's $C^2$ Itô formula",
    "Smooth/Proposition31": "Proposition 3.1",
    "Smooth/Corollary32": "Corollary 3.2",
    "Occupation/OccupationConstant": "The dimensional constant $c_d$ (eq. (7))",
    "Occupation/IncrementBall": "Increment balls $Q_i^n$",
    "Occupation/DiscreteOccupationDensity": "Discrete occupation densities (eq. (7))",
    "Occupation/WeightedOccupationMeasure": "The weighted occupation measure",
    "Occupation/Lemma42": "Lemma 4.2",
    "Occupation/OccupationSeminorm": "The seminorm $\\|\\cdot\\|_{W^0_{\\omega,\\pi}}$",
    "Occupation/ApproximatingSequence": "Approximating sequences (eq. (8))",
    "Occupation/PathwiseSobolevSpace": "The pathwise Sobolev space (Definition 4.3)",
    "Occupation/Remark44": "Remark 4.4",
    "Occupation/DiscreteLocalTime": "Discrete local times of [DOS18]",
    "Occupation/Remark45": "Remark 4.5",
    "Main/Definition43Subspace": "Definition 4.3: $W^2_{\\omega,\\pi}$ is a vector subspace",
    "Main/WeakCovariation": "Weak pathwise covariation (eq. (12))",
    "Main/WeakPathwiseIntegral": "The weak pathwise integral (eq. (11))",
    "Main/SmoothItoAt": "The smooth Itô formula at a time $t$",
    "Main/Theorem51CovariationBound": "Theorem 5.1: covariation bound for $C^2_b$ functions",
    "Main/Theorem51Trace": "Theorem 5.1: the trace of the weak Hessian",
    "Main/Theorem51Steps": "Theorem 5.1: proof steps",
    "Main/Theorem51": "Theorem 5.1",
    "Main/MeshSummability": "Mesh summability (eq. (16))",
    "Main/Theorem52": "Theorem 5.2: the novel proof",
    "Main/Theorem52Original": "Theorem 5.2: the original authors' proof",
    "Main/Corollary53Mollify": "Corollary 5.3: mollification",
    "Main/Corollary53Steps": "Corollary 5.3: proof steps",
    "Main/Corollary53": "Corollary 5.3",
    "Main/IsItoIntegral": "The Itô integral",
    "Main/IsL2ItoIntegral": "The $L^2$ Itô integral",
    "Main/IsProgressive": "Progressively measurable integrands",
    "Main/ItoL2Theory": "Martingale and BDG theory for the $L^2$ integral",
    "Main/ItoRiemannSum": "Itô Riemann sums",
    "Main/PartitionEta": "The left grid point $\\eta_n$",
    "Main/DoobL2": "Doob's $L^2$ maximal inequality",
    "Main/Proposition54Steps": "Proposition 5.4: the pathwise part",
    "Main/Proposition54Stochastic": "Proposition 5.4: the stochastic part",
    "Main/Proposition54": "Proposition 5.4",
    "Main/BalancedPartitions": "Assumption 1 (balanced partitions, eq. (27))",
    "Main/SuccessiveRatioBound": "The step-ratio constant $M_2$",
    "Main/Proposition55Steps": "Proposition 5.5: endpoint control",
    "Main/Proposition55Covariation": "Proposition 5.5: covariation and left Riemann sums",
    "Main/Proposition55": "Proposition 5.5",
    "Main/Remark56": "Remark 5.6",
    "Appendix/HeatKernel": "The heat kernel and the bound (31)",
    "Appendix/PotentialProfile": "The profile $\\nu$ (eq. (32))",
    "Appendix/LemmaA1": "Lemma A.1",
    "Appendix/LemmaA1Steps": "Lemma A.1: proof steps",
    "Appendix/LemmaA2": "Lemma A.2 (the Gaussian majorant (34))",
    "Appendix/SemigroupMaximal": "The semigroup–maximal estimate (35)",
    "Appendix/BrownianQuadraticVariation": "Brownian quadratic variation under summable meshes",
    "Appendix/AppendixBGaussian": "Gaussian increments and independence of the past",
    "Appendix/AppendixBMoments": "One-step moment bounds (eq. (36))",
    "Appendix/AppendixBSums": "Summed moment bounds (eqs. (37)–(38))",
    "Appendix/AppendixBFluctuation": "Novel proof: the fluctuation step (in place of (39)–(40))",
    "Appendix/AppendixBTimeFluct": "Novel proof: fluctuation of time integrals",
    "Appendix/AppendixBDomination": "Novel proof: time integrals along the partition",
    "Appendix/AppendixBEq41": "Novel proof: the domination (41)",
    "Appendix/AppendixBEq41Rewards": "The domination (41) for the three interval rewards",
    "Appendix/AppendixBSmooth": "Weighted right-endpoint sums for continuous integrands",
    "Appendix/AppendixBSmoothSums": "The three sums for a continuous integrand",
    "Appendix/AppendixBDensity": "The density step",
    "Appendix/AppendixBLr": "The three convergences for $h\\in L^r$",
    "Appendix/AppendixBLocal": "Localization to $L^p_{\\mathrm{loc}}$ and eq. (18)",
    "Appendix/AppendixBOriginal": "Original authors' proof: eqs. (39)–(41)",
    "Appendix/LemmaC1": "Lemma C.1 (endpoint estimates)",
    "Stochastic/BrownianLaw": "The law of Brownian increments and path facts",
    "Stochastic/BrownianIncrements": "Brownian increments and elementary Itô calculus",
    "Stochastic/ItoRiemannSums": "Itô Riemann sums and $L^2$ Itô integrals",
    "Stochastic/ItoIncrement": "Increments of the $L^2$ Itô integral",
    "Stochastic/ItoLocality": "Locality of the Itô integral along an adapted clock",
    "Stochastic/ItoMaximal": "Maximal inequalities and an energy bound for the Itô integral",
    "Stochastic/IsGeneralLocalItoIntegral": "The general local Itô integral",
    "Stochastic/GeneralLocalIto": "The general local Itô integral: existence and locality",
    "Stochastic/ItoLimit": "Limits of $L^2$ Itô integrals",
    "Stochastic/DoobLr": "Doob's $L^r$ maximal inequality",
    "Stochastic/VonBahrEsseen": "The martingale moment inequality (39)",
}


NOVEL_EASIER = (
    "Why the novel route is easier to formalize: Mathlib has Chebyshev's "
    "inequality, the Borel–Cantelli lemma, Tonelli's theorem and the second "
    "moments of independent Gaussian increments, but no discrete "
    "Burkholder–Davis–Gundy or von Bahr–Esseen inequality in $L^r$, "
    "$1<r\\le2$, and no Doob $L^r$ inequality. Truncating each interval reward "
    "at level $1$ (and the maximal function at level $|\\pi_n|^{-1}$) turns the "
    "$L^r$ martingale estimate into an $L^2$ orthogonality computation for "
    "bounded variables plus a first-moment bound for the large part, and the "
    "conditional expectations $\\mathbb E_x[\\,\\cdot\\,|\\mathcal F_{t_i}]$ are never "
    "formed: they are replaced by explicit integrals against the Gaussian "
    "density $p_{\\Delta t_i}(u)\\,du$."
)

ALIGNMENT = {
    "Sobolev/Theorem21": (
        "Agrees with v3. The v2 text printed a second estimate without the "
        "term $\\operatorname{diam}(Q)\\,I^1_Q(|\\nabla^2 f|)(x)$ and without the "
        "Lebesgue-point hypotheses; that inequality is false for $d\\ge2$. The "
        "formalization identified this, and v3 now states the estimate as "
        "[BH93, Thm. 2] with $m=2$ and with $x,y$ Lebesgue points of $f$ and "
        "$x$ a Lebesgue point of $\\nabla f$, which is what is proved here. "
        "$Q$ ranges over cubes and balls, closed or open."
    ),
    "Sobolev/Theorem21Second": (
        "Proves the v3 second estimate of Theorem 2.1 ([BH93, Thm. 2], $m=2$, "
        "with the diameter term)."
    ),
    "Sobolev/HardyLittlewood": (
        "The uncentred maximal theorem is imported from the Carleson project, "
        "not from Mathlib at our pin. A short bridge relates Carleson's maximal "
        "function (all balls containing $x$) to the paper's centred $M_R$ and "
        "$M$ and gives the $L^p$ bounds used in Theorem 5.2, Corollary 5.3, "
        "Proposition 5.5 and Lemma C.1."
    ),
    "Sobolev/DimOne": (
        "Relocated: formerly part of the v2 Remark 5.4 (dimension one) files, "
        "which v3 removes. Only the transfer lemmas used by Remark 4.5 are kept."
    ),
    "Sobolev/WeakDerivReal": (
        "Route note for Remark 4.5: the paper takes as standard that "
        "$F\\in W^{2,1}(\\mathbb R)$ has an absolutely continuous derivative. "
        "This is derived here from scratch: du Bois-Reymond's lemma and "
        "Mathlib's integration by parts for absolutely continuous functions give "
        "$f=c+\\int_0^x g$ a.e. when $g$ is the weak derivative of $f$."
    ),
    "Bessel/BesselCapacity": (
        "The paper cites “[AM71]” for the comparison of exceptional classes that "
        "would include $p=1$; Adams–Meyers–Ziemer (1973) treat only $p>1$. The "
        "comparison $B_{1,2}(A)\\le Q\\cdot B_{2,1}(A)$ is proved from [AM73] at "
        "$p=2$ together with Meyers (1970) and Fubini duality. Statement "
        "unchanged; reference changed."
    ),
    "Bessel/IsBrownianPolar": (
        "v3 attributes Definition 2.8 to [Fuk93] and now justifies “polar iff "
        "$(1,2)$-polar” for Borel sets through the Dirichlet-form capacity of "
        "[FOT11, Thm. 4.2.1] and the dual characterisation of Bessel capacity "
        "[AH96, §§2.5–2.6] (v2 cited only [Fuk93, p. 25], which does not contain "
        "it). The formalization proves the equivalence for arbitrary "
        "$E\\subset\\mathbb R^d$ by its own route (`iff_isNull`): a Borel "
        "hull, Choquet capacitability, a finite-energy equilibrium measure and a "
        "second-moment hitting bound, with the fixed horizon $T$."
    ),
    "Bessel/FiniteEnergy": (
        "The paper gives no proof of this step. Adams–Hedberg use minimax; "
        "we use Meyers' equilibrium measures on shrinking compact "
        "neighbourhoods. Route divergence only."
    ),
    "Bessel/SecondMoment": (
        "Adapted from Mörters–Peres Theorem 8.23, which is stated for "
        "transient Brownian motion, $d\\ge 2$, and Martin capacity, and "
        "excludes a fixed horizon. We need a fixed horizon $T$, every dimension "
        "$d$, and Bessel capacity $B_{1,2}$. The skeleton is kept; the kernel "
        "bounds are replaced."
    ),
    "Occupation/OccupationSeminorm": (
        "The triangle inequality `add_le` assumes a.e.-strong measurability "
        "of the integrands (without it Lean's lower integral is merely "
        "superadditive); v3 states the seminorm for measurable functions, so "
        "this is the paper's standing assumption. The helper estimates numbered "
        "(10) and (11) in v2 assume continuity of $\\omega$ on $[0,T]$."
    ),
    "Occupation/Remark44": (
        "Formalized for $r\\in(1,\\infty]$, with weak-$*$ convergence at "
        "$r=\\infty$. The v3 last paragraph (Brownian paths under "
        "$\\sum_n|\\pi_n|<\\infty$ have a Lebesgue-null range, so no weak $L^r$ limit "
        "density exists) is formalized in full. Route note: the paper says in "
        "one line that singletons are polar for $d\\ge2$; here $B_{1,2}(\\{x\\})=0$ "
        "is proved directly with the truncated-kernel test functions "
        "$\\min(g_1,n)\\mathbf 1_{\\text{ball}}/a_n$, $a_n=\\|\\cdot\\|_2^2\\to\\infty$ "
        "(since $|z|^{2-2d}$ is not integrable at $0$ for $d\\ge2$), followed by "
        "the polar$\\iff(1,2)$-polar equivalence; Lebesgue-nullity of the range "
        "uses Fubini on the closed set $\\{(w,y):y\\in w([0,T])\\}$."
    ),
    "Occupation/Remark45": (
        "Two readings are made explicit: $F$ is its continuous representative, "
        "and “whenever both pathwise constructions apply” is the hypothesis "
        "that the Davis–Obłój–Siorpaes formula holds with the same pathwise "
        "integral. Route note for the v3 left-sum statement: absolute continuity "
        "of $F'$ is derived from scratch (see `Sobolev/WeakDerivReal.lean`); the "
        "straddling increment is bounded by $\\operatorname{osc}(\\omega,\\pi_n)"
        "\\int_{-R}^R|F''|$, so no uniform-continuity argument is needed."
    ),
    "Basic/Partition": (
        "Section 3 defines the mesh as a supremum that omits the first interval, "
        "while Assumption 1 uses $\\max_i$. We use $\\max_i$ throughout. "
        "Sequences of partitions are indexed by $\\mathbb N$ and conditions are "
        "imposed for $n\\ge1$."
    ),
    "Main/Definition43Subspace": (
        "Placed in `Main/` rather than next to Definition 4.3 because it imports "
        "Theorem 5.1 (merging it into `Occupation/PathwiseSobolevSpace.lean` "
        "would create an import cycle)."
    ),
    "Main/Theorem51CovariationBound": (
        "Route difference. The v3 proof of Theorem 5.1 bounds the total "
        "variation of $[\\nabla F_m(\\omega),\\omega]_\\pi$ minus the trace "
        "covariation via Proposition 3.1 and $|A_\\omega|\\le1$. The Lean proof "
        "uses this file's bound: for $H\\in C^2_b\\cap W^{2,1}$ the covariation of "
        "$\\nabla H(\\omega)$ with $\\omega$ is at most the seminorm of $\\nabla^2H$, "
        "proved from uniform continuity of $\\nabla^2H$ and "
        "$\\int\\mathcal L^{n,i}_\\omega=|b-a|^2$ (constant $1$). In v2 this bound "
        "was eq. (18), derived there from the incorrect form of Theorem 2.1."
    ),
    "Main/MeshSummability": (
        "Eq. (16) with $r=\\min(p,2)$, as `MeshSummable π (min p 2)`, imposed for "
        "$n\\ge1$; it implies $\\sum_n|\\pi_n|<\\infty$ (`summable_mesh`). v3 replaces "
        "the v2 Assumption 2 (geometric mesh decay) by this condition."
    ),
    "Main/Theorem52": (
        "This is the **novel proof**, developed for this formalization; it "
        "verifies the v3 statement of Theorem 5.2, not the authors' argument "
        "(which is verified separately by `theorem_5_2_original`). Readings: a "
        "finite-valued $h\\in L^p_{\\rm loc}$ is a Borel function "
        "$h:\\mathbb R^d\\to\\mathbb R$ whose truncations to every closed ball lie in "
        "$L^p$; $d\\ge1$ is explicit; “$<\\infty$” in (18) is the integrability "
        "conjunct; uniformity in $t$ is uniform convergence on $[0,T]$. Route: "
        "eq. (36) one-step bounds; eqs. (37)–(38) summed; eqs. (39)–(40) replaced "
        "by truncation at level $1$, exact $L^2$ orthogonality and "
        "Tonelli/Borel–Cantelli; the martingale step before (41) replaced by "
        "truncation of $Mh$ at $K_n=|\\pi_n|^{-1}$; density step with continuous "
        "compactly supported $h_j$ and $\\sum_j\\int|h-h_j|^r<\\infty$ (paper: "
        "$C^\\infty_c$, $\\sum_j\\|h-h_j\\|_r<\\infty$, $G=\\sum_jM|h-h_j|$); uniformity "
        "in $t$ by Pólya's theorem on monotone functions (paper: step-function "
        "approximation); localization by boundedness of the path; (18) read off "
        "(17) at $t=T$ for $|h|$. " + NOVEL_EASIER
    ),
    "Main/Theorem52Original": (
        "This is the **original authors' proof**: it follows v3 Appendix B "
        "step by step and so verifies the authors' argument, while the novel "
        "proof verifies the statement independently. The statement is "
        "definitionally identical to `theorem_5_2` (checked by `rfl`), and the "
        "proof uses none of the novel proof's truncation lemmas. Differences "
        "from the paper's text: eq. (39) is proved with the von Bahr–Esseen "
        "inequality ($\\mathbb E|\\sum D_i|^r\\le2\\sum\\mathbb E|D_i|^r$) plus Doob's "
        "$L^r$ inequality, constant $2(r/(r-1))^r$, where the paper uses the "
        "discrete BDG inequality and $(\\sum D_i^2)^{r/2}\\le\\sum|D_i|^r$ (Mathlib has "
        "neither; von Bahr–Esseen is shorter); “by conditional Jensen” is "
        "realised as $\\|X-\\mathbb E[X|\\mathcal G]\\|_r\\le2\\|X\\|_r$; and the final "
        "density/localization step is shared with the novel proof "
        "(continuous compactly supported $h_j$, Pólya for uniformity in $t$)."
    ),
    "Main/Corollary53": (
        "Readings: $\\eta$ is any standard mollifier (smooth, nonnegative, "
        "supported in the unit ball, integral one), which is stronger than one "
        "fixed bump; “any finite-valued Borel representative” in eq. (21) is "
        "read for each fixed strongly measurable weak Hessian $H$, almost surely "
        "on $A_x$, as in the paper's proof; eq. (8) on $A_x$ holds simultaneously "
        "for all versions because the seminorm ignores null sets; "
        "$\\mathcal T_{B,\\pi}(\\nabla^2F)=\\nabla^2F$ is stated as $L^1(\\mu_B^T)$ "
        "convergence of $\\nabla^2F_m$ to $H$."
    ),
    "Main/Proposition54": (
        "Readings: the paper's “stochastic Itô integral” of a merely a.s. "
        "square-integrable integrand is the general local Itô integral "
        "(localized at $\\sigma_n=\\inf\\{t:\\int_0^t|\\theta|^2>n\\}$); one polar set $E$ "
        "serves every Borel representative of $\\nabla F$ and $\\Delta F$; $F$ is "
        "evaluated through its precise representative; the pathwise integral and "
        "covariation are Theorem 5.1's limits along the standard mollifications. "
        "Route differences: no Brownian martingale representation theorem and no "
        "conditional expectation $J(t)=\\mathbb E[Y|\\mathcal F_t]$ — the limit of "
        "the $J_m=\\int\\nabla F_m(B)\\,dB$ is constructed directly as a general "
        "local integral of $\\nabla F(B)$ (Doob weak-$L^1$ bound, an energy bound "
        "from discrete stopping, Fatou in probability); $L^1$ convergence of "
        "$J_m(T)$ by dominated convergence with the bounded transition density "
        "and the Hardy–Littlewood bound, proved as a Cauchy property without "
        "forming the paper's $Y$; a.s. uniformly convergent subsequence by "
        "explicit Borel–Cantelli."
    ),
    "Main/Proposition54Stochastic": (
        "See the route notes under Proposition 5.4: the $J_m$ are shown to have "
        "$L^1$-Cauchy terminal values and integrands converging "
        "$ds\\otimes d\\mathbb P$-a.e., and the abstract limit theorem of "
        "`Stochastic/ItoLimit.lean` replaces martingale representation."
    ),
    "Main/Proposition55": (
        "Readings: a finite-valued Borel representative of $\\nabla F$ is a "
        "measurable $G$ with $G$ a weak gradient (measurability made explicit); "
        "“agreeing with its precise representative at Lebesgue points” is "
        "required at points where every coordinate of $G$ is a Lebesgue point; "
        "the polar set may depend on $G$ and $H$ (the paper chooses the "
        "representative first); independence of the representative is the "
        "separate theorem `independent_of_representative`. Route differences: "
        "eq. (28) by a trapezoid decomposition "
        "$S_n=F(B(t))-F(x)-(\\text{straddle})-\\tfrac12C_n-\\sum E_i$, "
        "$E_i=F(b_{i+1})-F(b_i)-\\tfrac12\\langle\\nabla F(b_i)+\\nabla F(b_{i+1}),\\Delta_iB\\rangle$, "
        "instead of $R_n(F,\\cdot)\\to\\tfrac12\\int\\Delta F(B)$: the smooth trapezoid "
        "errors vanish by uniform continuity of $\\nabla^2F_m$ and bounded quadratic "
        "variation, the first error by continuity of $F(B(\\cdot))$, and the others "
        "by the remainders of eq. (30); the paper's $\\tau_n(t)$ is replaced by a "
        "straddling-interval split; smooth sums converge uniformly by Pólya "
        "rather than step functions."
    ),
    "Main/Proposition55Steps": (
        "First interval: both Taylor remainders are bounded with the $I_Q$ form "
        "of Theorem 2.1 on the ball with endpoints $x,b_1^n$ together with "
        "Lemma 2.2 at $b_1^n$ and Lemma A.1 at $x$, as in v3; the deterministic "
        "subsequence replaces $G=\\sum_mg_m$."
    ),
    "Main/Remark56": (
        "Proposition 5.5 is proved under $M_2<\\infty$ (Assumption 1 implies "
        "$M_2<\\infty$), so Remark 5.6 is a theorem here; the continuity "
        "hypothesis carried by earlier drafts of the covariation statement is "
        "discharged by Proposition 5.4."
    ),
    "Appendix/LemmaA2": (
        "Stated with lower Lebesgue integrals and the density $p_\\tau$ of "
        "$N(0,\\tau I_d)$. Route: the paper scales to $\\tau=1$; the Lean proof "
        "bounds $|u|^{2b}p_\\tau(u)$ on the support of $L_{0,u}(z)$ directly and "
        "uses lower bounds of $\\int_0^{16\\tau}p_s(z)\\,ds$ on two time windows."
    ),
    "Appendix/AppendixBSums": (
        "Route: the paper substitutes $s=cu$ and compares $p_{t_i+cu}$ with "
        "$p_{c(t_i+u)}$; the Lean proof compares $p_{t_i+s}$ with $p_{16t_i+s}$ "
        "and uses disjointness of the intervals $(16t_i,16t_{i+1}]$."
    ),
    "Appendix/AppendixBFluctuation": (
        "Novel proof only. Replaces eqs. (39)–(40): with $Y^1=\\min(Y,1)$ the "
        "centred truncated rewards are orthogonal in $L^2$, "
        "$\\mathbb E D_i^2\\le\\mathbb EY_i^r$ and $\\mathbb E\\sum(Y_i-Y_i^1)\\le\\sum\\mathbb EY_i^r$, "
        "so the error is summable by eq. (16) and vanishes a.s. by Tonelli and "
        "Borel–Cantelli."
    ),
    "Appendix/AppendixBDomination": (
        "Novel proof only. The paper's $k_i=\\mathbb E_x[V_i|\\mathcal F_{t_i}]$ "
        "is replaced by the explicit kernel integral, and the martingale step for "
        "$V_i(Mh)$ by truncation at $K_n=|\\pi_n|^{-1}$ ($L^2$ for the bounded part, "
        "a first-moment bound for the rest)."
    ),
    "Appendix/AppendixBDensity": (
        "Shared by both proofs. Approximants $h_j$ are continuous with compact "
        "support (Mathlib's density of $C_c$ in $L^r$) instead of $C^\\infty_c$; "
        "$G=\\sum_jM|h-h_j|$ is replaced by $F=\\sum_j(M|h-h_j|)^r$ with Lemma A.1, so "
        "no Minkowski inequality for series is needed and “Brownian motion spends "
        "zero time in null sets” is not used."
    ),
    "Appendix/AppendixBSmoothSums": (
        "Uniformity in $t$ by Pólya's theorem (monotone partial sums of $h^\\pm$) "
        "instead of the paper's step-function approximation; only continuity of "
        "$h$ is used."
    ),
    "Appendix/AppendixBOriginal": (
        "Original authors' proof. Genuine conditional expectations (Mathlib "
        "`condExp`) along the partition filtration; $\\mathbb E_x[Y_i|\\mathcal F_{t_i}]$ "
        "is identified with the explicit Gaussian integral via the Markov "
        "property; eq. (40) is stated for a general interval reward; indices "
        "beyond $m(n)$ are padded with $0$."
    ),
    "Appendix/LemmaC1": (
        "Readings: the limsup in $\\mathbb R$ is stated together with eventual "
        "boundedness; $M_2$ is a supremum over $n\\ge1$; “finite-valued” means "
        "$g:\\mathbb R^d\\to\\mathbb R$; $d\\ge1$ is explicit. Route: right endpoints "
        "from eq. (20); left endpoints through the novel truncation and "
        "$L^2$-orthogonality step instead of the martingale inequality (39)–(40)."
    ),
    "Stochastic/ItoLocality": (
        "Route note: locality and consistency of stopped integrals are proved by "
        "a discrete dyadic stopping argument with the conditional isometry, "
        "instead of optional stopping for continuous martingales."
    ),
    "Stochastic/ItoMaximal": (
        "Route note: Lenglart's inequality is replaced by the energy bound "
        "$\\mathbb E[\\mathbf 1_{\\sup|I|\\le\\varepsilon}\\int_0^T|H|^2]\\le\\varepsilon^2$ "
        "together with Doob's weak-$L^1$ inequality."
    ),
    "Stochastic/VonBahrEsseen": (
        "The paper proves eq. (39) by the discrete BDG inequality; we use the "
        "von Bahr–Esseen inequality, whose proof is an elementary pointwise "
        "inequality plus conditional centring."
    ),
    "Stochastic/BrownianIncrements": (
        "Relocated from the v2 Proposition 5.3 files (step labels A–E of the v2 "
        "proof)."
    ),
    "Stochastic/ItoRiemannSums": (
        "Relocated from the v2 Proposition 5.3 files; v3 Proposition 5.4 uses "
        "the Riemann-sum/BDG part to identify the pathwise integral of the "
        "smooth approximants with $J_m$."
    ),
}


def _box(page, ref, text):
    return {"page": page, "ref": ref, "text": text}


PAPER_BOXES: dict[str, list[dict]] = {
    "Appendix/AppendixBDensity": [
        _box(27, r"""Appendix B, the density step (AppendixB.tex)""",
             r"""For general $h\in L^r$, choose $h_j$ with $\sum_j\|h-h_j\|_{L^r}<\infty$; by (41) and Lemma A.1 applied to $G=\sum_jM|h-h_j|$, the time integrals of $M|h-h_j|$ and $|h-h_j|$ along $B$ tend to zero, which transfers the convergence from $h_j$ to $h$."""),
    ],
    "Appendix/AppendixBEq41": [
        _box(27, r"""eq. (41) (AppendixB.tex)""",
             r"""Almost surely, $\limsup_n\sum_iY_i(h)\le C\int_0^TMh(B(s))\,ds$."""),
    ],
    "Appendix/AppendixBFluctuation": [
        _box(27, r"""eqs. (39)–(40) (AppendixB.tex), replaced in the novel proof""",
             r"""The paper bounds the martingale differences $D_i=Y_i-\mathbb E_x[Y_i|\mathcal F_{t_i}]$ by a discrete martingale moment inequality, $\mathbb E\max_k|\sum_{i<k}D_i|^r\le C\sum_i\mathbb E|D_i|^r$ (39), and deduces that the fluctuations vanish a.s. (40)."""),
    ],
    "Appendix/AppendixBLocal": [
        _box(28, r"""Appendix B, localization (AppendixB.tex)""",
             r"""For $h\in L^p_{\rm loc}$, apply the $L^r$ case to $h\mathbf 1_{B(0,R)}$; the path stays in a bounded set, and (18) follows from (17)."""),
    ],
    "Appendix/AppendixBMoments": [
        _box(26, r"""eq. (36) (AppendixB.tex)""",
             r"""For the three interval rewards $Y_i(h)=\int hL^{n,i}_B$, $\Delta t_ih(b_{i+1})$ or $|\Delta_iB|^2h(b_{i+1})$ and $1\le a\le2$, the conditional moment $\mathbb E_x[Y_i^a|\mathcal F_{t_i}]$ is bounded by $C\Delta t_i^{a-1}\int_0^{c\Delta t_i}P_s(h^a)(b_i)\,ds$ (by Lemma A.2 for the first reward)."""),
    ],
    "Appendix/AppendixBOriginal": [
        _box(27, r"""eqs. (39)–(41) (AppendixB.tex)""",
             r"""With $D_i=Y_i-\mathbb E_x[Y_i|\mathcal F_{t_i}]$, the discrete BDG inequality and conditional Jensen give (39); by (37)–(38) and (16), Borel–Cantelli gives (40); the conditional means are dominated by the time integrals of $Mh$ along the path, giving (41)."""),
    ],
    "Appendix/AppendixBSmoothSums": [
        _box(27, r"""Appendix B, the continuous case (AppendixB.tex)""",
             r"""For each $h_j$, convergence of the three partial sums, uniformly in $t$, follows from the quadratic variation identity and uniform continuity of $h_j$ on compact sets."""),
    ],
    "Appendix/AppendixBSums": [
        _box(26, r"""eqs. (37)–(38) (AppendixB.tex)""",
             r"""Taking expectations and summing over the partition, $\sum_i\mathbb E_xY_i^a\le C|\pi_n|^{a-1}\int_0^{cT}P_s(h^a)(x)\,ds$, finite off a polar set by Lemma A.1."""),
    ],
    "Appendix/BrownianQuadraticVariation": [
        _box(26, r"""Appendix B, first paragraph (AppendixB.tex ll. 2–6)""",
             r"""Under $\sum_n|\pi_n|<\infty$, $[B]_\pi(t)=tI_d$ a.s. under every $\mathbb P_x$: the centred products of increments are independent with total variance $\le C_dT|\pi_n|$; Doob's $L^2$ inequality and Borel–Cantelli give uniform convergence."""),
    ],
    "Appendix/HeatKernel": [
        _box(24, r"""Appendix A, eq. (31) (AppendixA.tex ll. 2–14)""",
             r"""With $p_s(z)=(2\pi s)^{-d/2}e^{-|z|^2/2s}$, for every $U>0$, $\int_0^Up_s(z)\,ds\le C_{d,U}\nu(|z|)$ for $z\ne0$, by integration of the Gaussian density."""),
    ],
    "Appendix/LemmaA1": [
        _box(24, r"""Lemma A.1 (AppendixA.tex ll. 16–25)""",
             r"""For every $h\in L^1(\mathbb R^d)$ there is a polar set $E$ with $\int|h(z)|\nu(|z-x|)\,dz<\infty$ for $x\notin E$; consequently $\int_0^UP_s|h|(x)\,ds<\infty$ for $x\notin E$ (33). Proof: $\nu\le C_d(1+g_2)$, $\{g_2*|h|=\infty\}$ has zero $(2,1)$-capacity, hence zero $(1,2)$-capacity by [AM71, Thm. 1]."""),
    ],
    "Appendix/LemmaA2": [
        _box(25, r"""Lemma A.2 (AppendixA.tex ll. 35–41)""",
             r"""If $R_\tau\sim N(0,\tau I_d)$ and $1\le a\le2$, there is $C=C(a,d)$ such that for every $c\ge16$ and a.e. $z$, $\mathbb E[|R_\tau|^{2(a-1)}L_{0,R_\tau}(z)]\le C\tau^{a-1}\int_0^{c\tau}p_s(z)\,ds$ (34)."""),
    ],
    "Appendix/LemmaC1": [
        _box(28, r"""Lemma C.1 (AppendixC.tex ll. 3–13)""",
             r"""Let $1<p<\infty$, let $\pi$ satisfy (16) and $M_2<\infty$. For each nonnegative finite-valued Borel $g\in L^p$ there is a polar set outside which, a.s., $\limsup_n\sum_{i\ge1}|\Delta_iB|^2(g(b_i)+g(b_{i+1}))\le d(1+M_2)\int_0^Tg(B(s))\,ds$ (42)."""),
    ],
    "Appendix/PotentialProfile": [
        _box(24, r"""eq. (32) (AppendixA.tex ll. 7–13)""",
             r"""$\nu(r)=1$ for $d=1$, $1+\log^+(1/r)$ for $d=2$, $r^{2-d}$ for $d\ge3$."""),
    ],
    "Appendix/SemigroupMaximal": [
        _box(25, r"""eq. (35), Appendix A""",
             r"""For $h\ge0$, $c\ge1$ and $u>0$, $P_{cu}h(x)\le C_{c,d}P_u(Mh)(x)$."""),
    ],
    "Basic/ContDiffBounded": [
        _box(9, r"""Section 3, $C^k_b$""",
             r"""The $C^2$ change-of-variable formula is stated for functions that are twice continuously differentiable with bounded derivatives, written $C^2_b$ in the paper."""),
    ],
    "Basic/IsCubeOrBall": [
        _box(6, r"""Section 2.1, cubes or balls $Q$""",
             r"""The pointwise inequalities of §2.1 are stated for a set $Q$ that is either a cube or a ball in $\mathbb R^d$, containing the two points under comparison. Both open and closed, Euclidean balls and axis-parallel cubes are included."""),
    ],
    "Basic/Partition": [
        _box(9, r"""Section 3, partitions and mesh (itosobolev.tex l. 303 ff.)""",
             r"""A partition of $[0,T]$ is a finite set $\pi=\{0=t_0<t_1<\cdots<t_m=T\}$. The mesh $|\pi|$ is the length of the longest interval. The paper's Section 3 writes the mesh as a supremum that omits the first interval; Assumption 1 uses the maximum over all intervals, and that is the definition formalized here."""),
    ],
    "Basic/WeakLpTendsto": [
        _box(13, r"""Remarks 4.4 and 4.5, weak $L^r$ convergence""",
             r"""Remarks 4.4 and 4.5 speak of weak convergence in $L^r$, read as weak-$*$ convergence when $r=\infty$."""),
    ],
    "Bessel/BesselCapacity": [
        _box(8, r"""Definition 2.7 (itosobolev.tex ll. 265–271)""",
             r"""For $p\\in[1,\\infty]$ and $\\alpha>0$, the Bessel $(\\alpha,p)$-capacity of a set $E$ is the infimum of $\|h\|_p^p$ over nonnegative $h$ whose potential $g_\\alpha\\star h$ dominates the indicator of $E$. A set is $(\\alpha,p)$-polar when this capacity vanishes."""),
    ],
    "Bessel/BesselKernel": [
        _box(7, r"""Definition 2.4 (itosobolev.tex ll. 187–202)""",
             r"""The Bessel kernel $g_\\alpha$ on $\\mathbb R^d$ is given by Stein's subordination formula, as an integral of Gaussians against a Gamma density. It is radial, positive, and integrable, and its Fourier transform is $(1+4\\pi^2|\\xi|^2)^{-\\alpha/2}$."""),
    ],
    "Bessel/BesselSpace": [
        _box(8, r"""Definition 2.5 (itosobolev.tex ll. 242–252)""",
             r"""The Bessel potential space $L^{\\alpha,p}$ consists of functions of the form $g_\\alpha\\star f$ with $f\\in L^p$, with the convention $g_0\\star f=f$."""),
    ],
    "Bessel/CanonicalWienerSpace": [
        _box(8, r"""Section 2.2, canonical Wiener space""",
             r"""The canonical space is $\\Omega=C([0,T],\\mathbb R^d)$ with its Borel $\\sigma$-algebra, $B$ the coordinate process, and $\\mathbb P_x$ the law of $d$-dimensional Brownian motion starting at $x$."""),
    ],
    "Bessel/IsBrownianPolar": [
        _box(8, r"""Definition 2.8 and the following paragraph (itosobolev.tex ll. 275–294)""",
             r"""A set $E\subset\mathbb R^d$ is polar if $\mathbb P_x(B(t)\in E$ for some $t>0)=0$ for every $x$. For Borel sets, polarity is equivalent to vanishing capacity of the Brownian Dirichlet form [FOT11, Thm. 4.2.1], hence, by comparison of kernels and the dual characterisation of Bessel capacity [AH96], to $(1,2)$-polarity. A fixed positive horizon or the infinite horizon gives the same polar sets."""),
    ],
    "Bessel/NonnegPotential": [
        _box(8, r"""Definition 2.7, the potential $g_\alpha\star h$""",
             r"""The potential appearing in the definition of Bessel capacity is the convolution $g_\\alpha\\star h$, allowed to take the value $+\\infty$."""),
    ],
    "Bessel/Theorem26": [
        _box(8, r"""Theorem 2.6 (itosobolev.tex ll. 256–262)""",
             r"""For $k\\in\\mathbb N$ and $1<p<\\infty$, the Sobolev space $W^{k,p}$ coincides with the Bessel potential space $L^{k,p}$, with equivalent norms."""),
    ],
    "Bessel/Theorem29": [
        _box(8, r"""Theorem 2.9 (itosobolev.tex ll. 297–299)""",
             r"""A Bessel-potential form of the Hardy–Littlewood maximal inequality: the maximal function of a potential is controlled, outside a set of small capacity, by a constant times the potential of $|f|$."""),
    ],
    "Main/BalancedPartitions": [
        _box(22, r"""Assumption 1, eq. (27) (itosobolev.tex ll. 971–977)""",
             r"""$M_1:=\sup_n|\pi_n|/|\underline\pi_n|<\infty$, where $|\underline\pi_n|=\min_i\Delta t^n_i$."""),
    ],
    "Main/Corollary53": [
        _box(19, r"""Corollary 5.3 (itosobolev.tex ll. 916–931)""",
             r"""If $\pi$ satisfies (16) and $F\in W^{2,p}\cap W^{2,1}$, $1<p<\infty$, there is a polar set $E_F$ such that for $x\notin E_F$ there is an event $A_x$ of full $\mathbb P_x$-probability on which the standard mollifications $F_m=\eta_m*F$ satisfy (8), $F$ being evaluated by its precise representative; on $A_x$, $\mathcal T_{B,\pi}(\nabla^2F)=\nabla^2F$ in $L^1(\mu^T_B)$ (21), for any finite-valued Borel representative of the Hessian."""),
    ],
    "Main/Definition43Subspace": [
        _box(13, r"""after Definition 4.3 (itosobolev.tex ll. 497–515)""",
             r"""The finite-limit convention in (3) is linear, so with the triangle inequality $W^2_{\omega,\pi}$ is a vector subspace of $W^{2,1}$; the Hessian of any member has finite seminorm; and $C^2_b\cap W^{2,1}\subset W^2_{\omega,\pi}$."""),
    ],
    "Main/DoobL2": [
        _box(20, r"""Proposition 5.4 proof, Doob and BDG inequalities (FPSrecovered.tex)""",
             r"""The identification of the pathwise integral with the Itô integral uses an $L^2$ maximal inequality for the stopped martingale of stochastic integrals, in the usual way."""),
    ],
    "Main/IsItoIntegral": [
        _box(20, r"""Proposition 5.4 and its proof, the Itô integral (FPSrecovered.tex)""",
             r"""Proposition 5.3 identifies the pathwise integral with the stochastic Itô integral $\\int\\nabla F(B)\\,dB$. The paper treats this as the classical integral of a locally square-integrable integrand against $d$-dimensional Brownian motion."""),
    ],
    "Main/MeshSummability": [
        _box(18, r"""eq. (16) (itosobolev.tex ll. 892–897)""",
             r"""Given $1<p<\infty$ and $r=\min(p,2)$, $\sum_{n\ge1}|\pi_n|^{r-1}<\infty$; in particular $\sum_n|\pi_n|<\infty$, and Brownian paths then lie in $Q^\pi$ with $[B]_\pi(t)=tI_d$ a.s."""),
    ],
    "Main/Proposition54": [
        _box(20, r"""Proposition 5.4 (itosobolev.tex ll. 949–964)""",
             r"""Under the assumptions of Corollary 5.3 there is a polar set $E$ such that for $x\notin E$, a.s., $\int_0^T|\nabla F(B(s))|^2ds<\infty$ (23) and, simultaneously for all $t\in[0,T]$, $\int_0^t\nabla F(B)\,d^\pi B=\int_0^t\nabla F(B)\,dB$ (24), $[\nabla F(B),B]_\pi(t)=\int_0^t\Delta F(B(s))\,ds$ (25), hence $F(B(t))-F(B(0))=\int_0^t\nabla F(B)\,dB+\tfrac12\int_0^t\Delta F(B)\,ds$ (26). Any finite-valued Borel representatives of $\nabla F$ and $\Delta F$ may be used; $F$ is evaluated by (3)."""),
    ],
    "Main/Proposition55": [
        _box(22, r"""Proposition 5.5 (itosobolev.tex ll. 978–990)""",
             r"""Under the assumptions of Corollary 5.3 and Assumption 1, choose a finite-valued Borel representative of $\nabla F$ agreeing with its precise representative at Lebesgue points, and set $S_n(t)=\sum_{t_{i+1}\le t}\nabla F(b_i)\cdot\Delta_iB$, $C_n(t)=\sum_{t_{i+1}\le t}(\nabla F(b_{i+1})-\nabla F(b_i))\cdot\Delta_iB$. There is a polar set $E$ such that for $x\notin E$, a.s., $S_n\to\int\nabla F(B)\,d^\pi B$ (28) and $C_n\to[\nabla F(B),B]_\pi$ (29) uniformly on $[0,T]$; the limits do not depend on the representative."""),
    ],
    "Main/Remark56": [
        _box(24, r"""Remark 5.6 (itosobolev.tex ll. 1034–1036)""",
             r"""Balancedness is used only to control the left endpoint terms in (30); $\sup_{n,i\ge1}\Delta t_i/\Delta t_{i-1}<\infty$ suffices. No condition on successive mesh sizes is needed, and for the right endpoint sums and Proposition 5.4 neither restriction is needed."""),
    ],
    "Main/SuccessiveRatioBound": [
        _box(28, r"""Lemma C.1 (AppendixC.tex ll. 3–13)""",
             r"""$M_2:=\sup_{n,\,1\le i<m(n)}\Delta t^n_i/\Delta t^n_{i-1}$."""),
    ],
    "Main/Theorem51": [
        _box(17, r"""Theorem 5.1 (itosobolev.tex ll. 829–859)""",
             r"""Let $\omega\in Q^\pi$ satisfy (6) and $F\in W^2_{\omega,\pi}$. Along any approximating sequence, $\nabla^2F_m$ converges in $L^1(\mu^T_\omega)$ to a unique trace $\mathcal T_{\omega,\pi}(\nabla^2F)$ with $L^1$ norm equal to $\|\nabla^2F\|_{W^0_{\omega,\pi}}$ (eqs. (9), (10)); the limits (11), (12) exist and do not depend on the sequence; the covariation converges in total variation and equals $\int_0^t\langle\mathcal T_{\omega,\pi}(\nabla^2F)(\omega),d[\omega]_\pi\rangle$ (eq. (13)); and $F(\omega(t))-F(\omega(0))=\int_0^t\nabla F(\omega)\,d^\pi\omega+\tfrac12[\nabla F(\omega),\omega]_\pi(t)$ (eq. (14))."""),
    ],
    "Main/Theorem52": [
        _box(18, r"""Theorem 5.2 (itosobolev.tex ll. 898–913)""",
             r"""Let $1<p<\infty$ and let $\pi$ satisfy (16). For each finite-valued $h\in L^p_{\rm loc}(\mathbb R^d)$ there is a polar set $E_h$ such that for $x\notin E_h$, a.s., $\sup_{t\le T}|\sum_{t_{i+1}\le t}\int h\,L^{n,i}_B\,dz-d\int_0^th(B(s))\,ds|\to0$ (17); in particular $\|h\|_{W^0_{B,\pi}}=d\int_0^T|h(B(s))|\,ds<\infty$ (18); and $\sum_{t_{i+1}\le t}\Delta t_ih(b_{i+1})\to\int_0^th(B)$ (19), $\sum_{t_{i+1}\le t}|\Delta_iB|^2h(b_{i+1})\to d\int_0^th(B)$ (20), uniformly in $t\in[0,T]$. The proof is in Appendix B."""),
    ],
    "Main/Theorem52Original": [
        _box(18, r"""Theorem 5.2 (itosobolev.tex ll. 898–913)""",
             r"""Let $1<p<\infty$ and let $\pi$ satisfy (16). For each finite-valued $h\in L^p_{\rm loc}(\mathbb R^d)$ there is a polar set $E_h$ such that for $x\notin E_h$, a.s., $\sup_{t\le T}|\sum_{t_{i+1}\le t}\int h\,L^{n,i}_B\,dz-d\int_0^th(B(s))\,ds|\to0$ (17); in particular $\|h\|_{W^0_{B,\pi}}=d\int_0^T|h(B(s))|\,ds<\infty$ (18); and $\sum_{t_{i+1}\le t}\Delta t_ih(b_{i+1})\to\int_0^th(B)$ (19), $\sum_{t_{i+1}\le t}|\Delta_iB|^2h(b_{i+1})\to d\int_0^th(B)$ (20), uniformly in $t\in[0,T]$. The proof is in Appendix B."""),
    ],
    "Main/WeakCovariation": [
        _box(17, r"""eq. (12), Theorem 5.1 (itosobolev.tex ll. 847–851)""",
             r"""$[\nabla F(\omega),\omega]_\pi(t):=\lim_m[\nabla F_m(\omega),\omega]_\pi(t)$ along an approximating sequence."""),
    ],
    "Main/WeakPathwiseIntegral": [
        _box(17, r"""eq. (11), Theorem 5.1 (itosobolev.tex ll. 847–851)""",
             r"""$\int_0^t\nabla F(\omega(s))\,d^\pi\omega(s):=\lim_m\int_0^t\nabla F_m(\omega(s))\,d^\pi\omega(s)$ along an approximating sequence."""),
    ],
    "Occupation/ApproximatingSequence": [
        _box(13, r"""eq. (8) (itosobolev.tex ll. 490–495)""",
             r"""An approximating sequence for $F$ along $(\omega,\pi)$: $F_m\in C^2_b\cap W^{2,1}$ with $F_m(\omega(t))\to F(\omega(t))$ for every $t\in[0,T]$ and $\|\nabla^2F_m-\nabla^2F\|_{W^0_{\omega,\pi}}\to0$."""),
    ],
    "Occupation/DiscreteOccupationDensity": [
        _box(11, r"""eq. (7) (itosobolev.tex ll. 416–436)""",
             r"""$L^{\pi_n}_\omega(x)=\sum_i L^{n,i}_\omega(x)$ with $L^{n,i}_\omega(x)=c_d(|x-\omega(t_i)|^{2-d}+|x-\omega(t_{i+1})|^{2-d})\mathbf 1_{Q^n_i}(x)$, where $Q^n_i$ is the closed ball with diameter $[\omega(t_i),\omega(t_{i+1})]$, $L^{n,i}_\omega\equiv0$ if the increment vanishes, and $c_d=2/|B(0,1)|$, so that $\int L^{n,i}_\omega=|\omega(t_{i+1})-\omega(t_i)|^2$."""),
    ],
    "Occupation/Lemma42": [
        _box(12, r"""Lemma 4.2 (itosobolev.tex ll. 443–454)""",
             r"""For $\omega\in Q^\pi([0,T],\mathbb R^d)$ satisfying (6), $L^{\pi_n}_\omega$ converges weakly to the weighted occupation measure $\mu^T_\omega(A)=\operatorname{tr}\int_0^T\mathbf 1_A(\omega(t))\,d[\omega]_\pi(t)$: for every $\phi\in C_c(\mathbb R^d)$, $\int\phi L^{\pi_n}_\omega\,dx\to\int_0^T\phi(\omega(s))\,d\operatorname{tr}[\omega]_\pi(s)$."""),
    ],
    "Occupation/OccupationSeminorm": [
        _box(13, r"""Section 4.2 (itosobolev.tex ll. 476–483)""",
             r"""For a measurable scalar-, vector- or matrix-valued $h$, $\|h\|_{W^0_{\omega,\pi}}=\limsup_n\int|h(x)|L^{\pi_n}_\omega(x)\,dx$, an extended-valued seminorm on classes modulo null sets."""),
    ],
    "Occupation/PathwiseSobolevSpace": [
        _box(13, r"""Definition 4.3 (itosobolev.tex ll. 484–496)""",
             r"""For $\omega\in Q^\pi$ satisfying (6), $W^2_{\omega,\pi}$ is the set of $F\in W^{2,1}(\mathbb R^d)$ whose precise representative exists and is finite at every point of $\omega([0,T])$ and which admit $F_m\in C^2_b\cap W^{2,1}$ with $F_m(\omega(t))\to F(\omega(t))$ for $t\in[0,T]$ and $\|\nabla^2F_m-\nabla^2F\|_{W^0_{\omega,\pi}}\to0$ (eq. (8))."""),
    ],
    "Occupation/Remark44": [
        _box(13, r"""Remark 4.4, pp. 13–15 (itosobolev.tex ll. 517–662)""",
             r"""If $L^{\pi_n}_\omega$ converges weakly in $L^r$ ($r\in(1,\infty]$, weak-$*$ at $\infty$) to $\ell^{\omega,\pi}_T\ge0$, then $\ell$ is the density of $\mu^T_\omega$, the seminorm is the $L^1(\ell\,dx)$ norm on the relevant functions, and $W^{2,p}\cap W^{2,1}\subset W^2_{\omega,\pi}$ for the conjugate exponent. Such a density need not exist: for $d\ge2$ singletons are polar, Brownian paths have Lebesgue-null range, and under $\sum_n|\pi_n|<\infty$ the measure $\mu^T_B$ charges that null range, so no weak $L^r$ limit exists."""),
    ],
    "Occupation/Remark45": [
        _box(15, r"""Remark 4.5, pp. 15–17 (itosobolev.tex ll. 664–824)""",
             r"""In dimension one $L^{\pi_n}_\omega$ equals, for almost every level, half the sum of the forward and backward discrete local times of Davis–Obłój–Siorpaes, so the two pathwise constructions agree whenever both apply; the left Riemann sums and covariation sums of $F'$ converge for $F\in W^{2,1}(\mathbb R)$ along paths with the stated local-time bounds."""),
    ],
    "Smooth/Corollary32": [
        _box(10, r"""Corollary 3.2 (itosobolev.tex ll. 383–395)""",
             r"""Under the same hypotheses as Proposition 3.1, the pathwise integral and the covariation exist, and the change-of-variable formula holds for every $t\\in[0,T]$."""),
    ],
    "Smooth/FollmerIntegral": [
        _box(9, r"""Section 3, Föllmer integral""",
             r"""The pathwise (Föllmer) integral of a left-endpoint integrand along $\\pi$ is the limit of the corresponding Riemann sums, when that limit exists."""),
    ],
    "Smooth/HasQuadraticVariation": [
        _box(9, r"""Section 3, matrix quadratic variation""",
             r"""In several dimensions the quadratic variation is the $S^d_+$-valued path whose entries are obtained by polarization from the scalar quadratic variations of the coordinate processes (and of their sums)."""),
    ],
    "Smooth/HasScalarQuadraticVariation": [
        _box(9, r"""eq. (5), quadratic variation along $\pi$ (itosobolev.tex ll. 309–311)""",
             r"""A continuous path $x$ has (scalar) quadratic variation along a sequence of partitions $\\pi=(\\pi_n)$ if the discrete sums of squared increments converge, for every $t\\in[0,T]$, to a continuous increasing limit $[x]_\\pi(t)$."""),
    ],
    "Smooth/PathOscillation": [
        _box(9, r"""eq. (6)""",
             r"""Along the sequence $\\pi_n$, the path oscillation on each increment is required to vanish as $n\\to\\infty$: the path does not oscillate more than the mesh on the intervals of $\\pi_n$. This is assumed throughout §3 once it has been stated."""),
    ],
    "Smooth/Proposition31": [
        _box(9, r"""Proposition 3.1 (itosobolev.tex ll. 333–344)""",
             r"""For $F\\in C^2_b(\\mathbb R^d)$ and a path of finite quadratic variation along $\\pi$ satisfying (6), the Föllmer–Itô formula holds: $F(x(t))-F(x(0))$ equals the pathwise integral of $\\nabla F(x)$ plus one half of the covariation $[\\nabla F(x),x]_\\pi(t)$."""),
    ],
    "Sobolev/IsWeakDerivative": [
        _box(6, r"""Section 2.1, weak derivatives""",
             r"""A locally integrable function $g$ is a weak derivative of $f$ of multi-index $\alpha$ if integration by parts against every smooth compactly supported test function holds in the usual way."""),
    ],
    "Sobolev/Lemma22": [
        _box(6, r"""Lemma 2.2 (itosobolev.tex ll. 142–152)""",
             r"""A comparison of the truncated maximal function on a ball with an integral of $|f|$ against a kernel $|x-z|^{-d}$, used in the proofs of the pointwise inequalities, following [BH93, Lemma 3]."""),
    ],
    "Sobolev/LocalMaximalFunction": [
        _box(6, r"""Section 2.1, $M_R f$ and $Mf$ (itosobolev.tex ll. 137–141)""",
             r"""The truncated Hardy–Littlewood maximal function is $M_R f(x)=\\sup_{r<R}\\,\\mathrm{avg}_{B(x,r)}|f|$."""),
    ],
    "Sobolev/MemW": [
        _box(6, r"""Section 2.1, $W^{k,p}(\mathbb R^d)$""",
             r"""The Sobolev space $W^{k,p}(\\mathbb R^d)$ consists of functions in $L^p$ all of whose weak derivatives up to order $k$ also lie in $L^p$."""),
    ],
    "Sobolev/PreciseRepresentative": [
        _box(6, r"""eq. (3), precise representative (itosobolev.tex ll. 106–108)""",
             r"""The precise representative of a locally integrable function $g$ is $\\tilde g(x)=\\limsup_{r\\to 0}\\,\\mathrm{avg}_{B(x,r)}g$. At every Lebesgue point this coincides with the Lebesgue value of $g$."""),
    ],
    "Sobolev/StandardMollification": [
        _box(19, r"""Corollary 5.3 (itosobolev.tex ll. 916–931)""",
             r"""The sequence of standard mollifications $F_m=\eta_m*F$, $\eta_m(x)=m^d\eta(mx)$."""),
    ],
    "Sobolev/Theorem21": [
        _box(6, r"""Theorem 2.1 (itosobolev.tex ll. 122–135)""",
             r"""There is a constant $C_d$ such that, for $f\in W^{1,1}(\mathbb R^d)$ and Lebesgue points $x,y\in Q$ of $f$ ($Q$ a cube or a ball), $|f(y)-f(x)|\le C_d(I^1_Q(|\nabla f|)(x)+I^1_Q(|\nabla f|)(y))$, where $I^\alpha_Qh(x)=\int_Q|h(z)||x-z|^{\alpha-d}\,dz$. If $f\in W^{2,1}$, $x,y\in Q$ are Lebesgue points of $f$ and $x$ is a Lebesgue point of $\nabla f$, then $|f(y)-f(x)-\nabla f(x)\cdot(y-x)|\le C_d(I^2_Q(|\nabla^2f|)(x)+I^2_Q(|\nabla^2f|)(y)+\operatorname{diam}(Q)\,I^1_Q(|\nabla^2f|)(x))$. Both are special cases of [BH93, Thm. 2]."""),
    ],
    "Sobolev/Theorem23": [
        _box(7, r"""Theorem 2.3 (itosobolev.tex ll. 163–177)""",
             r"""Applying Theorem 2.1 and Lemma 2.2 on the ball with endpoints $x,y$: for $f\in W^{1,1}$ and Lebesgue points $x,y$, $|f(y)-f(x)|\le C_d(M_{|x-y|}(|\nabla f|)(x)+M_{|x-y|}(|\nabla f|)(y))|x-y|$; for $f\in W^{2,1}$ with $x$ also a Lebesgue point of $\nabla f$, the first-order Taylor remainder is bounded by $C_d(M_{|x-y|}(|\nabla^2f|)(x)+M_{|x-y|}(|\nabla^2f|)(y))|x-y|^2$."""),
    ],
    "Sobolev/WeakLaplacian": [
        _box(20, r"""Proposition 5.4 (itosobolev.tex ll. 949–964)""",
             r"""$\Delta F$ denotes the weak Laplacian, evaluated through any finite-valued Borel representative."""),
    ],
    "Stochastic/DoobLr": [
        _box(27, r"""eq. (39) (AppendixB.tex)""",
             r"""The maximum over partial sums in (39) is controlled by Doob's $L^r$ maximal inequality."""),
    ],
    "Stochastic/IsGeneralLocalItoIntegral": [
        _box(20, r"""Proposition 5.4, eq. (24) (itosobolev.tex ll. 949–964)""",
             r"""The right-hand side of (24) is the stochastic Itô integral of $\nabla F(B)$, which by (23) is only almost surely square integrable in time."""),
    ],
    "Stochastic/VonBahrEsseen": [
        _box(27, r"""eq. (39) (AppendixB.tex)""",
             r"""A discrete martingale moment inequality for $1<r\le2$: $\mathbb E\max_{k\le m}|\sum_{i<k}D_i|^r\le C_r\sum_{i<m}\mathbb E|D_i|^r$."""),
    ],
}
