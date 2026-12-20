# Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
"""Paper boxes, module titles, section blurbs and alignment notes
for the WeakPathwiseIto writeup scaffold.

Revised to arXiv:2608.07365v3 (https://arxiv.org/abs/2608.07365v3). Each
PAPER_BOXES entry is an original AI paraphrase, written in fresh prose for
this repository, that summarizes in mathematically equivalent form the
content of the passage of arXiv:2608.07365v3 that the module formalizes,
with attribution to Ananova & Cont. Page numbers are those of the v3 PDF
(https://arxiv.org/abs/2608.07365v3); each ref names the v3 section, result
or equation that the paraphrase summarizes. No verbatim quotation or excerpt
of the paper is stored here: the paraphrases restate the mathematical
content (hypotheses, quantifiers, equations, constants and conclusions) in
the repository's own wording, and displayed formulas are written in the
repository's own notation conventions.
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
        "here for arbitrary sets; v3 cites [Fuk93] for Definition 2.8 and "
        "justifies the equivalence for Borel sets through [FOT11] and [AH96] "
        "(see the Introduction)."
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
        "formalized twice: an alternative proof developed for this formalization and the original authors' proof); the "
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
        "alternative proof (truncation, $L^2$ orthogonality and Borel–Cantelli; novelty in the literature unknown) and "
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
    "Main/Theorem52": "Theorem 5.2: the alternative proof",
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
    "Appendix/AppendixBFluctuation": "Alternative proof: the fluctuation step (in place of (39)–(40))",
    "Appendix/AppendixBTimeFluct": "Alternative proof: fluctuation of time integrals",
    "Appendix/AppendixBDomination": "Alternative proof: time integrals along the partition",
    "Appendix/AppendixBEq41": "Alternative proof: the domination (41)",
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
    "Why the alternative route is easier to formalize: Mathlib has Chebyshev's "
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
        "and the proviso that both pathwise constructions apply is read as the hypothesis "
        "that the Davis–Obłój–Siorpaes formula holds with the same pathwise "
        "integral. Route note for the v3 left-sum statement: absolute continuity "
        "of $F'$ is derived from scratch (see `Sobolev/WeakDerivReal.lean`); the "
        "straddling increment is bounded by $\\operatorname{osc}(\\omega,\\pi_n)"
        "\\int_{-R}^R|F''|$, so no uniform-continuity argument is needed."
    ),
    "Basic/Partition": (
        "The v3 definition of the mesh in Section 3, "
        "$|\\pi_n| := \\sup\\{|t_{i + 1}^n - t_i^n|, i = 0, \\ldots, m(n)-1 \\}$, "
        "indexes the gaps from $i=0$ and so includes the first interval "
        "$[0,t_1^n]$, and `Partition.mesh`, the supremum over all $i<m$, "
        "includes it too. The mesh summability condition (16) used in "
        "Theorem 5.2, Corollary 5.3 and Propositions 5.4 and 5.5 therefore "
        "constrains every interval, the first included, in v3 and in Lean alike. "
        "For a finite partition the supremum equals $\\max_i$. "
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
        "This is an **alternative proof**, developed for this formalization "
        "(its novelty in the literature is unknown); it "
        "verifies the v3 statement of Theorem 5.2, not the authors' argument "
        "(which is verified separately by `theorem_5_2_original`). In the shared "
        "reward argument (`appendix_B.occReward`, `appendix_B.Eq41Statement`, "
        "`appendix_B.theorem_5_2_of_eq_41`), the first interval reward integrates "
        "$|h|$ (and $h$ in eq. (17)) against the weighted density "
        "$\\mathcal L^{n,i}_B(z)=c_d(|z-B(t_i)|^{2-d}+|z-B(t_{i+1})|^{2-d})\\,\\mathbf 1_{Q_{n,i}}(z)$ "
        "in eq. (7), supported on the closed ball $Q_{n,i}$ whose diameter is "
        "the Brownian increment from $B(t_i)$ to $B(t_{i+1})$ (and $0$ when "
        "$B(t_i)=B(t_{i+1})$). Readings: a "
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
        "step by step and so verifies the authors' argument, while the alternative "
        "proof verifies the statement independently. The statement is "
        "definitionally identical to `theorem_5_2` (checked by `rfl`), and the "
        "proof uses none of the alternative proof's truncation lemmas. As in the "
        "shared reward argument (`appendix_B.occReward`, `appendix_B.Eq41Statement`, "
        "`appendix_B.theorem_5_2_of_eq_41`), the first interval reward integrates "
        "$|h|$ (and $h$ in eq. (17)) against the weighted density "
        "$\\mathcal L^{n,i}_B(z)=c_d(|z-B(t_i)|^{2-d}+|z-B(t_{i+1})|^{2-d})\\,\\mathbf 1_{Q_{n,i}}(z)$ "
        "in eq. (7), supported on the closed ball $Q_{n,i}$ whose diameter is "
        "the Brownian increment from $B(t_i)$ to $B(t_{i+1})$ (and $0$ when "
        "$B(t_i)=B(t_{i+1})$). Differences "
        "from the paper's text: eq. (39) is proved with the von Bahr–Esseen "
        "inequality ($\\mathbb E|\\sum D_i|^r\\le2\\sum\\mathbb E|D_i|^r$) plus Doob's "
        "$L^r$ inequality, constant $2(r/(r-1))^r$, where the paper uses the "
        "discrete BDG inequality and $(\\sum D_i^2)^{r/2}\\le\\sum|D_i|^r$ (Mathlib has "
        "neither; von Bahr–Esseen is shorter); the conditional Jensen step is "
        "realised as $\\|X-\\mathbb E[X|\\mathcal G]\\|_r\\le2\\|X\\|_r$; and the final "
        "density/localization step is shared with the alternative proof "
        "(continuous compactly supported $h_j$, Pólya for uniformity in $t$)."
    ),
    "Main/Corollary53": (
        "Readings: $\\eta$ is any standard mollifier (smooth, nonnegative, "
        "supported in the unit ball, integral one), which is stronger than one "
        "fixed bump; the freedom to use any finite-valued Borel representative in eq. (21) is "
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
        "agreement of $G$ with its precise representative at Lebesgue points is "
        "required at points where every coordinate of $G$ is a Lebesgue point; "
        "the polar set may depend on $G$ and $H$ (the paper chooses the "
        "representative first); independence of the representative is the "
        "separate theorem `independent_of_representative`. Route differences: "
        "eq. (28) by a trapezoid decomposition "
        "$S_n=F(B(t))-F(x)-(\\text{straddle})-\\tfrac12C_n-\\sum E_i$, "
        "$E_i=F(b_{i+1})-F(b_i)-\\tfrac12\\langle\\nabla F(b_i)+\\nabla F(b_{i+1}),\\Delta_iB\\rangle$, "
        "instead of $R_n(F,\\cdot)\\to\\tfrac12\\int\\Delta F(B)$: the smooth trapezoid "
        "errors vanish by uniform continuity of $\\nabla^2F_m$ and bounded quadratic "
        "variation. On the first interval $[0,t_1^n]$ ($b_0^n=x$, $b_1^n=B(t_1^n)$), "
        "continuity of $\\tilde F(B(\\cdot))$ at $t=0$ (from Proposition 5.4) controls "
        "$\\tilde F(b_1^n)-\\tilde F(x)\\to0$ and finiteness of $G(x)$ controls "
        "$\\langle G(x),b_1^n-x\\rangle\\to0$, while the right-endpoint gradient term "
        "$\\langle G(b_1^n),b_1^n-x\\rangle$ is controlled by a Taylor estimate based at "
        "the right endpoint $b_1^n$ (`tendsto_first_taylor`, via Theorem 2.1 and Lemma 2.2), "
        "finiteness of the Hessian potential at $x$ (Lemma A.1), and the weighted "
        "right-endpoint convergence $|b_1^n-x|^2 M|\\nabla^2F|(b_1^n)\\to0$ from "
        "Theorem 5.2 eq. (20). The remaining intervals $i\\ge1$ are controlled by the "
        "remainders of eq. (30). The paper's $\\tau_n(t)$ is replaced by a "
        "straddling-interval split: continuity of $\\tilde F(B(\\cdot))$ on $[0,T]$ "
        "(uniform continuity on $[0,T]$) with vanishing mesh $|\\pi_n|\\to0$ shows that "
        "the straddling increment $\\sum_{t_k^n<t<t_{k+1}^n}(\\tilde F(B(t))-\\tilde F(B(t_k^n)))$ "
        "over the interval straddling the evaluation time $t$ vanishes uniformly on $[0,T]$. "
        "Smooth sums converge uniformly by Pólya rather than step functions."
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
        "Alternative proof only. Replaces eqs. (39)–(40): with $Y^1=\\min(Y,1)$ the "
        "centred truncated rewards are orthogonal in $L^2$, "
        "$\\mathbb E D_i^2\\le\\mathbb EY_i^r$ and $\\mathbb E\\sum(Y_i-Y_i^1)\\le\\sum\\mathbb EY_i^r$, "
        "so the error is summable by eq. (16) and vanishes a.s. by Tonelli and "
        "Borel–Cantelli."
    ),
    "Appendix/AppendixBDomination": (
        "Alternative proof only. The paper's $k_i=\\mathbb E_x[V_i|\\mathcal F_{t_i}]$ "
        "is replaced by the explicit kernel integral, and the martingale step for "
        "$V_i(Mh)$ by truncation at $K_n=|\\pi_n|^{-1}$ ($L^2$ for the bounded part, "
        "a first-moment bound for the rest)."
    ),
    "Appendix/AppendixBDensity": (
        "Shared by both proofs. Approximants $h_j$ are continuous with compact "
        "support (Mathlib's density of $C_c$ in $L^r$) instead of $C^\\infty_c$; "
        "$G=\\sum_jM|h-h_j|$ is replaced by $F=\\sum_j(M|h-h_j|)^r$ with Lemma A.1, so "
        "no Minkowski inequality for series is needed, and neither is the fact that "
        "Brownian motion spends no Lebesgue time in a null set."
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
        "from eq. (20); left endpoints through the alternative truncation and "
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
        _box(27, r"""Appendix B, the density step""",
             r"""Given an arbitrary $h\in L^r(\mathbb R^d)$, pick smooth compactly supported approximants $h_j\in C_c^\infty(\mathbb R^d)$ satisfying $\sum_j\|h-h_j\|_{L^r}<\infty$, and set
$$
G:=\sum_j M(|h-h_j|)\in L^r(\mathbb R^d).
$$
Applying Lemma A.1 to $G^r$ together with Hölder's inequality yields $\int_0^T G(B(s))\,ds<\infty$ almost surely whenever the starting point lies outside a polar set. Because $M|h-h_j|\geq |h-h_j|$ almost everywhere and Brownian motion almost surely visits any given set of Lebesgue measure zero only on a time set of measure zero, the time integrals along $B$ of both $M|h-h_j|$ and $|h-h_j|$ vanish in the limit $j\to\infty$ on that event.

For each smooth $h_j$, uniform-in-$t$ convergence of all three partial sums follows from the Brownian quadratic variation identity, the completed-increment argument of Lemma 4.2, and the fact that $h_j$ is uniformly continuous on compact sets. Specifically, the error between the first partial sum in (36) and $\sum_{t_{i+1}^n\leq t}|\Delta_i^n B|^2 h_j(b_i^n)$ is at most the oscillation of $h_j$ over distances up to the largest spatial increment, multiplied by the sum of the squared increments up to time $T$, and the identical estimate controls the right-endpoint quadratic sum. Uniformly approximating the continuous integrand $s\mapsto h_j(B(s))$ by step functions and using that the cumulative sums of squared Brownian increments converge uniformly in $t$ shows that these weighted quadratic sums converge, uniformly in $t$, to $d\int_0^t h_j(B(s))\,ds$; meanwhile, the plain right-endpoint sums are Riemann sums for a continuous function of time and therefore converge, uniformly in $t$, to $\int_0^t h_j(B(s))\,ds$.

By linearity, for each of the three sums the uniform-in-$t$ discrepancy between $h$ and $h_j$ is dominated by the terminal nonnegative sum evaluated at $|h-h_j|$. Invoking (41) for each $j$ produces
$$
\lim_{j\to\infty}\limsup_n\sum_i Y_i(|h-h_j|)=0
$$
almost surely, while the corresponding time-integral discrepancies also vanish uniformly in $t$. Collecting the exceptional polar sets arising for the countably many $j$ into one polar set establishes all three limits for general $h\in L^r(\mathbb R^d)$, and substituting $|h|$ into the first limit gives (18)."""),
    ],
    "Appendix/AppendixBDomination": [
        _box(27, r"""Appendix B, the conditional means toward eq. (41)""",
             r"""Evaluating (37) at $a=1$, substituting $s=cu$, and invoking (35) yields the conditional-expectation bound
\begin{align*}
\mathbb E_x[Y_i(h)\mid\mathcal F_{t_i^n}]
&\leq C\int_0^{\Delta t_i^n}P_u(Mh)(b_i^n)\,du\\
&= C\mathbb E_x[V_i(h)\mid\mathcal F_{t_i^n}],
\end{align*}
with $V_i(h):=\int_{t_i^n}^{t_{i+1}^n}Mh(B(s))\,ds$."""),
    ],
    "Appendix/AppendixBEq41": [
        _box(27, r"""Appendix B, the conditional means and eq. (41)""",
             r"""Evaluating (37) at $a=1$, substituting $s=cu$, and invoking (35) yields the conditional-expectation bound
\begin{align*}
\mathbb E_x[Y_i(h)\mid\mathcal F_{t_i^n}]
&\leq C\int_0^{\Delta t_i^n}P_u(Mh)(b_i^n)\,du\\
&= C\mathbb E_x[V_i(h)\mid\mathcal F_{t_i^n}],
\end{align*}
with $V_i(h):=\int_{t_i^n}^{t_{i+1}^n}Mh(B(s))\,ds$. Since the Hardy--Littlewood maximal theorem gives $Mh\in L^r(\mathbb R^d)$, Lemma A.1 applied to $(Mh)^r$ ensures
$$
\mathbb E_x\int_0^T (Mh)^r(B(s))\,ds<\infty
$$
for all starting points $x$ outside a polar set. Jensen's inequality then gives
$$
\sum_i\mathbb E_x[V_i(h)^r]\leq|\pi_n|^{r-1}\mathbb E_x\int_0^T(Mh)^r(B(s))\,ds.
$$
Using (39) and the Borel--Cantelli lemma on the martingale differences associated with $V_i(h)$ shows that $\sum_i(\mathbb E_x[V_i(h)\mid\mathcal F_{t_i^n}]-V_i(h))\to0$ almost surely. Putting this together with (40) yields, for all three families of sums,
$$\limsup_n\sum_i Y_i(h)\leq C\int_0^T Mh(B(s))\,ds,\tag{41}$$
with constants independent of $h$."""),
    ],
    "Appendix/AppendixBEq41Rewards": [
        _box(27, r"""Appendix B, eq. (41) for the three sums""",
             r"""Together with (40), the conditional-mean domination gives, for all three families of sums,
$$\limsup_n\sum_i Y_i(h)\leq C\int_0^T Mh(B(s))\,ds,\tag{41}$$
where the constant $C$ does not depend on $h$."""),
    ],
    "Appendix/AppendixBFluctuation": [
        _box(27, r"""Appendix B, eqs. (39)–(40), replaced in the alternative proof""",
             r"""Set $D_i(h):=Y_i(h)-\mathbb E_x[Y_i(h)\mid\mathcal F_{t_i^n}]$, which forms a martingale difference sequence. Whenever $1<r\leq 2$, the discrete martingale moment bound gives
$$\mathbb E_x\max_{k\leq m(n)}\left|\sum_{i<k}D_i(h)\right|^r
\leq C_r\sum_i\mathbb E_x|D_i(h)|^r,\tag{39}$$
a consequence of the discrete Burkholder--Davis--Gundy inequality combined with $(\sum_i |D_i|^2)^{r/2}\leq\sum_i|D_i|^r$. Conditional Jensen bounds the right-hand side by a constant multiple of (38). Applying the mesh summability condition (16) and Borel--Cantelli therefore implies
$$\max_{k\leq m(n)}\left|\sum_{i<k}D_i(h)\right|\longrightarrow0\tag{40}$$
almost surely for every starting point $x$ outside a polar set."""),
    ],
    "Appendix/AppendixBGaussian": [
        _box(26, r"""Appendix B, Gaussian bounds and independence of increments""",
             r"""In the first case of (36), Jensen's inequality gives
$$
Y_i(h)^a\leq |\Delta_i^n B|^{2(a-1)}\int h(z)^a L_B^{n,i}(z)\,dz,
$$
and the estimate follows from Lemma A.2 together with the independence of the Brownian increment from $\mathcal F_{t_i^n}$. In the remaining two cases, the Gaussian kernel inequalities
$$
|u|^{2a}p_\tau(u)\leq C\tau^a p_{2\tau}(u),\qquad p_\tau\leq C_d p_{2\tau}
$$
yield
$$
\mathbb E_x[Y_i(h)^a\mid\mathcal F_{t_i^n}]\leq C(\Delta t_i^n)^a P_{2\Delta t_i^n}(h^a)(b_i^n).
$$"""),
    ],
    "Appendix/AppendixBLocal": [
        _box(28, r"""Appendix B, localization""",
             r"""To extend to $h\in L^p_{\rm loc}(\mathbb R^d)$, truncate via $h_R:=h\mathbf{1}_{\overline B(0,R)}$ for each integer $R\geq 1$. Every $h_R$ lies in $L^r(\mathbb R^d)$, so, outside a single polar set of starting points obtained by combining the exceptional sets of all $R\geq 1$, the global $L^r$ limits hold almost surely for every $R\geq 1$ at once. By path continuity, almost every trajectory remains inside $\overline B(0,R)$ throughout $[0,T]$ for some $R\in\mathbb N$. Because $Q_i^n\subseteq\overline B(b_i^n,|\Delta_i^n B|)$ and $\max_i|\Delta_i^n B|\to 0$, for all sufficiently large $n$ every ball satisfies
$$
Q_i^n\subseteq\overline B(0,R+1),\qquad 0\leq i<m(n).
$$
Hence for large $n$ all discrete sums and time integrals of $h$ agree identically with those of $h_{R+1}$, yielding the local result from the convergence for $h_{R+1}$."""),
    ],
    "Appendix/AppendixBLr": [
        _box(28, r"""Appendix B, the three convergences for $h\in L^r$""",
             r"""By linearity, the uniform-in-$t$ difference between any of the three partial sums for $h$ and the corresponding sum for $h_j$ is bounded above by the terminal nonnegative sum for $|h-h_j|$. Invoking (41) on $|h-h_j|$ for every $j$ gives
$$
\lim_{j\to\infty}\limsup_n\sum_i Y_i(|h-h_j|)=0
$$
almost surely, and the time-integral discrepancies likewise vanish uniformly in $t$. Collecting the exceptional polar sets arising for the countably many $j$ into one polar set proves all three limits for $h\in L^r(\mathbb R^d)$, and substituting $|h|$ into the first limit yields (18)."""),
    ],
    "Appendix/AppendixBMoments": [
        _box(26, r"""Appendix B, eqs. (36)–(37)""",
             r"""A unified argument establishes (17), (19), and (20). Begin with a nonnegative $h\in L^r(\mathbb R^d)$ and, omitting $n$ from the index notation, let $Y_i(h)$ denote any of the three nonnegative increment terms
$$Y_i(h)=\int h(z)L_B^{n,i}(z)\,dz,\quad
\Delta t_i^n h(b_{i+1}^n),\quad\text{or}\quad
|\Delta_i^n B|^2 h(b_{i+1}^n),\tag{36}$$
with $(\mathcal F_t)$ the Brownian filtration. For both $a=1$ and $a=r$, there are constants $C>0$ and $c\geq 16$, independent of $n$ and $i$, satisfying
$$\mathbb E_x[Y_i(h)^a\mid\mathcal F_{t_i^n}]
\leq C(\Delta t_i^n)^{a-1}\int_0^{c\Delta t_i^n} P_s(h^a)(b_i^n)\,ds.\tag{37}$$
For the occupation-density term, Jensen's inequality gives
$$
Y_i(h)^a\leq |\Delta_i^n B|^{2(a-1)}\int h(z)^a L_B^{n,i}(z)\,dz,
$$
and Lemma A.2 plus independence of Brownian increments yield (37). For the two right-endpoint terms, the Gaussian estimates
$$
|u|^{2a}p_\tau(u)\leq C\tau^a p_{2\tau}(u),\qquad p_\tau\leq C_d p_{2\tau}
$$
produce
$$
\mathbb E_x[Y_i(h)^a\mid\mathcal F_{t_i^n}]\leq C(\Delta t_i^n)^a P_{2\Delta t_i^n}(h^a)(b_i^n).
$$
Combining this with the time-averaged Gaussian bound
$$
\tau p_{2\tau}(z)\leq C_d\int_{2\tau}^{4\tau}p_s(z)\,ds
$$
establishes (37) upon enlarging $c$ if needed."""),
    ],
    "Appendix/AppendixBOriginal": [
        _box(27, r"""Appendix B, eqs. (39)–(41)""",
             r"""Define the martingale differences $D_i(h):=Y_i(h)-\mathbb E_x[Y_i(h)\mid\mathcal F_{t_i^n}]$. For $1<r\leq 2$, the moment inequality for discrete martingales—a consequence of the discrete Burkholder--Davis--Gundy inequality together with $(\sum_i|D_i|^2)^{r/2}\leq\sum_i|D_i|^r$—yields
$$\mathbb E_x\max_{k\leq m(n)}\left|\sum_{i<k}D_i(h)\right|^r
\leq C_r\sum_i\mathbb E_x|D_i(h)|^r.\tag{39}$$
Jensen's inequality for conditional expectations bounds the right-hand side by a constant times (38), so (16) and Borel--Cantelli imply
$$\max_{k\leq m(n)}\left|\sum_{i<k}D_i(h)\right|\longrightarrow0\tag{40}$$
almost surely, provided the starting point avoids a polar set.

For the conditional expectations, take $a=1$ in (37), substitute $s=cu$, and apply (35) to obtain
\begin{align*}
\mathbb E_x[Y_i(h)\mid\mathcal F_{t_i^n}]
&\leq C\int_0^{\Delta t_i^n}P_u(Mh)(b_i^n)\,du\\
&= C\mathbb E_x[V_i(h)\mid\mathcal F_{t_i^n}],
\end{align*}
where $V_i(h):=\int_{t_i^n}^{t_{i+1}^n}Mh(B(s))\,ds$. Because $Mh\in L^r(\mathbb R^d)$ by the maximal inequality, Lemma A.1 applied to $(Mh)^r$ gives
$$
\mathbb E_x\int_0^T (Mh)^r(B(s))\,ds<\infty
$$
outside a polar set, and Jensen's inequality gives
$$
\sum_i\mathbb E_x[V_i(h)^r]\leq|\pi_n|^{r-1}\mathbb E_x\int_0^T(Mh)^r(B(s))\,ds.
$$
The estimate (39), combined with the Borel--Cantelli lemma, applied to the martingale differences built from $V_i(h)$ yields $\sum_i(\mathbb E_x[V_i(h)\mid\mathcal F_{t_i^n}]-V_i(h))\to 0$ almost surely. Together with (40), this gives, for each of the three choices of $Y_i(h)$,
$$\limsup_n\sum_i Y_i(h)\leq C\int_0^T Mh(B(s))\,ds,\tag{41}$$
with constants independent of $h$."""),
    ],
    "Appendix/AppendixBSmooth": [
        _box(28, r"""Appendix B, weighted quadratic sums for continuous integrands""",
             r"""For smooth $h_j\in C_c^\infty(\mathbb R^d)$, the difference between the first partial sum in (36) and $\sum_{t_{i+1}^n\leq t}|\Delta_i^n B|^2 h_j(b_i^n)$ is at most the oscillation of $h_j$ over distances up to the largest spatial increment, multiplied by the sum of the squared increments up to time $T$, and the right-endpoint quadratic sum satisfies the same estimate. Uniform approximation of $s\mapsto h_j(B(s))$ by step functions together with the uniform-in-$t$ convergence of the cumulative sums of squared Brownian increments yields uniform convergence of these weighted quadratic sums to $d\int_0^t h_j(B(s))\,ds$. Likewise, the plain right-endpoint sums are Riemann sums for a continuous function of time and therefore converge, uniformly in $t$, to $\int_0^t h_j(B(s))\,ds$."""),
    ],
    "Appendix/AppendixBSmoothSums": [
        _box(28, r"""Appendix B, the continuous case""",
             r"""For each $h_j\in C_c^\infty(\mathbb R^d)$, uniform convergence in $t\in[0,T]$ of all three partial sums is deduced from the Brownian quadratic variation identity, the completed-increment argument of Lemma 4.2, and the fact that $h_j$ is uniformly continuous on compact sets. Explicitly, the discrepancy between the first partial sum in (36) and $\sum_{t_{i+1}^n\leq t}|\Delta_i^n B|^2 h_j(b_i^n)$ is at most the oscillation of $h_j$ over distances up to the largest spatial increment, multiplied by the sum of the squared increments up to time $T$, and the identical bound applies to the right-endpoint quadratic sum. Approximating the continuous integrand $s\mapsto h_j(B(s))$ uniformly by step functions and using that the cumulative sums of squared Brownian increments converge uniformly in $t$ shows that the weighted quadratic sums converge, uniformly in $t$, to $d\int_0^t h_j(B(s))\,ds$, while the plain right-endpoint sums are Riemann sums for a continuous function of time and therefore converge, uniformly in $t$, to $\int_0^t h_j(B(s))\,ds$."""),
    ],
    "Appendix/AppendixBSums": [
        _box(26, r"""Appendix B, eq. (38)""",
             r"""Taking expectations and summing (37) with $a=r$ over $i$ yields
\begin{align*}
\sum_i\mathbb E_x[Y_i(h)^r]
&\leq C|\pi_n|^{r-1}\sum_i\int_0^{c\Delta t_i^n}P_{t_i^n+s}(h^r)(x)\,ds\\
&\leq C|\pi_n|^{r-1}\int_0^{cT}P_s(h^r)(x)\,ds.\tag{38}\end{align*}
Here the second step substitutes $s=cu$, bounds $p_{t_i^n+cu}\leq c^{d/2}p_{c(t_i^n+u)}$ for $0<u\leq\Delta t_i^n$, and sums over the disjoint partition intervals $[t_i^n,t_{i+1}^n]$. By Lemma A.1, the resulting potential integral is finite for every $x$ outside a polar set."""),
    ],
    "Appendix/AppendixBTimeFluct": [
        _box(27, r"""Appendix B, fluctuation of the time integrals""",
             r"""By the Hardy--Littlewood maximal theorem, $Mh\in L^r(\mathbb R^d)$, so Lemma A.1 applied to $(Mh)^r$ ensures
$$
\mathbb E_x\int_0^T (Mh)^r(B(s))\,ds<\infty
$$
outside a polar set of starting points. Jensen's inequality then gives
$$
\sum_i\mathbb E_x[V_i(h)^r]\leq|\pi_n|^{r-1}\mathbb E_x\int_0^T(Mh)^r(B(s))\,ds.
$$
Invoking (39) and Borel--Cantelli for the martingale differences of $V_i(h)$ yields $\sum_i(\mathbb E_x[V_i(h)\mid\mathcal F_{t_i^n}]-V_i(h))\to 0$ almost surely."""),
    ],
    "Appendix/BrownianQuadraticVariation": [
        _box(26, r"""Appendix B, first paragraph""",
             r"""Under $\mathbb P_x$, for every starting point $x\in\mathbb R^d$, Brownian motion satisfies $[B]_\pi(t)=t I_d$ almost surely. To see this, fix coordinates $j,k$ and observe that for each $n$ the increments
$$
\Delta_i^n B^j\Delta_i^n B^k-\delta_{jk}\Delta t_i^n
$$
(with $\delta_{jk}$ the Kronecker symbol) are independent, mean-zero random variables whose summed variances are bounded by $C_d T|\pi_n|$. Applying Doob's $L^2$ maximal inequality together with Borel--Cantelli and $\sum_n|\pi_n|<\infty$ shows that the partial sums vanish uniformly over the partition nodes; since $|\pi_n|\to 0$, the quadratic variation identity holds uniformly for $t\in[0,T]$ when the sums run over the partition intervals completed by time $t$."""),
    ],
    "Appendix/HeatKernel": [
        _box(24, r"""Appendix A, eq. (31)""",
             r"""Write $p_s(z)=(2\pi s)^{-d/2}\exp(-|z|^2/(2s))$ ($s>0$) for the $d$-dimensional Brownian heat kernel and $P_s$ for its Markov semigroup. For each horizon $U>0$,
$$\int_0^U p_s(z)\,ds\leq C_{d,U}\nu(|z|),\qquad z\ne0,\tag{31}$$
with radial profile
$$\nu(r)=\begin{cases}
1,&d=1,\\
1+\log^+(1/r),&d=2,\\
r^{2-d},&d\geq3.
\end{cases}\tag{32}$$
This bound is obtained by integrating the Gaussian density in time (extending the upper limit to $\infty$ when $d\geq 3$)."""),
    ],
    "Appendix/LemmaA1": [
        _box(24, r"""Lemma A.1""",
             r"""**Lemma A.1.** Given any $h\in L^1(\mathbb R^d)$, one can find a polar set $E\subset\mathbb R^d$ such that every $x\notin E$ satisfies
$$
\int_{\mathbb R^d}|h(z)|\nu(|z-x|)\,dz<\infty.
$$
As a consequence, for every $U>0$ and every $x\notin E$,
$$\int_0^U P_s|h|(x)\,ds<\infty.\tag{33}$$"""),
    ],
    "Appendix/LemmaA1Steps": [
        _box(24, r"""proof of Lemma A.1""",
             r"""*Proof outline.* When $d=1$ the claim is trivial. When $d\geq 2$, the near-origin asymptotics of the Bessel kernel $g_2$ in (4) imply
$$
\nu(|z|)\leq C_d(1+g_2(z)),\qquad z\ne0.
$$
Setting $E_N:=\{x:(g_2*|h|)(x)>N\}$, the definition of Bessel capacity gives $B_{2,1}(E_N)\leq \|h\|_{L^1}/N$, whence $E:=\{x:(g_2*|h|)(x)=\infty\}$ has vanishing $(2,1)$-capacity. By [AM71, Theorem 1], $E$ also has zero $(1,2)$-capacity and is therefore polar. The kernel comparison yields the first integrability claim, and combining it with (31) gives (33)."""),
    ],
    "Appendix/LemmaA2": [
        _box(25, r"""Lemma A.2""",
             r"""Given $a,b\in\mathbb R^d$, let $L_{a,b}$ denote the single-increment occupation density $L_\omega^{n,i}$ of Section 4.1 with endpoints $a$ and $b$, which satisfies $\int L_{a,b}(z)\,dz=|b-a|^2$.

**Lemma A.2.** Let $R_\tau\sim N(0,\tau I_d)$ with $\tau>0$, and let $1\leq a\leq 2$. There is a constant $C>0$, depending solely on $a$ and $d$, such that for all $c\geq 16$ and Lebesgue-almost all $z\in\mathbb R^d$,
$$\mathbb E\big[|R_\tau|^{2(a-1)}L_{0,R_\tau}(z)\big]
\leq C\tau^{a-1}\int_0^{c\tau}p_s(z)\,ds.\tag{34}$$"""),
    ],
    "Appendix/LemmaC1": [
        _box(28, r"""Lemma C.1""",
             r"""**Lemma C.1.** Assume $1<p<\infty$, let $\pi$ satisfy the mesh condition (16) with $r=\min(p,2)$, and assume bounded successive step ratios
$$
M_2:=\sup_{n,\,1\leq i<m(n)}\frac{\Delta t_i^n}{\Delta t_{i-1}^n}<\infty.
$$
Then for any fixed finite-valued nonnegative Borel function $g\in L^p(\mathbb R^d)$, there is a polar set such that, for every starting point outside it, almost surely,
$$\limsup_n\sum_{i\geq1}|\Delta_i^n B|^2\big(g(b_i^n)+g(b_{i+1}^n)\big)
\leq d(1+M_2)\int_0^T g(B(s))\,ds.\tag{42}$$"""),
    ],
    "Appendix/PotentialProfile": [
        _box(24, r"""Appendix A, eq. (32)""",
             r"""The radial potential profile $\nu$ in (31) is defined by
$$\nu(r)=\begin{cases}
1,&d=1,\\
1+\log^+(1/r),&d=2,\\
r^{2-d},&d\geq3.
\end{cases}\tag{32}$$"""),
    ],
    "Appendix/SemigroupMaximal": [
        _box(25, r"""Appendix A, eq. (35)""",
             r"""The following elementary semigroup-maximal bound is used: for every nonnegative $h\geq 0$, fixed $c\geq 1$, and $u>0$,
$$P_{cu}h(x)\leq C_{c,d}P_u(Mh)(x).\tag{35}$$"""),
    ],
    "Basic/ContDiffBounded": [
        _box(10, r"""Corollary 3.2, the hypothesis $f\in C^2_b$""",
             r"""Suppose $\omega\in C([0,T],\mathbb R^d)\cap Q^\pi([0,T],\mathbb R^d)$ satisfies the vanishing-oscillation condition (6), and take $f\in C_b^2(\mathbb R^d,\mathbb R)$."""),
    ],
    "Basic/IsCubeOrBall": [
        _box(6, r"""Section 2.1, cubes or balls $Q$""",
             r"""For a cube or ball $Q\subset\mathbb R^d$, an integrable function $h\in L^1(Q)$, and an exponent $\alpha>0$, define the Riesz-type potential on $Q$ by
$$
I_Q^\alpha h(x):=\int_Q\frac{|h(z)|}{|x-z|^{d-\alpha}}\,dz.
$$"""),
    ],
    "Basic/Partition": [
        _box(9, r"""Section 3, partitions and mesh""",
             r"""Let $\pi_n=\{0=t_0^n<t_1^n<\dots<t_{m(n)}^n=T\}$ be a sequence of partitions of $[0,T]$ with mesh size
$$
|\pi_n|:=\sup\{\,|t_{i+1}^n-t_i^n|: i=0,\ldots,m(n)-1\,\}.
$$
Requiring $|\pi_n|\to 0$ is an alternative hypothesis that implies the vanishing-oscillation condition (6) by the continuity of $\omega$."""),
    ],
    "Basic/SmoothHessian": [
        _box(6, r"""Section 2.1, the Hessian matrix $\nabla^2 f$""",
             r"""Write $\nabla^m f$ for the vector of weak partial derivatives $D^\alpha f$ with $|\alpha|=m$, and view $\nabla^2 f$ as the $d\times d$ Hessian matrix $\big[\frac{\partial^2 f}{\partial x_i\partial x_j}\big]_{i,j=1}^d$."""),
    ],
    "Basic/WeakLpTendsto": [
        _box(13, r"""Remark 4.4, weak $L^r$ convergence""",
             r"""Suppose $\omega\in C([0,T];\mathbb R^d)\cap Q^\pi([0,T];\mathbb R^d)$ admits a nonnegative density $\ell_T^{\omega,\pi}\in L^r(\mathbb R^d)$ for which
$$
L_\omega^{\pi_n}\rightharpoonup \ell_T^{\omega,\pi}\qquad\text{in }L^r(\mathbb R^d),
$$
with exponent $r$ in the range
$$
\begin{cases}
1<r\leq\infty,& d=1,2,\\
1<r<d/(d-2),& d\geq3,
\end{cases}
$$
interpreting the limit as weak-$*$ convergence when $r=\infty$."""),
    ],
    "Bessel/BesselCapacity": [
        _box(8, r"""Definition 2.7""",
             r"""**Definition 2.7 (Bessel capacity).** Given $1\leq p<\infty$ and $\alpha>0$, the Bessel $(\alpha,p)$-capacity of a subset $E\subset\mathbb R^d$ is
$$
B_{\alpha,p}(E):=\inf\{\,\|h\|_{L^p}^p:\, g_\alpha\star h\geq 1_E,\; h\geq 0\,\}.
$$
A subset $E$ with $B_{\alpha,p}(E)=0$ is termed $(\alpha,p)$-polar."""),
    ],
    "Bessel/BesselKernel": [
        _box(7, r"""Definition 2.4""",
             r"""**Definition 2.4 (Bessel Kernel).** For $\alpha>0$, the Bessel kernel $g_\alpha:\mathbb R^d\to\mathbb R$ is characterized via its Fourier transform
$$
\hat g_\alpha(\xi):=\frac{1}{(1+4\pi^2|\xi|^2)^{\alpha/2}},
$$
under the Fourier transform convention
$$
\hat f(\xi)=\mathcal F(f)(\xi)=\int_{\mathbb R^d} f(x)e^{-2\pi i\,x\cdot\xi}\,dx.
$$
In operator form, with $\Delta:=\sum_{i=1}^d\frac{\partial^2}{\partial x_i^2}$ the Laplacian, this reads
$$
(I-\Delta)^{-\alpha/2}f=g_\alpha\ast f.
$$"""),
    ],
    "Bessel/BesselSpace": [
        _box(8, r"""Definition 2.5""",
             r"""**Definition 2.5 (Bessel Space).** Given $p\in[1,\infty]$ and $\alpha>0$, define the Bessel potential space
$$
\mathcal L_\alpha^p(\mathbb R^d):=\{\,g_\alpha\star f:\, f\in L^p(\mathbb R^d)\,\},
$$
with the convention $g_0:=\delta_0$ (so $g_0\star f=f$). Its norm is given by
$$
\|F\|_{\mathcal L_\alpha^p(\mathbb R^d)}:=\|f\|_{L^p(\mathbb R^d)}
$$
for the function $f\in L^p(\mathbb R^d)$ representing $F=g_\alpha\star f$."""),
    ],
    "Bessel/CanonicalWienerSpace": [
        _box(8, r"""Section 2.2, canonical Wiener space""",
             r"""Let $\Omega:=C([0,T],\mathbb R^d)$ be canonical path space, let $B$ be the coordinate process on $\Omega$, and let $\mathbb P_x$ denote the Wiener measure for Brownian motion started at $x\in\mathbb R^d$."""),
    ],
    "Bessel/Capacitability": [
        _box(8, r"""Section 2.2, polarity and $B_{1,2}$-capacity""",
             r"""When $E\subset\mathbb R^d$ is a Borel set, $E$ is polar for Brownian motion exactly when its capacity for the Dirichlet form of Brownian motion vanishes ([FOT11, Theorem 4.2.1 and Section 4.2]); and that happens exactly when its Bessel $(1,2)$-capacity vanishes. The reason is that the $1$-resolvent kernel of Brownian motion differs from $g_2=g_1*g_1$ only by multiplication by a constant and a rescaling of the space variable. Each of these two kernels is bounded above and below by constant multiples of the other near the origin, and both stay bounded away from the origin; hence the dual description of Bessel capacity ([AH96, Sections 2.5--2.6]) shows that the energy capacity built from the resolvent kernel and $B_{1,2}$ vanish on precisely the same sets (equivalently, on $W^{1,2}(\mathbb R^d)$ the norm induced by the Brownian Dirichlet form is equivalent to the norm of $\mathcal L_1^2$). Therefore $E$ is polar precisely when it is $(1,2)$-polar. In this discussion polarity always means that Brownian motion meets the set at some strictly positive time, and the polar sets are the same whether one uses a fixed finite horizon $T>0$ or the whole half-line $(0,\infty)$."""),
    ],
    "Bessel/FiniteEnergy": [
        _box(8, r"""Section 2.2, polarity and $B_{1,2}$-capacity""",
             r"""When $E\subset\mathbb R^d$ is a Borel set, $E$ is polar for Brownian motion exactly when its capacity for the Dirichlet form of Brownian motion vanishes ([FOT11, Theorem 4.2.1 and Section 4.2]); and that happens exactly when its Bessel $(1,2)$-capacity vanishes. The reason is that the $1$-resolvent kernel of Brownian motion differs from $g_2=g_1*g_1$ only by multiplication by a constant and a rescaling of the space variable. Each of these two kernels is bounded above and below by constant multiples of the other near the origin, and both stay bounded away from the origin; hence the dual description of Bessel capacity ([AH96, Sections 2.5--2.6]) shows that the energy capacity built from the resolvent kernel and $B_{1,2}$ vanish on precisely the same sets (equivalently, on $W^{1,2}(\mathbb R^d)$ the norm induced by the Brownian Dirichlet form is equivalent to the norm of $\mathcal L_1^2$). Therefore $E$ is polar precisely when it is $(1,2)$-polar. In this discussion polarity always means that Brownian motion meets the set at some strictly positive time, and the polar sets are the same whether one uses a fixed finite horizon $T>0$ or the whole half-line $(0,\infty)$."""),
    ],
    "Bessel/HittingSteps": [
        _box(8, r"""Section 2.2, polarity and $B_{1,2}$-capacity""",
             r"""When $E\subset\mathbb R^d$ is a Borel set, $E$ is polar for Brownian motion exactly when its capacity for the Dirichlet form of Brownian motion vanishes ([FOT11, Theorem 4.2.1 and Section 4.2]); and that happens exactly when its Bessel $(1,2)$-capacity vanishes. The reason is that the $1$-resolvent kernel of Brownian motion differs from $g_2=g_1*g_1$ only by multiplication by a constant and a rescaling of the space variable. Each of these two kernels is bounded above and below by constant multiples of the other near the origin, and both stay bounded away from the origin; hence the dual description of Bessel capacity ([AH96, Sections 2.5--2.6]) shows that the energy capacity built from the resolvent kernel and $B_{1,2}$ vanish on precisely the same sets (equivalently, on $W^{1,2}(\mathbb R^d)$ the norm induced by the Brownian Dirichlet form is equivalent to the norm of $\mathcal L_1^2$). Therefore $E$ is polar precisely when it is $(1,2)$-polar. In this discussion polarity always means that Brownian motion meets the set at some strictly positive time, and the polar sets are the same whether one uses a fixed finite horizon $T>0$ or the whole half-line $(0,\infty)$."""),
    ],
    "Bessel/IsBrownianPolar": [
        _box(8, r"""Definition 2.8 and the following paragraph""",
             r"""Following [Fuk93], Brownian polarity is defined probabilistically as follows:

**Definition 2.8 (Polar set).** A subset $E\subset\mathbb R^d$ is polar if
$$
\mathbb P_x\big(B(t)\in E\text{ for some }t>0\big)=0,\qquad \forall x\in\mathbb R^d.
$$

When the set is Borel, it is polar for Brownian motion exactly when its capacity for the Dirichlet form of Brownian motion vanishes ([FOT11, Theorem 4.2.1 and Section 4.2]), and that happens exactly when its Bessel $(1,2)$-capacity vanishes. Indeed, the $1$-resolvent kernel of Brownian motion differs from $g_2=g_1*g_1$ only by multiplication by a positive constant and a rescaling of the space variable; each kernel is bounded above and below by constant multiples of the other near $0$, and both stay bounded away from $0$, so the dual description of Bessel capacity ([AH96, Sections 2.5--2.6]) shows that the energy capacity built from the resolvent kernel and $B_{1,2}$ vanish on precisely the same sets (equivalently, on $W^{1,2}(\mathbb R^d)$ the norm induced by the Brownian Dirichlet form is equivalent to the norm of $\mathcal L_1^2$). Therefore $E$ is polar precisely when it is $(1,2)$-polar. Polarity always means that Brownian motion meets the set at some strictly positive time, and the polar sets do not change if hitting is only considered up to a finite time horizon."""),
    ],
    "Bessel/NonnegPotential": [
        _box(7, r"""Section 2.2, the convolution $g_\alpha\star f$""",
             r"""For any $1\leq p\leq\infty$ and $f\in L^p(\mathbb R^d)$, the convolution $g_\alpha\star f$ belongs to $L^p(\mathbb R^d)$ by Young's inequality:
$$
\|g_\alpha\star f\|_{L^p(\mathbb R^d)}\leq \|g_\alpha\|_{L^1(\mathbb R^d)}\|f\|_{L^p(\mathbb R^d)}.
$$"""),
    ],
    "Bessel/NonnegPotentialBasic": [
        _box(8, r"""Definition 2.7""",
             r"""**Definition 2.7 (Bessel capacity).** Given $1\leq p<\infty$ and $\alpha>0$, the Bessel $(\alpha,p)$-capacity of a subset $E\subset\mathbb R^d$ is
$$
B_{\alpha,p}(E):=\inf\{\,\|h\|_{L^p}^p:\, g_\alpha\star h\geq 1_E,\; h\geq 0\,\}.
$$
A subset $E$ with $B_{\alpha,p}(E)=0$ is termed $(\alpha,p)$-polar."""),
    ],
    "Bessel/SecondMoment": [
        _box(8, r"""Section 2.2, polarity and $B_{1,2}$-capacity""",
             r"""When $E\subset\mathbb R^d$ is a Borel set, $E$ is polar for Brownian motion exactly when its capacity for the Dirichlet form of Brownian motion vanishes ([FOT11, Theorem 4.2.1 and Section 4.2]); and that happens exactly when its Bessel $(1,2)$-capacity vanishes. The reason is that the $1$-resolvent kernel of Brownian motion differs from $g_2=g_1*g_1$ only by multiplication by a constant and a rescaling of the space variable. Each of these two kernels is bounded above and below by constant multiples of the other near the origin, and both stay bounded away from the origin; hence the dual description of Bessel capacity ([AH96, Sections 2.5--2.6]) shows that the energy capacity built from the resolvent kernel and $B_{1,2}$ vanish on precisely the same sets (equivalently, on $W^{1,2}(\mathbb R^d)$ the norm induced by the Brownian Dirichlet form is equivalent to the norm of $\mathcal L_1^2$). Therefore $E$ is polar precisely when it is $(1,2)$-polar. In this discussion polarity always means that Brownian motion meets the set at some strictly positive time, and the polar sets are the same whether one uses a fixed finite horizon $T>0$ or the whole half-line $(0,\infty)$."""),
    ],
    "Bessel/Theorem26": [
        _box(8, r"""Theorem 2.6""",
             r"""**Theorem 2.6 ([Ste70]).** For every integer $k\geq 1$ and every $1<p<\infty$, the Bessel potential space and Sobolev space coincide:
$$
\mathcal L_k^p(\mathbb R^d)=W^{k,p}(\mathbb R^d),
$$
meaning that a function lies in $\mathcal L_k^p(\mathbb R^d)$ if and only if it lies in $W^{k,p}(\mathbb R^d)$, with equivalent norms $\|\cdot\|_{\mathcal L_k^p(\mathbb R^d)}$ and $\|\cdot\|_{W^{k,p}(\mathbb R^d)}$."""),
    ],
    "Bessel/Theorem26Steps": [
        _box(8, r"""Theorem 2.6""",
             r"""**Theorem 2.6 ([Ste70]).** For every integer $k\geq 1$ and every $1<p<\infty$, the Bessel potential space and Sobolev space coincide:
$$
\mathcal L_k^p(\mathbb R^d)=W^{k,p}(\mathbb R^d),
$$
meaning that a function lies in $\mathcal L_k^p(\mathbb R^d)$ if and only if it lies in $W^{k,p}(\mathbb R^d)$, with equivalent norms $\|\cdot\|_{\mathcal L_k^p(\mathbb R^d)}$ and $\|\cdot\|_{W^{k,p}(\mathbb R^d)}$."""),
    ],
    "Bessel/Theorem29": [
        _box(8, r"""Theorem 2.9""",
             r"""As a consequence of [BH93, Corollary 4]:

**Theorem 2.9 ([BH93]).** For every $k\in\mathbb N$ and $1<p<\infty$, any function $F\in W^{k,p}(\mathbb R^d)$ has a $(k,p)$-polar set of non-Lebesgue points."""),
    ],
    "Bessel/Theorem29Steps": [
        _box(8, r"""Theorem 2.9""",
             r"""As a consequence of [BH93, Corollary 4]:

**Theorem 2.9 ([BH93]).** For every $k\in\mathbb N$ and $1<p<\infty$, any function $F\in W^{k,p}(\mathbb R^d)$ has a $(k,p)$-polar set of non-Lebesgue points."""),
    ],
    "Bessel/WienerLawExists": [
        _box(8, r"""Section 2.2, the law $\mathbb P_x$ of Brownian motion""",
             r"""Let $\Omega:=C([0,T],\mathbb R^d)$ be canonical path space, let $B$ be the coordinate process on $\Omega$, and let $\mathbb P_x$ denote the Wiener measure for Brownian motion started at $x\in\mathbb R^d$."""),
    ],
    "Bessel/Young": [
        _box(7, r"""Section 2.2, the convolution bound""",
             r"""For any $1\leq p\leq\infty$ and $f\in L^p(\mathbb R^d)$, the convolution $g_\alpha\star f$ belongs to $L^p(\mathbb R^d)$ by Young's inequality:
$$
\|g_\alpha\star f\|_{L^p(\mathbb R^d)}\leq \|g_\alpha\|_{L^1(\mathbb R^d)}\|f\|_{L^p(\mathbb R^d)}.
$$"""),
    ],
    "Main/BalancedPartitions": [
        _box(22, r"""Assumption 1, eq. (27)""",
             r"""**Assumption 1 (Balanced partitions).** The partition sequence $\pi$ satisfies
$$M_1:=\sup_n\frac{|\pi_n|}{|\underline\pi_n|}<\infty,
\qquad |\underline\pi_n|:=\min_i\Delta t_i^n.\tag{27}$$"""),
    ],
    "Main/Corollary53": [
        _box(19, r"""Corollary 5.3""",
             r"""**Corollary 5.3.** Suppose $\pi$ satisfies (16) and let $F\in W^{2,p}(\mathbb R^d)\cap W^{2,1}(\mathbb R^d)$ for some $1<p<\infty$. Then one can find a polar set $E_F\subset\mathbb R^d$ such that for every $x\notin E_F$, $F\in W^2_{B,\pi}$ holds $\mathbb P_x$-almost surely. Specifically, for every $x\notin E_F$ there is a measurable event $A_x\in\mathcal B(\Omega)$ with $\mathbb P_x(A_x)=1$ on which the standard mollifications $F_m=\eta_m*F$ satisfy (8), using the precise representative (3) for $F$. Moreover, on $A_x$,
$$\mathcal T_{B,\pi}(\nabla^2 F)=\nabla^2 F\quad\text{in }L^1(\mu_B^T),\tag{21}$$
where the right-hand side may be computed with any Borel representative of the weak Hessian that takes only finite values."""),
    ],
    "Main/Corollary53Mollify": [
        _box(20, r"""proof of Corollary 5.3, the mollification estimates""",
             r"""The Lebesgue differentiation theorem gives $u_m\to 0$ almost everywhere on $\mathbb R^d$, whence $u_m(B(s))\to 0$ for Lebesgue-almost every $s$ almost surely. In addition,
$$
u_m\leq C M(|\nabla^2 F|)+|\nabla^2 F|=:G\quad\text{a.e.},
$$
where $G\in L^p(\mathbb R^d)$ by the Hardy--Littlewood maximal theorem."""),
    ],
    "Main/Corollary53Steps": [
        _box(19, r"""proof of Corollary 5.3""",
             r"""*Proof outline.* By Theorem 2.9, the non-Lebesgue points of $F$ form a $(2,p)$-polar set, which is $(1,2)$-polar by [AM71, Theorem 1] because $2p>2$. For starting points outside this polar set, Brownian motion almost surely avoids it at all times $t\in[0,T]$, so $F_m(B(t))\to F(B(t))$ for all $t\in[0,T]$ and the precise representative takes finite values at every point of the path.

Put $u_m:=|\nabla^2 F_m-\nabla^2 F|\in L^p\cap L^1$. Theorem 5.2 yields, outside a polar set formed as a countable union,
$$\|\nabla^2 F_m-\nabla^2 F\|_{W^0_{B,\pi}}=d\int_0^T u_m(B(s))\,ds,\qquad m\geq 1,\tag{22}$$
almost surely. By Lebesgue differentiation, $u_m\to 0$ a.e. on $\mathbb R^d$ and thus $u_m(B(s))\to 0$ for a.e. $s$, almost surely. Furthermore,
$$
u_m\leq C M(|\nabla^2 F|)+|\nabla^2 F|=:G\quad\text{a.e.},
$$
with $G\in L^p(\mathbb R^d)$ by the maximal inequality. Applying Lemma A.1 to $G^p$ gives $\mathbb E_x\int_0^T G^p(B(s))\,ds<\infty$ outside a polar set, so the dominated convergence theorem yields $\int_0^T u_m(B(s))\,ds\to 0$ almost surely, proving (8). Because $\mu_B^T=d\int_0^T\delta_{B(s)}\,ds$, uniqueness in Theorem 5.1 then yields (21); the choice of representative does not matter, because for any given set of Lebesgue measure zero, Brownian motion almost surely spends only a null amount of time in it."""),
    ],
    "Main/Definition43Subspace": [
        _box(13, r"""after Definition 4.3""",
             r"""Because the finite-limit convention (3) is linear wherever the limits exist and the $W^0_{\omega,\pi}$ seminorm satisfies the triangle inequality, $W^2_{\omega,\pi}$ is a linear subspace of $W^{2,1}(\mathbb R^d)$. Every $F\in W^2_{\omega,\pi}$ satisfies $\|\nabla^2 F\|_{W^0_{\omega,\pi}}<\infty$, as the approximating smooth Hessians are bounded and the discrete occupation measures have uniformly bounded total mass. No pointwise representative of $\nabla F$ or $\nabla^2 F$ along the range of $\omega$ is needed.

Rather than being the image of a classical trace map, $W^2_{\omega,\pi}$ acts as a Sobolev trace domain along $(\omega,\pi)$: it consists of those Sobolev functions whose path values and second-order quadratic-variation occupation contributions are consistently determined by smooth approximation. Clearly
$$
C_b^2(\mathbb R^d)\cap W^{2,1}(\mathbb R^d)\subset W^2_{\omega,\pi}.
$$"""),
    ],
    "Main/DoobL2": [
        _box(21, r"""proof of Proposition 5.4, the $L^2$ isometry for stopped martingales""",
             r"""If a sequence of continuous local martingales starting at $0$ converges to $0$ uniformly in probability, then their quadratic variations at time $T$ converge to $0$ in probability as well—for instance, by stopping upon first reaching level $\varepsilon$ in absolute value and applying the $L^2$ Itô isometry to the resulting bounded stopped martingales."""),
    ],
    "Main/IsItoIntegral": [
        _box(20, r"""proof of Proposition 5.4, the smooth Itô martingales""",
             r"""To prove stochastic integrability of $\nabla F$ and identify the pathwise integral, introduce the smooth Itô martingales
$$
J_m(t)=\int_0^t\nabla F_m(B(s))\,dB(s).
$$
Because the second-order term in both the stochastic and pathwise Itô formulas for $F_m$ equals $\frac12\int_0^t\Delta F_m(B(s))\,ds$, the two formulas agree simultaneously for all $m$ and $t$ on a single full-probability event; Theorem 5.1 therefore implies that $J_m(t)$ converges almost surely for every $t$ to the pathwise integral."""),
    ],
    "Main/IsL2ItoIntegral": [
        _box(20, r"""proof of Proposition 5.4, the smooth Itô martingales""",
             r"""To verify stochastic integrability of the weak gradient and match it with the pathwise integral, set
$$
J_m(t)=\int_0^t\nabla F_m(B(s))\,dB(s).
$$"""),
    ],
    "Main/IsProgressive": [
        _box(21, r"""proof of Proposition 5.4, the Brownian filtration""",
             r"""By the weak $L^1$ Doob maximal inequality, $J_m$ converges uniformly in probability to the martingale $J(t)=\mathbb E_x[Y\mid\mathcal F_t]$ where $(\mathcal F_t)$ is the usual augmentation of the filtration generated by Brownian motion."""),
    ],
    "Main/ItoL2Theory": [
        _box(21, r"""proof of Proposition 5.4, the classical Itô formula for $F_m$""",
             r"""To identify the limit as a stochastic Itô integral, apply the classical Itô formula to $F_m$ at time $T$:
$$
J_m(T)=F_m(B(T))-F_m(x)-\frac12\int_0^T\Delta F_m(B(s))\,ds.
$$"""),
    ],
    "Main/ItoRiemannSum": [
        _box(21, r"""proof of Proposition 5.4, stochastic and pathwise integrals of $F_m$""",
             r"""On a single full-probability event, for all $m$ and all $t\in[0,T]$, the stochastic and pathwise Itô formulas for $F_m$ agree because both have second-order term $\frac12\int_0^t\Delta F_m(B(s))\,ds$. Hence Theorem 5.1 implies that $J_m(t)$ converges almost surely for every $t$ to the pathwise integral."""),
    ],
    "Main/MeshSummability": [
        _box(18, r"""eq. (16)""",
             r"""For $1<p<\infty$, set $r=\min(p,2)$ and impose the mesh summability hypothesis
$$\sum_{n\geq1}|\pi_n|^{r-1}<\infty.\tag{16}$$
In particular $\sum_n|\pi_n|<\infty$, which implies (Appendix B) that for every starting point $x$, Brownian paths lie in $Q^\pi([0,T];\mathbb R^d)$ with $[B]_\pi(t)=t I_d$ almost surely."""),
    ],
    "Main/PartitionEta": [
        _box(21, r"""proof of Proposition 5.4, stochastic and pathwise integrals of $F_m$""",
             r"""On a single full-probability event, for all $m$ and all $t\in[0,T]$, the stochastic and pathwise Itô formulas for $F_m$ agree because both have second-order term $\frac12\int_0^t\Delta F_m(B(s))\,ds$. Hence Theorem 5.1 implies that $J_m(t)$ converges almost surely for every $t$ to the pathwise integral."""),
    ],
    "Main/Proposition54": [
        _box(20, r"""Proposition 5.4""",
             r"""**Proposition 5.4.** Under the hypotheses of Corollary 5.3, there is a polar set $E\subset\mathbb R^d$ such that for every $x\notin E$, almost surely,
$$\int_0^T|\nabla F(B(s))|^2\,ds<\infty,\tag{23}$$
and simultaneously for every $t\in[0,T]$,
\begin{align*}
\int_0^t\nabla F(B(s))\,d^\pi B(s)&=\int_0^t\nabla F(B(s))\,dB(s),\tag{24}\\
[\nabla F(B),B]_\pi(t)&=\int_0^t\Delta F(B(s))\,ds,\tag{25}\end{align*}
with $\Delta F$ the weak Laplacian. In particular,
$$F(B(t))-F(B(0))=\int_0^t\nabla F(B(s))\,dB(s)+\frac12\int_0^t\Delta F(B(s))\,ds.\tag{26}$$
Any finite-valued Borel representatives may be chosen for $\nabla F$ and $\Delta F$, while $F$ is evaluated via its precise representative (3)."""),
    ],
    "Main/Proposition54Steps": [
        _box(20, r"""proof of Proposition 5.4, eq. (25)""",
             r"""With $F_m$ the smooth mollifications from Corollary 5.3, combining the Stieltjes trace identity (13), the trace identification (21), and $[B]_\pi(t)=t I_d$ directly yields (25); in particular, (22) implies uniform convergence of $\int_0^t\Delta F_m(B(s))\,ds$ to $\int_0^t\Delta F(B(s))\,ds$."""),
    ],
    "Main/Proposition54Stochastic": [
        _box(20, r"""proof of Proposition 5.4, the smooth Itô martingales""",
             r"""To establish stochastic integrability of $\nabla F$ and identify the pathwise integral, consider the smooth Itô martingales
$$
J_m(t)=\int_0^t\nabla F_m(B(s))\,dB(s).
$$
Since both the stochastic and pathwise Itô formulas for $F_m$ share the second-order term $\frac12\int_0^t\Delta F_m(B(s))\,ds$, they coincide on one full-probability event for all $m$ and $t$, so Theorem 5.1 gives almost-sure convergence of $J_m(t)$ to the pathwise integral for every $t$.

Next, apply the classical Itô formula at $t=T$:
$$
J_m(T)=F_m(B(T))-F_m(x)-\frac12\int_0^T\Delta F_m(B(s))\,ds.
$$
Because $F_m\to F$ in $L^1(\mathbb R^d)$ and the heat kernel $p_T$ is bounded, $F_m(B(T))\to F(B(T))$ in $L^1(\mathbb P_x)$; moreover $F_m(x)\to F(x)$ outside the polar set of Corollary 5.3. From the proof of Corollary 5.3, $|\nabla^2 F_m-\nabla^2 F|\leq G\in L^p$ with $\mathbb E_x\int_0^T G^p(B(s))\,ds<\infty$ outside a polar set, so the dominated convergence theorem on $[0,T]\times\Omega$ yields
$$
\mathbb E_x\int_0^T|\Delta F_m-\Delta F|(B(s))\,ds\longrightarrow 0.
$$
Lemma A.1 gives $\mathbb E_x\int_0^T|\Delta F(B(s))|\,ds<\infty$ outside a polar set. Therefore $J_m(T)$ converges in $L^1(\mathbb P_x)$ to
$$
Y=F(B(T))-F(x)-\frac12\int_0^T\Delta F(B(s))\,ds.
$$"""),
    ],
    "Main/Proposition55": [
        _box(22, r"""Proposition 5.5""",
             r"""**Proposition 5.5.** Assume the hypotheses of Corollary 5.3 together with Assumption 1 on the partition sequence $\pi$. Fix a finite-valued Borel representative of $\nabla F$ that coincides with its precise representative at every Lebesgue point, and set
\begin{align*}
S_n(t)&:=\sum_{t_{i+1}^n\leq t}\nabla F(b_i^n)\cdot\Delta_i^n B,\\
C_n(t)&:=\sum_{t_{i+1}^n\leq t}\big(\nabla F(b_{i+1}^n)-\nabla F(b_i^n)\big)\cdot\Delta_i^n B.
\end{align*}
Then there is a polar set $E\subset\mathbb R^d$ such that for every $x\notin E$, almost surely,
\begin{align*}
\sup_{0\leq t\leq T}\left|S_n(t)-\int_0^t\nabla F(B(s))\,d^\pi B(s)\right|&\longrightarrow0,\tag{28}\\
\sup_{0\leq t\leq T}\left|C_n(t)-[\nabla F(B),B]_\pi(t)\right|&\longrightarrow0.\tag{29}\end{align*}
For each choice of finite-valued Borel representative, the almost-sure limits are independent of the representative. Here both sums run over completed partition intervals."""),
    ],
    "Main/Proposition55Covariation": [
        _box(23, r"""proof of Proposition 5.5, Taylor remainder and covariation sums""",
             r"""For a function $H$, introduce the Taylor-remainder sums
$$
R_n(H,t):=\sum_{t_{i+1}^n\leq t}\big(H(b_{i+1}^n)-H(b_i^n)-\nabla H(b_i^n)\cdot\Delta_i^n B\big),
$$
and let $C_n(H,t)$ denote the associated covariation sums. For each smooth mollification $F_m$, Taylor's theorem, uniform continuity of $\nabla^2 F_m$ on compact sets, and $[B]_\pi(t)=t I_d$ yield, uniformly for $t\in[0,T]$,
\begin{align*}
R_n(F_m,t)&\longrightarrow \frac12\int_0^t\Delta F_m(B(s))\,ds,\\
C_n(F_m,t)&\longrightarrow\int_0^t\Delta F_m(B(s))\,ds,
\end{align*}
using step-function approximation of continuous integrands together with uniform convergence of the quadratic variation sums. Combining these with the preceding remainder bounds gives
$$
\lim_{m\to\infty}\limsup_{n\to\infty}\sup_{t\leq T}\big(|R_n(H_m,t)|+|C_n(H_m,t)|\big)=0.
$$
Since (22) yields uniform convergence of $\int_0^t\Delta F_m(B(s))\,ds$ to $\int_0^t\Delta F(B(s))\,ds$, it follows that $R_n(F,\cdot)$ and $C_n(F,\cdot)$ converge uniformly to $\frac12\int_0^\cdot\Delta F(B(s))\,ds$ and $\int_0^\cdot\Delta F(B(s))\,ds$, respectively; combining the latter with (25) establishes (29). Setting $\tau_n(t):=\max\{t_i^n:t_i^n\leq t\}$, we have
$$
S_n(t)=F(B(\tau_n(t)))-F(B(0))-R_n(F,t).
$$"""),
    ],
    "Main/Proposition55Steps": [
        _box(22, r"""proof of Proposition 5.5, endpoint control (30)""",
             r"""For every index $i\geq 1$, applying Theorem 2.3 in both endpoint directions yields
\begin{align*}
|H_m(b_{i+1}^n)-H_m(b_i^n)-\nabla H_m(b_i^n)\cdot\Delta_i^n B|
&\leq C_d |\Delta_i^n B|^2\big(g_m(b_i^n)+g_m(b_{i+1}^n)\big),\\
|\big(\nabla H_m(b_{i+1}^n)-\nabla H_m(b_i^n)\big)\cdot\Delta_i^n B|
&\leq 2C_d |\Delta_i^n B|^2\big(g_m(b_i^n)+g_m(b_{i+1}^n)\big).
\end{align*}
Because $g_m\in L^p(\mathbb R^d)$, Lemma C.1 supplies a polar set such that, for every $m$ and every starting point outside it, almost surely,
$$\limsup_n\sum_{i\geq1}|\Delta_i^n B|^2\big(g_m(b_i^n)+g_m(b_{i+1}^n)\big)\leq C\int_0^T g_m(B(s))\,ds.\tag{30}$$
Since $\|g_m\|_{L^p}\to 0$, extract a deterministic subsequence for which $G:=\sum_m g_m\in L^p(\mathbb R^d)$; Lemma A.1 applied to $G^p$ and Hölder's inequality yield $\int_0^T G(B(s))\,ds<\infty$ almost surely outside a polar set, so the right-hand side of (30) vanishes along this subsequence.

The initial interval $i=0$ is handled separately because $x=b_0^n$ might fail to be a Lebesgue point of $\nabla F$. For fixed $m$, path continuity of $H_m(B(\cdot))$ and finiteness of $\nabla H_m(x)$ make the first-order Taylor remainder based at the left endpoint tend to $0$ as $n\to\infty$. Applying the second estimate of Theorem 2.1 with the gradient taken at $b_1^n$ together with Lemma 2.2 at $b_1^n$ gives
\begin{align*}
&|H_m(x)-H_m(b_1^n)+\nabla H_m(b_1^n)\cdot\Delta_0^n B|\\
&\qquad\leq C_d\int_{Q_0^n}\frac{|\nabla^2 H_m(z)|}{|z-x|^{d-2}}\,dz+C_d|\Delta_0^n B|^2 g_m(b_1^n).
\end{align*}
Here the integral vanishes as $n\to\infty$ because $Q_0^n\subset B(x,|\Delta_0^n B|)$ contracts to $\{x\}$ while Lemma A.1 makes $|\nabla^2 H_m(z)|\nu(|z-x|)$ integrable outside a polar set (with the order-$2$ kernel dominated by a constant multiple of $\nu$ on small balls); the second term tends to $0$ because, by (20), the nonnegative right-endpoint sums for $g_m$ converge uniformly in $t$ to a limit that is continuous in $t$ and equals $0$ at $t=0$. Summing the two first-interval Taylor remainders bounds the $i=0$ covariation increment, which therefore also converges to $0$."""),
    ],
    "Main/Remark56": [
        _box(24, r"""Remark 5.6""",
             r"""**Remark 5.6.** Balancedness of $\pi$ enters the proof of Proposition 5.5 solely to handle the left-endpoint terms in (30); indeed, the weaker bound $\sup_{n,\,i\geq 1}\Delta t_i^n/\Delta t_{i-1}^n<\infty$ already suffices, with no requirement on the ratios of consecutive mesh sizes. Neither condition is needed for the right-endpoint sums or for the generalized integral of Proposition 5.4."""),
    ],
    "Main/SmoothItoAt": [
        _box(18, r"""proof of Theorem 5.1, the smooth pathwise Itô formula""",
             r"""By the smooth pathwise Itô formula applied to each $F_m$,
$$
\int_0^t\nabla F_m(\omega(s))\,d^\pi\omega(s)=F_m(\omega(t))-F_m(\omega(0))-\frac12[\nabla F_m(\omega),\omega]_\pi(t).
$$"""),
    ],
    "Main/SuccessiveRatioBound": [
        _box(28, r"""Lemma C.1, the ratio $M_2$""",
             r"""Assume $1<p<\infty$, let $\pi$ satisfy (16) with $r=\min(p,2)$, and assume
$$
M_2:=\sup_{n,\,1\leq i<m(n)}\frac{\Delta t_i^n}{\Delta t_{i-1}^n}<\infty.
$$"""),
    ],
    "Main/Theorem51": [
        _box(17, r"""Theorem 5.1""",
             r"""**Theorem 5.1 (Pathwise integration and weak change-of-variable formula).** Suppose $\omega\in Q^\pi([0,T];\mathbb R^d)$ satisfies (6) and $F\in W^2_{\omega,\pi}$. Given any approximating sequence $(F_m)_{m\geq 1}$ as in Definition 4.3, there is a unique element
$$
\mathcal T_{\omega,\pi}(\nabla^2 F)\in L^1(\mu_\omega^T;\mathbb S^d)
$$
(where $\mathbb S^d$ is the space of symmetric $d\times d$ matrices) fulfilling
$$\nabla^2 F_m\longrightarrow\mathcal T_{\omega,\pi}(\nabla^2 F)\quad\text{in }L^1(\mu_\omega^T).\tag{9}$$
This weak-Hessian trace does not depend on the choice of $(F_m)$ and obeys the norm identity
$$\|\mathcal T_{\omega,\pi}(\nabla^2 F)\|_{L^1(\mu_\omega^T)}=\|\nabla^2 F\|_{W^0_{\omega,\pi}}.\tag{10}$$
Moreover, for each $t\in[0,T]$, both limits
\begin{align*}
\int_0^t\nabla F(\omega(s))\,d^\pi\omega(s)
&:=\lim_{m\to\infty}\int_0^t\nabla F_m(\omega(s))\,d^\pi\omega(s),\tag{11}\\
[\nabla F(\omega),\omega]_\pi(t)
&:=\lim_{m\to\infty}[\nabla F_m(\omega),\omega]_\pi(t)\tag{12}\end{align*}
exist, and neither limit depends on which approximating sequence is used. Moreover, the convergence in (12) takes place in the total variation norm on $[0,T]$, and the covariation has the Stieltjes representation
$$[\nabla F(\omega),\omega]_\pi(t)=\int_0^t
\left\langle\mathcal T_{\omega,\pi}(\nabla^2 F)(\omega(s)),d[\omega]_\pi(s)\right\rangle,\tag{13}$$
so $[\nabla F(\omega),\omega]_\pi$ is continuous, of finite variation, and vanishes at $t=0$. Finally, the change-of-variable identity holds:
$$F(\omega(t))-F(\omega(0))=\int_0^t\nabla F(\omega(s))\,d^\pi\omega(s)+\frac12[\nabla F(\omega),\omega]_\pi(t).\tag{14}$$"""),
    ],
    "Main/Theorem51CovariationBound": [
        _box(18, r"""proof of Theorem 5.1, the covariation bound""",
             r"""Because the matrix measure $d[\omega]_\pi$ is positive semidefinite, it has a Radon--Nikodym derivative $A_\omega(s)$ with respect to $d\operatorname{tr}[\omega]_\pi$ that is positive semidefinite of trace $1$ almost everywhere for $d\operatorname{tr}[\omega]_\pi$. Thus the right-hand side of (13) means
$$
\int_0^t\langle\mathcal T_{\omega,\pi}(\nabla^2 F)(\omega(s)),A_\omega(s)\rangle\,d\operatorname{tr}[\omega]_\pi(s),
$$
which does not depend on the $\mu_\omega^T$-representative of $\mathcal T_{\omega,\pi}(\nabla^2 F)$. By Proposition 3.1 and $|A_\omega|\leq 1$, the total variation on $[0,T]$ of the difference between $[\nabla F_m(\omega),\omega]_\pi$ and this integral is at most
$$
\|\nabla^2 F_m-\mathcal T_{\omega,\pi}(\nabla^2 F)\|_{L^1(\mu_\omega^T)},
$$
which converges to $0$ as $m\to\infty$."""),
    ],
    "Main/Theorem51Steps": [
        _box(17, r"""proof of Theorem 5.1""",
             r"""*Proof outline.* Whenever $h$ is continuous on $\mathbb R^d$, Lemma 4.2 implies
$$\|h\|_{W^0_{\omega,\pi}}=\int_{\mathbb R^d}|h(z)|\,d\mu_\omega^T(z),\tag{15}$$
because all measures $L_\omega^{\pi_n}(z)\,dz$ are supported inside a single compact set. Evaluating (15) at $\nabla^2 F_m-\nabla^2 F_k$ gives
\begin{align*}
\|\nabla^2 F_m-\nabla^2 F_k\|_{L^1(\mu_\omega^T)}
&=\|\nabla^2 F_m-\nabla^2 F_k\|_{W^0_{\omega,\pi}}\\
&\leq\|\nabla^2 F_m-\nabla^2 F\|_{W^0_{\omega,\pi}}
+\|\nabla^2 F_k-\nabla^2 F\|_{W^0_{\omega,\pi}},
\end{align*}
which vanishes as $m,k\to\infty$ by (8). Completeness of $L^1(\mu_\omega^T;\mathbb S^d)$ yields (9); applying the same bound to two approximating sequences proves uniqueness of the limit, and the reverse triangle inequality for $\|\cdot\|_{W^0_{\omega,\pi}}$ together with (15) gives (10).

Next, the positive semidefinite matrix measure $d[\omega]_\pi$ has a $d\operatorname{tr}[\omega]_\pi$-a.e. positive semidefinite Radon--Nikodym derivative $A_\omega(s)$ of trace $1$, defining the right-hand side of (13) as
$$
\int_0^t\langle\mathcal T_{\omega,\pi}(\nabla^2 F)(\omega(s)),A_\omega(s)\rangle\,d\operatorname{tr}[\omega]_\pi(s),
$$
independently of the $\mu_\omega^T$-representative of the trace. Proposition 3.1 and $|A_\omega|\leq 1$ bound the total variation of the error between $[\nabla F_m(\omega),\omega]_\pi$ and this integral by $\|\nabla^2 F_m-\mathcal T_{\omega,\pi}(\nabla^2 F)\|_{L^1(\mu_\omega^T)}\to 0$, proving (12) and (13); continuity follows because $d\operatorname{tr}[\omega]_\pi$ is atomless. Finally, the smooth pathwise Itô formula
$$
\int_0^t\nabla F_m(\omega(s))\,d^\pi\omega(s)=F_m(\omega(t))-F_m(\omega(0))-\frac12[\nabla F_m(\omega),\omega]_\pi(t)
$$
yields (11), (14), and sequence-independence upon letting $m\to\infty$ via (8) and (12)."""),
    ],
    "Main/Theorem51Trace": [
        _box(17, r"""proof of Theorem 5.1, the trace of the weak Hessian""",
             r"""For any continuous $h$ on $\mathbb R^d$, Lemma 4.2 gives
$$\|h\|_{W^0_{\omega,\pi}}=\int_{\mathbb R^d}|h(z)|\,d\mu_\omega^T(z),\tag{15}$$
since the measures $L_\omega^{\pi_n}(z)\,dz$ share a common compact support. Applying (15) to $\nabla^2 F_m-\nabla^2 F_k$ yields
\begin{align*}
\|\nabla^2 F_m-\nabla^2 F_k\|_{L^1(\mu_\omega^T)}
&=\|\nabla^2 F_m-\nabla^2 F_k\|_{W^0_{\omega,\pi}}\\
&\leq\|\nabla^2 F_m-\nabla^2 F\|_{W^0_{\omega,\pi}}
+\|\nabla^2 F_k-\nabla^2 F\|_{W^0_{\omega,\pi}},
\end{align*}
which tends to $0$ by (8). Completeness of $L^1(\mu_\omega^T;\mathbb S^d)$ gives (9), comparing two approximating sequences establishes independence of the sequence, and the reverse triangle inequality with (15) proves (10)."""),
    ],
    "Main/Theorem52": [
        _box(19, r"""Theorem 5.2""",
             r"""**Theorem 5.2 (Convergence of weighted occupation measures).** Fix $1<p<\infty$, set $r=\min(p,2)$, and assume $\pi$ satisfies (16). For every finite-valued function $h\in L^p_{\rm loc}(\mathbb R^d)$, one can find a polar set $E_h\subset\mathbb R^d$ such that for all starting points $x\notin E_h$, almost surely under $\mathbb P_x$,
$$\sup_{0\leq t\leq T}\left|\sum_{t_{i+1}^n\leq t}\int_{\mathbb R^d} h(z)L_B^{n,i}(z)\,dz-d\int_0^t h(B(s))\,ds\right|\longrightarrow 0.\tag{17}$$
As a consequence,
$$\|h\|_{W^0_{B,\pi}}=d\int_0^T|h(B(s))|\,ds<\infty.\tag{18}$$
Moreover, on the same full-probability event (after enlarging $E_h$ if needed), both right-endpoint sums converge uniformly in $t\in[0,T]$:
\begin{align*}
\sum_{t_{i+1}^n\leq t}\Delta t_i^n h(b_{i+1}^n)&\longrightarrow\int_0^t h(B(s))\,ds,\tag{19}\\
\sum_{t_{i+1}^n\leq t}|\Delta_i^n B|^2 h(b_{i+1}^n)&\longrightarrow d\int_0^t h(B(s))\,ds.\tag{20}\end{align*}"""),
    ],
    "Main/Theorem52Original": [
        _box(19, r"""Theorem 5.2""",
             r"""**Theorem 5.2 (Convergence of weighted occupation measures).** Fix $1<p<\infty$, set $r=\min(p,2)$, and assume $\pi$ satisfies (16). For every finite-valued function $h\in L^p_{\rm loc}(\mathbb R^d)$, one can find a polar set $E_h\subset\mathbb R^d$ such that for all starting points $x\notin E_h$, almost surely under $\mathbb P_x$,
$$\sup_{0\leq t\leq T}\left|\sum_{t_{i+1}^n\leq t}\int_{\mathbb R^d} h(z)L_B^{n,i}(z)\,dz-d\int_0^t h(B(s))\,ds\right|\longrightarrow 0.\tag{17}$$
As a consequence,
$$\|h\|_{W^0_{B,\pi}}=d\int_0^T|h(B(s))|\,ds<\infty.\tag{18}$$
Moreover, on the same full-probability event (after enlarging $E_h$ if needed), both right-endpoint sums converge uniformly in $t\in[0,T]$:
\begin{align*}
\sum_{t_{i+1}^n\leq t}\Delta t_i^n h(b_{i+1}^n)&\longrightarrow\int_0^t h(B(s))\,ds,\tag{19}\\
\sum_{t_{i+1}^n\leq t}|\Delta_i^n B|^2 h(b_{i+1}^n)&\longrightarrow d\int_0^t h(B(s))\,ds.\tag{20}\end{align*}"""),
    ],
    "Main/WeakCovariation": [
        _box(17, r"""Theorem 5.1, eqs. (12)–(13)""",
             r"""For each $t\in[0,T]$, the limits
\begin{align*}
\int_0^t\nabla F(\omega(s))\,d^\pi\omega(s)
&:=\lim_{m\to\infty}\int_0^t\nabla F_m(\omega(s))\,d^\pi\omega(s),\tag{11}\\
[\nabla F(\omega),\omega]_\pi(t)
&:=\lim_{m\to\infty}[\nabla F_m(\omega),\omega]_\pi(t)\tag{12}\end{align*}
exist, and do not depend on which approximating sequence $(F_m)$ is used; moreover, (12) converges in total variation on $[0,T]$ and satisfies the Stieltjes representation
$$[\nabla F(\omega),\omega]_\pi(t)=\int_0^t
\left\langle\mathcal T_{\omega,\pi}(\nabla^2 F)(\omega(s)),d[\omega]_\pi(s)\right\rangle.\tag{13}$$"""),
    ],
    "Main/WeakPathwiseIntegral": [
        _box(17, r"""Theorem 5.1, eq. (11)""",
             r"""For each $t\in[0,T]$, both limits
\begin{align*}
\int_0^t\nabla F(\omega(s))\,d^\pi\omega(s)
&:=\lim_{m\to\infty}\int_0^t\nabla F_m(\omega(s))\,d^\pi\omega(s),\tag{11}\\
[\nabla F(\omega),\omega]_\pi(t)
&:=\lim_{m\to\infty}[\nabla F_m(\omega),\omega]_\pi(t)\tag{12}\end{align*}
exist and do not depend on the approximating sequence $(F_m)$."""),
    ],
    "Occupation/ApproximatingSequence": [
        _box(13, r"""Definition 4.3, eq. (8)""",
             r"""There exists an approximating sequence $(F_m)_{m\geq 1}\subset C_b^2(\mathbb R^d)\cap W^{2,1}(\mathbb R^d)$ such that
$$\begin{aligned}
F_m(\omega(t))&\longrightarrow F(\omega(t)),\qquad t\in[0,T],\\
\|\nabla^2 F_m-\nabla^2 F\|_{W^0_{\omega,\pi}}&\longrightarrow 0.
\end{aligned}\tag{8}$$"""),
    ],
    "Occupation/DiscreteLocalTime": [
        _box(15, r"""Remark 4.5, discrete local times""",
             r"""**Remark 4.5 (One dimensional case).** In dimension $d=1$, the Definition 4.3 seminorm links directly to the discrete local times of Davis--Obłój--Siorpaes [DOS18]. Writing $\lambda_T^{n,+}$ for the discrete local time of $\omega$ along $\pi_n$ and $\lambda_T^{n,-}$ for that of the time-reversed path $\overleftarrow{\omega}(t):=\omega(T-t)$ along the reversed partition $\overleftarrow{\pi}_n$, one has (ignoring endpoint conventions)
$$
L_\omega^{\pi_n}(u)=\frac12\big(\lambda_T^{n,+}(u)+\lambda_T^{n,-}(u)\big).
$$
Specifically, on a single step from $a$ to $b$, the forward and time-reversed discrete local-time pieces equal $2|b-u|\mathbf{1}_{[a\wedge b,a\vee b)}(u)$ and $2|a-u|\mathbf{1}_{[a\wedge b,a\vee b)}(u)$, whose average is $|b-a|\mathbf{1}_{[a\wedge b,a\vee b)}(u)$, matching the $d=1$ increment density in $L_\omega^{\pi_n}$."""),
    ],
    "Occupation/DiscreteOccupationDensity": [
        _box(11, r"""Section 4.1, eq. (7)""",
             r"""Given a partition sequence $\pi_n=\{0=t_0^n<t_1^n<\dots<t_{m(n)}^n=T\}$ of $[0,T]$ and a continuous path $\omega\in C([0,T],\mathbb R^d)$ having finite quadratic variation $[\omega]_\pi$ along $\pi$ under (6), define—in analogy with one-dimensional discrete local-time approximations [Ber87, PP15, CD23, CP19, CJ24, DOS18] and motivated by the order-$2$ potential bound in Lemma 2.2—the $L^1(\mathbb R^d)$ discrete weighted occupation densities
$$L_\omega^{\pi_n}(x):=\sum_{i=0}^{m(n)-1}\underbrace{c_d\left(\frac{1}{|x-\omega(t_i^n)|^{d-2}}+\frac{1}{|x-\omega(t_{i+1}^n)|^{d-2}}\right)\mathbf{1}_{Q_i^n}(x)}_{L_\omega^{n,i}(x)},\tag{7}$$
taking $L_\omega^{n,i}\equiv 0$ whenever $\omega(t_{i+1}^n)=\omega(t_i^n)$. Here $Q_i^n:=\big\{x:\big|x-\frac{\omega(t_i^n)+\omega(t_{i+1}^n)}{2}\big|\leq \frac{|\omega(t_{i+1}^n)-\omega(t_i^n)|}{2}\big\}$ is the closed ball whose diameter is the increment, and the normalization constant
$$
c_d:=\left[\int_{B(0,1/2)}\left(\frac{1}{|x-\frac12 e_1|^{d-2}}+\frac{1}{|x+\frac12 e_1|^{d-2}}\right)\,dx\right]^{-1}=\frac{2}{|B(0,1)|}
$$
ensures by scaling that $\int_{\mathbb R^d}L_\omega^{n,i}(x)\,dx=|\omega(t_{i+1}^n)-\omega(t_i^n)|^2$ and therefore $\int_{\mathbb R^d}L_\omega^{\pi_n}(x)\,dx=\sum_{i=0}^{m(n)-1}|\omega(t_{i+1}^n)-\omega(t_i^n)|^2$."""),
    ],
    "Occupation/IncrementBall": [
        _box(11, r"""Section 4.1, the balls $Q^n_i$""",
             r"""The increment ball $Q_i^n$ is the closed ball with diameter $[\omega(t_i^n),\omega(t_{i+1}^n)]$:
$$
Q_i^n:=\left\{x:\left|x-\frac{\omega(t_i^n)+\omega(t_{i+1}^n)}{2}\right|\leq\frac{|\omega(t_{i+1}^n)-\omega(t_i^n)|}{2}\right\}.
$$"""),
    ],
    "Occupation/Lemma42": [
        _box(12, r"""Lemma 4.2""",
             r"""**Lemma 4.2.** Whenever $\omega\in Q^\pi([0,T],\mathbb R^d)$ satisfies (6), the densities $L_\omega^{\pi_n}$ converge weakly as measures to the weighted occupation measure $\mu_\omega^T$, defined on Borel sets $A\in\mathcal B(\mathbb R^d)$ by
$$
\mu_\omega^T(A):=\operatorname{tr}\int_0^T 1_A(\omega(t))\,d[\omega]_\pi(t).
$$
That is, for all $\phi\in C_c(\mathbb R^d)$,
$$
\int_{\mathbb R^d}\phi(x)L_\omega^{\pi_n}(x)\,dx\xrightarrow{n\to\infty}\int_{\mathbb R^d}\phi(x)\,d\mu_\omega^T(x)=\int_0^T\phi(\omega(s))\,d\operatorname{tr}[\omega]_\pi(s).
$$"""),
    ],
    "Occupation/OccupationConstant": [
        _box(11, r"""Section 4.1, the constant $c_d$""",
             r"""The dimensional normalization constant $c_d$ is set to
$$
c_d:=\left[\int_{B(0,1/2)}\left(\frac{1}{|x-\frac12 e_1|^{d-2}}+\frac{1}{|x+\frac12 e_1|^{d-2}}\right)\,dx\right]^{-1}=\frac{2}{|B(0,1)|},
$$
so homogeneity yields $\int_{\mathbb R^d}L_\omega^{n,i}(x)\,dx=|\omega(t_{i+1}^n)-\omega(t_i^n)|^2$ and $\int_{\mathbb R^d}L_\omega^{\pi_n}(x)\,dx=\sum_{i=0}^{m(n)-1}|\omega(t_{i+1}^n)-\omega(t_i^n)|^2$."""),
    ],
    "Occupation/OccupationSeminorm": [
        _box(13, r"""Section 4.2, the seminorm""",
             r"""Given a measurable scalar-, vector-, or matrix-valued function $h$, set
$$
\|h\|_{W^0_{\omega,\pi}}:=\limsup_{n\to\infty}\int_{\mathbb R^d}|h(x)|L_\omega^{\pi_n}(x)\,dx,
$$
using the Euclidean or Frobenius norm $|\cdot|$ as appropriate. This defines an extended-valued seminorm on Lebesgue a.e.-equivalence classes, and a genuine seminorm where it is finite."""),
    ],
    "Occupation/PathwiseSobolevSpace": [
        _box(13, r"""Definition 4.3""",
             r"""**Definition 4.3 (Pathwise Sobolev space $W^2_{\omega,\pi}$).** Given $\omega\in Q^\pi([0,T],\mathbb R^d)$ obeying (6), let $W^2_{\omega,\pi}$ consist of all $F\in W^{2,1}(\mathbb R^d)$ such that the precise representative (3) of $F$ exists and is finite at every point of the range $\omega([0,T])$, and there is a sequence $(F_m)_{m\geq 1}\subset C_b^2(\mathbb R^d)\cap W^{2,1}(\mathbb R^d)$ satisfying
$$\begin{aligned}
F_m(\omega(t))&\longrightarrow F(\omega(t)),\qquad t\in[0,T],\\
\|\nabla^2 F_m-\nabla^2 F\|_{W^0_{\omega,\pi}}&\longrightarrow 0.
\end{aligned}\tag{8}$$"""),
    ],
    "Occupation/Remark44": [
        _box(13, r"""Remark 4.4""",
             r"""**Remark 4.4 (Case of paths with weighted occupation density).** Suppose $\omega\in C([0,T];\mathbb R^d)\cap Q^\pi([0,T];\mathbb R^d)$ admits a nonnegative $\ell_T^{\omega,\pi}\in L^r(\mathbb R^d)$ such that
$$
L_\omega^{\pi_n}\rightharpoonup \ell_T^{\omega,\pi}\qquad\text{in }L^r(\mathbb R^d)
$$
(weak-$*$ convergence if $r=\infty$), where
$$
\begin{cases}
1<r\leq\infty,& d=1,2,\\
1<r<d/(d-2),& d\geq 3.
\end{cases}
$$
For $d\in\{1,2\}$, every discrete density is bounded and compactly supported. For $d\geq 3$, any nonzero increment density blows up like $|z-a|^{2-d}$ at an endpoint $a$ of its increment ball, and near $a$ the ball contains a truncated cone whose opening has positive solid angle; integrating in polar coordinates shows that it lies in $L^r$ (for $1\leq r\leq\infty$) if and only if $r<d/(d-2)$, and by nonnegativity the same range applies to every nonzero $L_\omega^{\pi_n}$ (excluding identically zero densities). The conjugate exponent $r'=r/(r-1)$ ($r'=1$ for $r=\infty$) satisfies $r'>d/2$ when $d\geq 3$.

In particular, weak $L^r$ convergence fails whenever a path has a Lebesgue-null range yet nonzero quadratic-variation trace, because its weighted occupation measure and Lebesgue measure are mutually singular. Almost every $d$-dimensional Brownian path for $d\geq 2$ has this property (points are polar, so Fubini's theorem makes the range Lebesgue-null); Section 5's Brownian trace theorems do not assume an occupation density."""),
    ],
    "Occupation/Remark45": [
        _box(16, r"""Remark 4.5, left sums and covariation sums""",
             r"""In dimension $d=1$, for $F\in W^2_{\omega,\pi}$, the pathwise integral and covariation of Theorem 5.1 coincide with the standard limits of left Riemann sums and covariation sums along $\pi$. Writing $H:=F-F_m$ with $(F_m)$ from Definition 4.3, absolute continuity of $H'$ implies that on each completed step from $a$ to $b$,
\begin{align*}
|(H'(b)-H'(a))(b-a)|&\leq |b-a|\int_{a\wedge b}^{a\vee b}|H''(u)|\,du,\\
|H(b)-H(a)-H'(a)(b-a)|&\leq |b-a|\int_{a\wedge b}^{a\vee b}|H''(u)|\,du,
\end{align*}
so summing over completed increments bounds either total error by $\int_{\mathbb R}|H''(u)|L_\omega^{\pi_n}(u)\,du$. For fixed $m$, continuity of $H$ and $H'$ together with (6) forces the single truncated step at $t$ to vanish as $n\to\infty$. Applying telescoping to the second bound, taking $\limsup_{n\to\infty}$, and then sending $m\to\infty$ via (8) establishes both identifications."""),
    ],
    "Occupation/WeightedOccupationMeasure": [
        _box(12, r"""Lemma 4.2, the weighted occupation measure""",
             r"""**Lemma 4.2.** For any path $\omega\in Q^\pi([0,T],\mathbb R^d)$ satisfying (6), the densities $L_\omega^{\pi_n}$ converge weakly to the weighted occupation measure $\mu_\omega^T$, given for every Borel set $A\in\mathcal B(\mathbb R^d)$ by
$$
\mu_\omega^T(A):=\operatorname{tr}\int_0^T 1_A(\omega(t))\,d[\omega]_\pi(t).
$$"""),
    ],
    "Smooth/Corollary32": [
        _box(10, r"""Corollary 3.2""",
             r"""**Corollary 3.2.** Suppose $\omega\in C([0,T],\mathbb R^d)\cap Q^\pi([0,T],\mathbb R^d)$ obeys (6), and let $f\in C_b^2(\mathbb R^d,\mathbb R)$. Then for all $t\in[0,T]$,
$$
f(\omega(t))=f(\omega(0))+\int_0^t\nabla f(\omega(s))\,d^\pi\omega(s)+\frac12[\nabla f(\omega),\omega]_\pi(t),
$$
with the pathwise integral defined as the limit of left Riemann sums
$$
\int_0^t\nabla f(\omega(s))\,d^\pi\omega(s):=\lim_{n\to\infty}\sum_{t_k^n<t}\nabla f(\omega(t_k^n))\cdot\big(\omega(t_{k+1}^n\wedge t)-\omega(t_k^n)\big).
$$"""),
    ],
    "Smooth/DiscreteQuadraticVariation": [
        _box(9, r"""Section 3, eq. (5)""",
             r"""Following [Föl81, AC17], let $\pi_n=\{0=t_0^n<t_1^n<\dots<t_{m(n)}^n=T\}$ be a sequence of partitions of $[0,T]$. A continuous scalar path $x\in C^0([0,T],\mathbb R)$ has finite **quadratic variation** along $\pi=(\pi_n)_{n\geq 1}$ if for every $t\in[0,T]$ the limit
$$[x]_\pi(t):=\lim_{n\to\infty}\sum_{t_{i+1}^n\leq t}\big(x(t_{i+1}^n)-x(t_i^n)\big)^2<\infty\tag{5}$$
exists (and is continuous and increasing in $t$)."""),
    ],
    "Smooth/FollmerIntegral": [
        _box(10, r"""Corollary 3.2, the left Riemann sums""",
             r"""The smooth pathwise integral is defined by the limit of left Riemann sums:
$$
\int_0^t\nabla f(\omega(s))\,d^\pi\omega(s):=\lim_{n\to\infty}\sum_{t_k^n<t}\nabla f(\omega(t_k^n))\cdot\big(\omega(t_{k+1}^n\wedge t)-\omega(t_k^n)\big).
$$"""),
    ],
    "Smooth/FollmerItoFormula": [
        _box(11, r"""proof of Corollary 3.2, the Föllmer–Itô formula""",
             r"""Applying the Föllmer--Itô change-of-variable formula [Föl81] along the partitions truncated at $t$ yields
$$
f(\omega(t))=f(\omega(0))+\int_0^t\nabla f(\omega)\,d^\pi\omega+\frac12\int_0^t\langle\nabla^2 f(\omega),\,d[\omega]_\pi(s)\rangle.
$$"""),
    ],
    "Smooth/HasQuadraticVariation": [
        _box(9, r"""Section 3, quadratic covariation""",
             r"""In dimension $d$, a continuous path $x=(x^1,\ldots,x^d)\in C^0([0,T],\mathbb R^d)$ has finite quadratic variation along $\pi$ if $x^i\in Q^\pi([0,T],\mathbb R)$ and $x^i+x^j\in Q^\pi([0,T],\mathbb R)$ for all $1\leq i,j\leq d$. By polarization,
$$
\sum_{t_k^n\in\pi_n,\,t_{k+1}^n\leq t}\big(x^i(t_{k+1}^n)-x^i(t_k^n)\big)\big(x^j(t_{k+1}^n)-x^j(t_k^n)\big)\xrightarrow{n\to\infty}[x]_{ij}(t)=\frac{[x^i+x^j](t)-[x^i](t)-[x^j](t)}{2}.
$$
The resulting $S_d^+$-valued map $[x]_\pi:[0,T]\to S_d^+$ with entries $[x]_{ij}$ is the quadratic covariation of $x$; the increment of $[x]_\pi$ over any subinterval is a positive semidefinite matrix, so $d[x]_\pi$ is a matrix-valued measure taking positive semidefinite values."""),
    ],
    "Smooth/HasScalarQuadraticVariation": [
        _box(9, r"""Section 3, eq. (5)""",
             r"""Following [Föl81, AC17], let $\pi_n=\{0=t_0^n<t_1^n<\dots<t_{m(n)}^n=T\}$ be a sequence of partitions of $[0,T]$. A continuous path $x\in C^0([0,T],\mathbb R)$ has finite **quadratic variation** along $\pi=(\pi_n)_{n\geq 1}$ if for every $t\in[0,T]$ the limit
$$[x]_\pi(t):=\lim_{n\to\infty}\sum_{t_{i+1}^n\leq t}\big(x(t_{i+1}^n)-x(t_i^n)\big)^2<\infty\tag{5}$$
exists and defines a continuous nondecreasing function $t\mapsto [x]_\pi(t)$. The collection of all such paths is written $Q^\pi([0,T],\mathbb R)$."""),
    ],
    "Smooth/PathOscillation": [
        _box(9, r"""Section 3, eq. (6)""",
             r"""Fix a partition sequence $\pi$ and assume vanishing oscillation of $\omega$:
$$\operatorname{osc}(\omega,\pi_n):=\max_{0\leq i\leq m(n)-1}\sup_{t\in[t_i^n,t_{i+1}^n]}|\omega(t)-\omega(t_i^n)|\longrightarrow 0.\tag{6}$$
Alternatively, assuming $|\pi_n|\to 0$, where $|\pi_n|:=\sup\{|t_{i+1}^n-t_i^n|: i=0,\ldots,m(n)-1\}$ is the mesh size, automatically implies (6) because $\omega$ is continuous."""),
    ],
    "Smooth/PathwiseCovariation": [
        _box(9, r"""Proposition 3.1""",
             r"""**Proposition 3.1.** Assume $\omega\in C^0([0,T],\mathbb R^d)\cap Q^\pi([0,T],\mathbb R^d)$ obeys (6). Then for every $f\in C_b^1(\mathbb R^d,\mathbb R^d)$, the covariation limit
\begin{align*}
[f(\omega),\omega]_\pi(t):=\lim_{n\to\infty}\sum_{k=0}^{m(n)-1}&\big(f(\omega(t_{k+1}^n\wedge t))-f(\omega(t_k^n\wedge t))\big)\\
&\cdot\big(\omega(t_{k+1}^n\wedge t)-\omega(t_k^n\wedge t)\big)
\end{align*}
exists and coincides with the Riemann--Stieltjes integral
$$
\int_0^t\langle\nabla f(\omega(u)),\,d[\omega]_\pi(u)\rangle.
$$"""),
    ],
    "Smooth/Proposition31": [
        _box(9, r"""Proposition 3.1""",
             r"""**Proposition 3.1.** Assume $\omega\in C^0([0,T],\mathbb R^d)\cap Q^\pi([0,T],\mathbb R^d)$ obeys (6). Then for every $f\in C_b^1(\mathbb R^d,\mathbb R^d)$, the covariation limit
\begin{align*}
[f(\omega),\omega]_\pi(t):=\lim_{n\to\infty}\sum_{k=0}^{m(n)-1}&\big(f(\omega(t_{k+1}^n\wedge t))-f(\omega(t_k^n\wedge t))\big)\\
&\cdot\big(\omega(t_{k+1}^n\wedge t)-\omega(t_k^n\wedge t)\big)
\end{align*}
exists and coincides with the Riemann--Stieltjes integral
$$
\int_0^t\langle\nabla f(\omega(u)),\,d[\omega]_\pi(u)\rangle.
$$"""),
    ],
    "Sobolev/DimOne": [
        _box(15, r"""Remark 4.5, dimension one""",
             r"""**Remark 4.5 (One dimensional case).** For $d=1$, the seminorm introduced in Definition 4.3 admits a direct comparison with the discrete local times of Davis--Obłój--Siorpaes [DOS18]."""),
    ],
    "Sobolev/HardyLittlewood": [
        _box(6, r"""Section 2.1, the maximal functions $M_R$ and $M$""",
             r"""The local and global Hardy--Littlewood maximal operators are defined by
$$
M_R f(x):=\sup_{0<r\leq R}\fint_{B(x,r)}|f(y)|\,dy,\qquad Mf(x):=\sup_{r>0}\fint_{B(x,r)}|f(y)|\,dy.
$$"""),
    ],
    "Sobolev/IsLebesguePoint": [
        _box(6, r"""Section 2.1, precise representatives at Lebesgue points""",
             r"""Given $f\in W^{k,p}(\mathbb R^d)$, the precise representatives of $f$ and its weak derivatives $D^\alpha f$ ($|\alpha|\leq k$) are defined wherever the shrinking-ball averages converge to a finite limit:
$$D^\alpha f(x)=\lim_{r\downarrow 0}\fint_{B(x,r)}D^\alpha f(y)\,dy,\qquad |\alpha|\leq k,\tag{3}$$
which holds in particular at every Lebesgue point."""),
    ],
    "Sobolev/IsWeakDerivative": [
        _box(6, r"""Section 2.1, weak derivatives $D^\alpha f$""",
             r"""For $k\in\mathbb N$ and $p\in[1,\infty]$, $W^{k,p}(\mathbb R^d)$ denotes the Sobolev space of functions $f\in L^p(\mathbb R^d)$ whose weak derivatives
$$
D^\alpha f=\frac{\partial^{|\alpha|}f}{\partial x_1^{\alpha_1}\dots\partial x_d^{\alpha_d}}
$$
belong to $L^p(\mathbb R^d)$ for all multi-indices $\alpha=(\alpha_1,\ldots,\alpha_d)\in\mathbb N^d$ with $|\alpha|=\alpha_1+\dots+\alpha_d\leq k$. We write $\nabla^m f$ for the tuple of all order-$m$ weak derivatives ($|\alpha|=m$) and identify $\nabla^2 f$ with the $d\times d$ Hessian matrix $\big[\frac{\partial^2 f}{\partial x_i\partial x_j}\big]_{i,j=1}^d$."""),
    ],
    "Sobolev/IsWeakGradient": [
        _box(6, r"""Section 2.1, the gradient $\nabla^m f$""",
             r"""For $k\in\mathbb N$ and $p\in[1,\infty]$, $W^{k,p}(\mathbb R^d)$ denotes the Sobolev space of functions $f\in L^p(\mathbb R^d)$ whose weak derivatives
$$
D^\alpha f=\frac{\partial^{|\alpha|}f}{\partial x_1^{\alpha_1}\dots\partial x_d^{\alpha_d}}
$$
belong to $L^p(\mathbb R^d)$ for all multi-indices $\alpha=(\alpha_1,\ldots,\alpha_d)\in\mathbb N^d$ with $|\alpha|=\alpha_1+\dots+\alpha_d\leq k$. We write $\nabla^m f$ for the tuple of all order-$m$ weak derivatives ($|\alpha|=m$) and identify $\nabla^2 f$ with the $d\times d$ Hessian matrix $\big[\frac{\partial^2 f}{\partial x_i\partial x_j}\big]_{i,j=1}^d$."""),
    ],
    "Sobolev/IsWeakHessian": [
        _box(6, r"""Section 2.1, the Hessian matrix $\nabla^2 f$""",
             r"""Write $\nabla^m f$ for the vector of weak partial derivatives $D^\alpha f$ with $|\alpha|=m$, and view $\nabla^2 f$ as the $d\times d$ Hessian matrix $\big[\frac{\partial^2 f}{\partial x_i\partial x_j}\big]_{i,j=1}^d$."""),
    ],
    "Sobolev/Lemma22": [
        _box(6, r"""Lemma 2.2""",
             r"""**Lemma 2.2.** For any $\alpha>0$, there is a constant $C_{\alpha,d}>0$ such that every $f\in L^1(Q)$ and every $x\in Q$ satisfy
$$
I_Q^\alpha f(x)\leq C_{\alpha,d}\operatorname{diam}(Q)^\alpha M_{\operatorname{diam}(Q)}f(x),
$$
with $f$ extended by $0$ outside $Q$ in the maximal function (or equivalently with any integrable extension of $f$ to $\mathbb R^d$)."""),
    ],
    "Sobolev/LocalMaximalFunction": [
        _box(6, r"""Section 2.1, $M_R f$ and $Mf$""",
             r"""The local and global Hardy--Littlewood maximal operators are defined by
$$
M_R f(x):=\sup_{0<r\leq R}\fint_{B(x,r)}|f(y)|\,dy,\qquad Mf(x):=\sup_{r>0}\fint_{B(x,r)}|f(y)|\,dy.
$$"""),
    ],
    "Sobolev/MemW": [
        _box(6, r"""Section 2.1, $W^{k,p}(\mathbb R^d)$""",
             r"""Given $k\in\mathbb N$ and $p\in[1,\infty]$, the Sobolev space $W^{k,p}(\mathbb R^d)$ consists of all $f\in L^p(\mathbb R^d)$ whose weak derivatives
$$
D^\alpha f=\frac{\partial^{|\alpha|}f}{\partial x_1^{\alpha_1}\dots\partial x_d^{\alpha_d}}
$$
lie in $L^p(\mathbb R^d)$ for every multi-index $\alpha=(\alpha_1,\ldots,\alpha_d)\in\mathbb N^d$ of order $|\alpha|=\alpha_1+\dots+\alpha_d\leq k$."""),
    ],
    "Sobolev/PreciseRepresentative": [
        _box(6, r"""Section 2.1, eq. (3)""",
             r"""For $f\in W^{k,p}(\mathbb R^d)$, the precise representatives of $f$ and its weak derivatives $D^\alpha f$ ($|\alpha|\leq k$) are assigned at every point where the ball-average limit exists and is finite:
$$D^\alpha f(x)=\lim_{r\downarrow 0}\fint_{B(x,r)}D^\alpha f(y)\,dy,\qquad |\alpha|\leq k.\tag{3}$$
In particular, these values are defined at all Lebesgue points; points where the limit fails to exist or diverges are left unspecified by (3), while any Borel representative may be used inside Lebesgue integrals."""),
    ],
    "Sobolev/StandardMollification": [
        _box(19, r"""Corollary 5.3, the standard mollifications""",
             r"""Specifically, for each starting point $x\notin E_F$, there exists an event $A_x\in\mathcal B(\Omega)$ with $\mathbb P_x(A_x)=1$ on which the standard mollifications $F_m=\eta_m*F$ satisfy the approximation conditions (8), with $F$ evaluated by its precise representative (3)."""),
    ],
    "Sobolev/Theorem21": [
        _box(6, r"""Theorem 2.1""",
             r"""Specialized from [BH93, Theorem 2]:

**Theorem 2.1.** There is a dimensional constant $C_d$ such that for every $f\in W^{1,1}(\mathbb R^d)$ and any Lebesgue points $x,y\in Q$ of $f$,
$$
|f(y)-f(x)|\leq C_d\big(I_Q^1(|\nabla f|)(x)+I_Q^1(|\nabla f|)(y)\big).
$$
Moreover, if $f\in W^{2,1}(\mathbb R^d)$, $x,y\in Q$ are Lebesgue points of $f$, and $x$ is also a Lebesgue point of $\nabla f$, then
\begin{align*}
|f(y)-f(x)-\nabla f(x)\cdot(y-x)|
&\leq C_d\big(I_Q^2(|\nabla^2 f|)(x)+I_Q^2(|\nabla^2 f|)(y)\\
&\hspace{18mm}+\operatorname{diam}(Q)I_Q^1(|\nabla^2 f|)(x)\big).
\end{align*}"""),
    ],
    "Sobolev/Theorem21First": [
        _box(6, r"""Theorem 2.1, first estimate""",
             r"""Specialized from [BH93, Theorem 2]:

**Theorem 2.1 (first estimate).** There is a dimensional constant $C_d$ such that for every $f\in W^{1,1}(\mathbb R^d)$ and any Lebesgue points $x,y\in Q$ of $f$,
$$
|f(y)-f(x)|\leq C_d\big(I_Q^1(|\nabla f|)(x)+I_Q^1(|\nabla f|)(y)\big).
$$"""),
    ],
    "Sobolev/Theorem21Second": [
        _box(6, r"""Theorem 2.1, second estimate""",
             r"""**Theorem 2.1 (second estimate).** Whenever $f\in W^{2,1}(\mathbb R^d)$, the points $x,y\in Q$ are Lebesgue points of $f$, and $\nabla f$ has a Lebesgue point at $x$,
\begin{align*}
|f(y)-f(x)-\nabla f(x)\cdot(y-x)|
&\leq C_d\big(I_Q^2(|\nabla^2 f|)(x)+I_Q^2(|\nabla^2 f|)(y)\\
&\hspace{18mm}+\operatorname{diam}(Q)I_Q^1(|\nabla^2 f|)(x)\big).
\end{align*}"""),
    ],
    "Sobolev/Theorem23": [
        _box(7, r"""Theorem 2.3""",
             r"""Combining Theorem 2.1 and Lemma 2.2 on the closed ball of diameter $|x-y|$ joining $x$ and $y$ (the case $x=y$ being trivial) yields:

**Theorem 2.3.** There is a constant $C_d>0$ such that for every $f\in W^{1,1}(\mathbb R^d)$ and all Lebesgue points $x,y$ of $f$,
$$
|f(y)-f(x)|\leq C_d\big(M_{|x-y|}(|\nabla f|)(x)+M_{|x-y|}(|\nabla f|)(y)\big)|x-y|.
$$
Furthermore, if $f\in W^{2,1}(\mathbb R^d)$, $x,y$ are Lebesgue points of $f$, and $x$ is a Lebesgue point of $\nabla f$, then
\begin{align*}
&|f(y)-f(x)-\nabla f(x)\cdot(y-x)|\\
&\qquad\leq C_d\big(M_{|x-y|}(|\nabla^2 f|)(x)+M_{|x-y|}(|\nabla^2 f|)(y)\big)|x-y|^2.
\end{align*}"""),
    ],
    "Sobolev/Theorem23Steps": [
        _box(7, r"""Theorem 2.3""",
             r"""Combining Theorem 2.1 and Lemma 2.2 on the closed ball of diameter $|x-y|$ joining $x$ and $y$ (the case $x=y$ being trivial) yields:

**Theorem 2.3.** There is a constant $C_d>0$ such that for every $f\in W^{1,1}(\mathbb R^d)$ and all Lebesgue points $x,y$ of $f$,
$$
|f(y)-f(x)|\leq C_d\big(M_{|x-y|}(|\nabla f|)(x)+M_{|x-y|}(|\nabla f|)(y)\big)|x-y|.
$$
Furthermore, if $f\in W^{2,1}(\mathbb R^d)$, $x,y$ are Lebesgue points of $f$, and $x$ is a Lebesgue point of $\nabla f$, then
\begin{align*}
&|f(y)-f(x)-\nabla f(x)\cdot(y-x)|\\
&\qquad\leq C_d\big(M_{|x-y|}(|\nabla^2 f|)(x)+M_{|x-y|}(|\nabla^2 f|)(y)\big)|x-y|^2.
\end{align*}"""),
    ],
    "Sobolev/WeakDerivReal": [
        _box(16, r"""Remark 4.5, absolute continuity of $H'$""",
             r"""Because $H'$ is absolutely continuous in dimension $d=1$, every completed increment from $a$ to $b$ satisfies
\begin{align*}
|(H'(b)-H'(a))(b-a)|&\leq |b-a|\int_{a\wedge b}^{a\vee b}|H''(u)|\,du,\\
|H(b)-H(a)-H'(a)(b-a)|&\leq |b-a|\int_{a\wedge b}^{a\vee b}|H''(u)|\,du,
\end{align*}
and summing either inequality over all completed increments yields the upper bound
$$
\int_{\mathbb R}|H''(u)|L_\omega^{\pi_n}(u)\,du.
$$"""),
    ],
    "Sobolev/WeakDerivativeBasic": [
        _box(6, r"""Section 2.1, weak derivatives""",
             r"""Given $k\in\mathbb N$ and $p\in[1,\infty]$, the Sobolev space $W^{k,p}(\mathbb R^d)$ consists of all $f\in L^p(\mathbb R^d)$ whose weak derivatives
$$
D^\alpha f=\frac{\partial^{|\alpha|}f}{\partial x_1^{\alpha_1}\dots\partial x_d^{\alpha_d}}
$$
lie in $L^p(\mathbb R^d)$ for every multi-index $\alpha=(\alpha_1,\ldots,\alpha_d)\in\mathbb N^d$ of order $|\alpha|=\alpha_1+\dots+\alpha_d\leq k$."""),
    ],
    "Sobolev/WeakLaplacian": [
        _box(20, r"""Proposition 5.4, the weak Laplacian""",
             r"""Here $\Delta F$ stands for the weak Laplacian of $F$. Both $\nabla F$ and $\Delta F$ may be evaluated via any finite-valued Borel representatives, whereas $F$ is evaluated via its precise representative (3)."""),
    ],
    "Stochastic/BrownianIncrements": [
        _box(26, r"""Appendix B, increments of $B$""",
             r"""Under $\mathbb P_x$, for every starting point $x\in\mathbb R^d$, Brownian motion satisfies $[B]_\pi(t)=t I_d$ almost surely. To see this, fix coordinates $j,k$ and observe that for each $n$ the increments
$$
\Delta_i^n B^j\Delta_i^n B^k-\delta_{jk}\Delta t_i^n
$$
(with $\delta_{jk}$ the Kronecker symbol) are independent, mean-zero random variables whose summed variances are bounded by $C_d T|\pi_n|$. Applying Doob's $L^2$ maximal inequality together with Borel--Cantelli and $\sum_n|\pi_n|<\infty$ shows that the partial sums vanish uniformly over the partition nodes; since $|\pi_n|\to 0$, the quadratic variation identity holds uniformly for $t\in[0,T]$ when the sums run over the partition intervals completed by time $t$."""),
    ],
    "Stochastic/BrownianLaw": [
        _box(24, r"""Appendix A, the Brownian transition density""",
             r"""Denote by $p_s(z)=(2\pi s)^{-d/2}\exp(-|z|^2/(2s))$ ($s>0$) the $d$-dimensional Brownian heat kernel and by $P_s$ the associated semigroup."""),
    ],
    "Stochastic/DoobLr": [
        _box(27, r"""Appendix B, eq. (39)""",
             r"""For the martingale differences $D_i(h):=Y_i(h)-\mathbb E_x[Y_i(h)\mid\mathcal F_{t_i^n}]$ and any $1<r\leq 2$, the discrete martingale moment inequality—deduced from discrete Burkholder--Davis--Gundy and $(\sum_i|D_i|^2)^{r/2}\leq\sum_i|D_i|^r$—yields
$$\mathbb E_x\max_{k\leq m(n)}\left|\sum_{i<k}D_i(h)\right|^r\leq C_r\sum_i\mathbb E_x|D_i(h)|^r.\tag{39}$$
Conditional Jensen bounds the right-hand side by a constant multiple of (38), after which (16) and Borel--Cantelli apply."""),
    ],
    "Stochastic/GeneralLocalIto": [
        _box(20, r"""Section 5.3 and Proposition 5.4, eq. (23)""",
             r"""This yields a multidimensional Brownian Föllmer--Protter formula [FP00] without assuming a separate square-integrability condition on $\nabla F$:

**Proposition 5.4 (first claim).** Under the hypotheses of Corollary 5.3, there is a polar set $E\subset\mathbb R^d$ such that for every $x\notin E$, almost surely,
$$\int_0^T|\nabla F(B(s))|^2\,ds<\infty.\tag{23}$$"""),
    ],
    "Stochastic/IsGeneralLocalItoIntegral": [
        _box(21, r"""proof of Proposition 5.4, martingale representation""",
             r"""Because $\mathbb E_x Y=0$, the Brownian martingale representation theorem provides a continuous modification
$$
J(t)=\int_0^t\theta(s)\,dB(s),\qquad \int_0^T|\theta(s)|^2\,ds<\infty\quad\text{a.s.}
$$"""),
    ],
    "Stochastic/ItoIncrement": [
        _box(21, r"""proof of Proposition 5.4, the martingale $J$""",
             r"""By the weak $L^1$ Doob maximal inequality, $J_m$ converges uniformly in probability to the martingale $J(t)=\mathbb E_x[Y\mid\mathcal F_t]$ where $(\mathcal F_t)$ is the usual augmentation of the filtration generated by Brownian motion."""),
    ],
    "Stochastic/ItoLimit": [
        _box(21, r"""proof of Proposition 5.4, limits of $J_m$""",
             r"""Applying the quadratic-variation convergence result to $J_m-J$ yields
$$
\int_0^T|\nabla F_m(B(s))-\theta(s)|^2\,ds\longrightarrow 0
$$
in probability. Meanwhile, $\nabla F_m\to\nabla F$ almost everywhere on $\mathbb R^d$, so by absolute continuity of the law of $B(s)$ ($s>0$) and Fubini's theorem, $\nabla F_m(B(s))\to\nabla F(B(s))$ for $ds\otimes d\mathbb P_x$-almost every $(s,\omega)$. Passing to an a.s.-convergent subsequence of the quadratic variations and invoking Fatou's lemma identifies $\theta(s)=\nabla F(B(s))$ for $ds\otimes d\mathbb P_x$-almost every $(s,\omega)$, establishing (23)."""),
    ],
    "Stochastic/ItoLocality": [
        _box(21, r"""proof of Proposition 5.4, stopping""",
             r"""If a sequence of continuous local martingales starting at $0$ converges to $0$ uniformly in probability, then their quadratic variations at time $T$ converge to $0$ in probability as well—for instance, by stopping upon first reaching level $\varepsilon$ in absolute value and applying the $L^2$ Itô isometry to the resulting bounded stopped martingales."""),
    ],
    "Stochastic/ItoMaximal": [
        _box(21, r"""proof of Proposition 5.4, Doob's maximal inequality""",
             r"""By the weak $L^1$ Doob maximal inequality, $J_m$ converges uniformly in probability to the martingale $J(t)=\mathbb E_x[Y\mid\mathcal F_t]$ where $(\mathcal F_t)$ is the usual augmentation of the filtration generated by Brownian motion."""),
    ],
    "Stochastic/ItoRiemannSums": [
        _box(21, r"""proof of Proposition 5.4, stochastic and pathwise integrals of $F_m$""",
             r"""On a single full-probability event, for all $m$ and all $t\in[0,T]$, the stochastic and pathwise Itô formulas for $F_m$ agree because both have second-order term $\frac12\int_0^t\Delta F_m(B(s))\,ds$. Hence Theorem 5.1 implies that $J_m(t)$ converges almost surely for every $t$ to the pathwise integral."""),
    ],
    "Stochastic/VonBahrEsseen": [
        _box(27, r"""Appendix B, eq. (39)""",
             r"""For the martingale differences $D_i(h):=Y_i(h)-\mathbb E_x[Y_i(h)\mid\mathcal F_{t_i^n}]$ and any $1<r\leq 2$, the discrete martingale moment inequality—deduced from discrete Burkholder--Davis--Gundy and $(\sum_i|D_i|^2)^{r/2}\leq\sum_i|D_i|^r$—yields
$$\mathbb E_x\max_{k\leq m(n)}\left|\sum_{i<k}D_i(h)\right|^r\leq C_r\sum_i\mathbb E_x|D_i(h)|^r.\tag{39}$$
Conditional Jensen bounds the right-hand side by a constant multiple of (38), after which (16) and Borel--Cantelli apply."""),
    ],
}
