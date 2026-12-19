# Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
"""Paper boxes, module titles, section blurbs and alignment notes
for the WeakPathwiseIto writeup scaffold.

Revised to arXiv:2608.07365v3 (https://arxiv.org/abs/2608.07365v3). Each
PAPER_BOXES entry quotes, verbatim, the passage of v3 that the module
formalizes. Page numbers are those of the v3 PDF compiled from
arXiv:2608.07365v3 (https://arxiv.org/abs/2608.07365v3); each ref gives the TeX file and line range of
the quoted passage. The only edits to the authors' TeX are non-printing or
presentational: comments and labels are dropped; \\eqref, \\ref and \\cite
are replaced by the printed numbers and bibliography labels of v3; the
paper's own macros (\\Rr, \\d, \\epsi, \\eq, ...) and TeX accents are expanded;
numbered displays carry their v3 number as \\tag; theorem-like environments
become a bold heading with their v3 number; "[...]" marks an omitted stretch.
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
        "and “whenever both pathwise constructions apply” is the hypothesis "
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
        "neither; von Bahr–Esseen is shorter); “by conditional Jensen” is "
        "realised as $\\|X-\\mathbb E[X|\\mathcal G]\\|_r\\le2\\|X\\|_r$; and the final "
        "density/localization step is shared with the alternative proof "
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
        _box(27, r"""Appendix B, the density step (AppendixB.tex ll. 76–88)""",
             r"""For general $h\in L^r(\mathbb R^d)$, choose $h_j\in C_c^\infty(\mathbb R^d)$ such that $\sum_j\|h-h_j\|_{L^r}<\infty$. Then
$$
G:=\sum_j M(|h-h_j|)\in L^r(\mathbb R^d).
$$
By Lemma A.1 applied to $G^r$ and Hölder's inequality, $\int_0^T G(B(s))\,ds<\infty$ almost surely outside a polar set. Since $M|h-h_j|\geq |h-h_j|$ almost everywhere, the time integrals of both $M|h-h_j|$ and $|h-h_j|$ along $B$ tend to zero on this event. Here we use the fact that Brownian motion spends zero Lebesgue time in any fixed Lebesgue-null set.

For each $h_j$, convergence of the three partial sums, uniformly in $t$, follows from the quadratic variation identity, the proof of Lemma 4.2 applied to completed increments, and uniform continuity of $h_j$ on compact sets. More explicitly, the discrepancy between the first sum in (36) and $\sum_{t_{i+1}^n\leq t}|\Delta_i^n B|^2h_j(b_i^n)$ is bounded by the oscillation of $h_j$ at the largest spatial increment times the terminal quadratic variation sum. The same bound holds for the right endpoint quadratic sum. The latter weighted quadratic sums converge uniformly to $d\int_0^t h_j(B(s))\,ds$: approximate the continuous time integrand uniformly by step functions and use uniform convergence of the cumulative quadratic variation sums. The ordinary right endpoint sums are Riemann sums of a continuous time integrand, and converge uniformly to $\int_0^t h_j(B(s))\,ds$.

By linearity, the supremum in $t$ of the difference between each partial sum for $h$ and for $h_j$ is bounded by the terminal nonnegative sum for $|h-h_j|$. Applying (41) to this difference for every $j$ gives
$$
\lim_{j\to\infty}\limsup_n\sum_i Y_i(|h-h_j|)=0
$$
almost surely. The time integral errors also tend to zero uniformly in $t$. Taking a countable union of the exceptional polar sets proves all three convergences for $h\in L^r$. Applying the first convergence to $|h|$ yields (18)."""),
    ],
    "Appendix/AppendixBDomination": [
        _box(27, r"""Appendix B, the conditional means toward eq. (41) (AppendixB.tex ll. 56–62)""",
             r"""To estimate the conditional means, use (37) for $a=1$, change variables $s=cu$ and apply (35). It follows that
\begin{align*}
\mathbb E_x[Y_i(h)\mid\mathcal F_{t_i^n}]
&\leq C\int_0^{\Delta t_i^n}P_u(Mh)(b_i^n)\,du\\
&= C\mathbb E_x[V_i(h)\mid\mathcal F_{t_i^n}],
\end{align*}
where $V_i(h):=\int_{t_i^n}^{t_{i+1}^n}Mh(B(s))\,ds$."""),
    ],
    "Appendix/AppendixBEq41": [
        _box(27, r"""Appendix B, the conditional means and eq. (41) (AppendixB.tex ll. 56–74)""",
             r"""To estimate the conditional means, use (37) for $a=1$, change variables $s=cu$ and apply (35). It follows that
\begin{align*}
\mathbb E_x[Y_i(h)\mid\mathcal F_{t_i^n}]
&\leq C\int_0^{\Delta t_i^n}P_u(Mh)(b_i^n)\,du\\
&= C\mathbb E_x[V_i(h)\mid\mathcal F_{t_i^n}],
\end{align*}
where $V_i(h):=\int_{t_i^n}^{t_{i+1}^n}Mh(B(s))\,ds$. The maximal inequality implies $Mh\in L^r(\mathbb R^d)$, hence Lemma A.1 applied to $(Mh)^r$ yields
$$
\mathbb E_x\int_0^T (Mh)^r(B(s))\,ds<\infty
$$
outside a polar set. By Jensen's inequality,
$$
\sum_i\mathbb E_x[V_i(h)^r]\leq|\pi_n|^{r-1}\mathbb E_x\int_0^T(Mh)^r(B(s))\,ds.
$$
Applying (39) and Borel--Cantelli to the martingale differences formed from $V_i(h)$, we obtain $\sum_i(\mathbb E_x[V_i(h)\mid\mathcal F_{t_i^n}]-V_i(h))\to0$ almost surely. Combining this with (40) gives, for each of the three sums,
$$\limsup_n\sum_i Y_i(h)\leq C\int_0^T Mh(B(s))\,ds.\tag{41}$$
The constants are independent of $h$."""),
    ],
    "Appendix/AppendixBEq41Rewards": [
        _box(27, r"""Appendix B, eq. (41) for the three sums (AppendixB.tex ll. 70–74)""",
             r"""Combining this with (40) gives, for each of the three sums,
$$\limsup_n\sum_i Y_i(h)\leq C\int_0^T Mh(B(s))\,ds.\tag{41}$$
The constants are independent of $h$."""),
    ],
    "Appendix/AppendixBFluctuation": [
        _box(27, r"""Appendix B, eqs. (39)–(40), replaced in the alternative proof (AppendixB.tex ll. 45–54)""",
             r"""The variables $D_i(h)=Y_i(h)-\mathbb E_x[Y_i(h)\mid\mathcal F_{t_i^n}]$ are martingale differences. For $1<r\leq2$, the discrete martingale moment inequality gives
$$\mathbb E_x\max_{k\leq m(n)}\left|\sum_{i<k}D_i(h)\right|^r
\leq C_r\sum_i\mathbb E_x|D_i(h)|^r.\tag{39}$$
Indeed, the discrete Burkholder--Davis--Gundy inequality and $(\sum_i |D_i|^2)^{r/2}\leq\sum_i|D_i|^r$ give this bound. By conditional Jensen, the right-hand side is bounded by a constant times (38). By (16) and Borel--Cantelli,
$$\max_{k\leq m(n)}\left|\sum_{i<k}D_i(h)\right|\longrightarrow0\tag{40}$$
almost surely outside a polar set of starting points."""),
    ],
    "Appendix/AppendixBGaussian": [
        _box(26, r"""Appendix B, Gaussian bounds and independence of increments (AppendixB.tex ll. 19–30)""",
             r"""For the first variable this follows from Jensen's inequality, since
$$
Y_i(h)^a\leq |\Delta_i^n B|^{2(a-1)}\int h(z)^a L_B^{n,i}(z)\,dz,
$$
and from Lemma A.2 and independence of the Brownian increment. For the other two variables it follows from
$$
\mathbb E_x[Y_i(h)^a\mid\mathcal F_{t_i^n}]\leq C(\Delta t_i^n)^a P_{2\Delta t_i^n}(h^a)(b_i^n),
$$
using the Gaussian bounds
$$
|u|^{2a}p_\tau(u)\leq C\tau^a p_{2\tau}(u),\qquad p_\tau\leq C_dp_{2\tau}.
$$"""),
    ],
    "Appendix/AppendixBLocal": [
        _box(28, r"""Appendix B, localization (AppendixB.tex ll. 90–94)""",
             r"""Finally, if $h\in L^p_{\rm loc}(\mathbb R^d)$, set $h_R=h1_{\overline B(0,R)}$, $R\in\mathbb N$, $R\geq1$. Each $h_R\in L^r$, so outside a countable union of polar sets of starting points the preceding conclusions hold almost surely simultaneously for all $R$. By continuity, almost every Brownian path stays in $\overline B(0,R)$ on $[0,T]$ for some integer $R$. Since $Q_i^n\subseteq\overline B(b_i^n,|\Delta_i^n B|)$ and $\max_i|\Delta_i^n B|\to0$, for all sufficiently large $n$ we have
$$
Q_i^n\subseteq\overline B(0,R+1),\qquad 0\leq i<m(n).
$$
On that event, for all sufficiently large $n$, all the sums and time integrals for $h$ equal those for $h_{R+1}$. The conclusion follows from the convergence for $h_{R+1}$. This completes the proof."""),
    ],
    "Appendix/AppendixBLr": [
        _box(28, r"""Appendix B, the three convergences for $h\in L^r$ (AppendixB.tex ll. 84–88)""",
             r"""By linearity, the supremum in $t$ of the difference between each partial sum for $h$ and for $h_j$ is bounded by the terminal nonnegative sum for $|h-h_j|$. Applying (41) to this difference for every $j$ gives
$$
\lim_{j\to\infty}\limsup_n\sum_i Y_i(|h-h_j|)=0
$$
almost surely. The time integral errors also tend to zero uniformly in $t$. Taking a countable union of the exceptional polar sets proves all three convergences for $h\in L^r$. Applying the first convergence to $|h|$ yields (18)."""),
    ],
    "Appendix/AppendixBMoments": [
        _box(26, r"""Appendix B, eqs. (36)–(37) (AppendixB.tex ll. 8–35)""",
             r"""We prove (17), (19) and (20) by the same argument. First let $h\geq0$ belong to $L^r(\mathbb R^d)$ and, suppressing $n$ in the notation for the intervals, consider any of the three nonnegative random variables
$$Y_i(h)=\int h(z)L_B^{n,i}(z)\,dz,\quad
\Delta t_i^n h(b_{i+1}^n),\quad\text{or}\quad
|\Delta_i^n B|^2 h(b_{i+1}^n).\tag{36}$$
Let $\mathcal F_t$ denote the Brownian filtration. For $a=1$ and $a=r$ there exist constants $C>0$ and $c\geq16$, independent of $n,i$, such that
$$\mathbb E_x[Y_i(h)^a\mid\mathcal F_{t_i^n}]
\leq C(\Delta t_i^n)^{a-1}\int_0^{c\Delta t_i^n} P_s(h^a)(b_i^n)\,ds.\tag{37}$$
For the first variable this follows from Jensen's inequality, since
$$
Y_i(h)^a\leq |\Delta_i^n B|^{2(a-1)}\int h(z)^a L_B^{n,i}(z)\,dz,
$$
and from Lemma A.2 and independence of the Brownian increment. For the other two variables it follows from
$$
\mathbb E_x[Y_i(h)^a\mid\mathcal F_{t_i^n}]\leq C(\Delta t_i^n)^a P_{2\Delta t_i^n}(h^a)(b_i^n),
$$
using the Gaussian bounds
$$
|u|^{2a}p_\tau(u)\leq C\tau^a p_{2\tau}(u),\qquad p_\tau\leq C_dp_{2\tau}.
$$
Since
$$
\tau p_{2\tau}(z)\leq C_d\int_{2\tau}^{4\tau}p_s(z)\,ds,
$$
we obtain (37), after increasing $c$ if necessary."""),
    ],
    "Appendix/AppendixBOriginal": [
        _box(27, r"""Appendix B, eqs. (39)–(41) (AppendixB.tex ll. 45–74)""",
             r"""The variables $D_i(h)=Y_i(h)-\mathbb E_x[Y_i(h)\mid\mathcal F_{t_i^n}]$ are martingale differences. For $1<r\leq2$, the discrete martingale moment inequality gives
$$\mathbb E_x\max_{k\leq m(n)}\left|\sum_{i<k}D_i(h)\right|^r
\leq C_r\sum_i\mathbb E_x|D_i(h)|^r.\tag{39}$$
Indeed, the discrete Burkholder--Davis--Gundy inequality and $(\sum_i |D_i|^2)^{r/2}\leq\sum_i|D_i|^r$ give this bound. By conditional Jensen, the right-hand side is bounded by a constant times (38). By (16) and Borel--Cantelli,
$$\max_{k\leq m(n)}\left|\sum_{i<k}D_i(h)\right|\longrightarrow0\tag{40}$$
almost surely outside a polar set of starting points.

To estimate the conditional means, use (37) for $a=1$, change variables $s=cu$ and apply (35). It follows that
\begin{align*}
\mathbb E_x[Y_i(h)\mid\mathcal F_{t_i^n}]
&\leq C\int_0^{\Delta t_i^n}P_u(Mh)(b_i^n)\,du\\
&= C\mathbb E_x[V_i(h)\mid\mathcal F_{t_i^n}],
\end{align*}
where $V_i(h):=\int_{t_i^n}^{t_{i+1}^n}Mh(B(s))\,ds$. The maximal inequality implies $Mh\in L^r(\mathbb R^d)$, hence Lemma A.1 applied to $(Mh)^r$ yields
$$
\mathbb E_x\int_0^T (Mh)^r(B(s))\,ds<\infty
$$
outside a polar set. By Jensen's inequality,
$$
\sum_i\mathbb E_x[V_i(h)^r]\leq|\pi_n|^{r-1}\mathbb E_x\int_0^T(Mh)^r(B(s))\,ds.
$$
Applying (39) and Borel--Cantelli to the martingale differences formed from $V_i(h)$, we obtain $\sum_i(\mathbb E_x[V_i(h)\mid\mathcal F_{t_i^n}]-V_i(h))\to0$ almost surely. Combining this with (40) gives, for each of the three sums,
$$\limsup_n\sum_i Y_i(h)\leq C\int_0^T Mh(B(s))\,ds.\tag{41}$$
The constants are independent of $h$."""),
    ],
    "Appendix/AppendixBSmooth": [
        _box(28, r"""Appendix B, weighted quadratic sums for continuous integrands (AppendixB.tex l. 82)""",
             r"""More explicitly, the discrepancy between the first sum in (36) and $\sum_{t_{i+1}^n\leq t}|\Delta_i^n B|^2h_j(b_i^n)$ is bounded by the oscillation of $h_j$ at the largest spatial increment times the terminal quadratic variation sum. The same bound holds for the right endpoint quadratic sum. The latter weighted quadratic sums converge uniformly to $d\int_0^t h_j(B(s))\,ds$: approximate the continuous time integrand uniformly by step functions and use uniform convergence of the cumulative quadratic variation sums. The ordinary right endpoint sums are Riemann sums of a continuous time integrand, and converge uniformly to $\int_0^t h_j(B(s))\,ds$."""),
    ],
    "Appendix/AppendixBSmoothSums": [
        _box(28, r"""Appendix B, the continuous case (AppendixB.tex l. 82)""",
             r"""For each $h_j$, convergence of the three partial sums, uniformly in $t$, follows from the quadratic variation identity, the proof of Lemma 4.2 applied to completed increments, and uniform continuity of $h_j$ on compact sets. More explicitly, the discrepancy between the first sum in (36) and $\sum_{t_{i+1}^n\leq t}|\Delta_i^n B|^2h_j(b_i^n)$ is bounded by the oscillation of $h_j$ at the largest spatial increment times the terminal quadratic variation sum. The same bound holds for the right endpoint quadratic sum. The latter weighted quadratic sums converge uniformly to $d\int_0^t h_j(B(s))\,ds$: approximate the continuous time integrand uniformly by step functions and use uniform convergence of the cumulative quadratic variation sums. The ordinary right endpoint sums are Riemann sums of a continuous time integrand, and converge uniformly to $\int_0^t h_j(B(s))\,ds$."""),
    ],
    "Appendix/AppendixBSums": [
        _box(26, r"""Appendix B, eq. (38) (AppendixB.tex ll. 37–43)""",
             r"""Summing (37) for $a=r$, we obtain
\begin{align*}
\sum_i\mathbb E_x[Y_i(h)^r]
&\leq C|\pi_n|^{r-1}\sum_i\int_0^{c\Delta t_i^n}P_{t_i^n+s}(h^r)(x)\,ds\\
&\leq C|\pi_n|^{r-1}\int_0^{cT}P_s(h^r)(x)\,ds.\tag{38}\end{align*}
For the last inequality, set $s=cu$ and use $p_{t_i^n+cu}\leq c^{d/2}p_{c(t_i^n+u)}$, $0<u\leq\Delta t_i^n$, and sum over the disjoint intervals $[t_i^n,t_{i+1}^n]$. Lemma A.1 shows that the last potential is finite outside a polar set."""),
    ],
    "Appendix/AppendixBTimeFluct": [
        _box(27, r"""Appendix B, fluctuation of the time integrals (AppendixB.tex ll. 62–70)""",
             r"""The maximal inequality implies $Mh\in L^r(\mathbb R^d)$, hence Lemma A.1 applied to $(Mh)^r$ yields
$$
\mathbb E_x\int_0^T (Mh)^r(B(s))\,ds<\infty
$$
outside a polar set. By Jensen's inequality,
$$
\sum_i\mathbb E_x[V_i(h)^r]\leq|\pi_n|^{r-1}\mathbb E_x\int_0^T(Mh)^r(B(s))\,ds.
$$
Applying (39) and Borel--Cantelli to the martingale differences formed from $V_i(h)$, we obtain $\sum_i(\mathbb E_x[V_i(h)\mid\mathcal F_{t_i^n}]-V_i(h))\to0$ almost surely."""),
    ],
    "Appendix/BrownianQuadraticVariation": [
        _box(26, r"""Appendix B, first paragraph (AppendixB.tex ll. 2–6)""",
             r"""We first note that $[B]_\pi(t)=tI_d$ almost surely under $\mathbb P_x$ for every $x$. Indeed, for each pair of coordinates $j,k$, the variables
$$
\Delta_i^n B^j\Delta_i^n B^k-\delta_{jk}\Delta t_i^n
$$
are independent and centred for each $n$, with total variance bounded by $C_d T|\pi_n|$, where $\delta_{jk}$ is the Kronecker symbol. Doob's $L^2$ inequality and Borel--Cantelli, using $\sum_n|\pi_n|<\infty$, give convergence of the partial sums to zero uniformly over partition points. Since $|\pi_n|\to0$, the claimed quadratic variation identity follows uniformly in $t$ for sums over completed partition intervals."""),
    ],
    "Appendix/HeatKernel": [
        _box(24, r"""Appendix A, eq. (31) (AppendixA.tex ll. 2–14)""",
             r"""Let $p_s(z)=(2\pi s)^{-d/2}\exp(-|z|^2/(2s))$, $s>0$, denote the Brownian transition density, and let $P_s$ denote the corresponding semigroup. For every $U>0$,
$$\int_0^U p_s(z)\,ds\leq C_{d,U}\nu(|z|),\qquad z\ne0,\tag{31}$$
where
$$\nu(r)=\begin{cases}
1,&d=1,\\
1+\log^+(1/r),&d=2,\\
r^{2-d},&d\geq3.
\end{cases}\tag{32}$$
This follows by integration of the Gaussian density (for $d\geq3$, the time integral can be extended to infinity)."""),
    ],
    "Appendix/LemmaA1": [
        _box(24, r"""Lemma A.1 (AppendixA.tex ll. 16–25)""",
             r"""**Lemma A.1.** For every $h\in L^1(\mathbb R^d)$ there exists a polar set $E\subset\mathbb R^d$ such that
$$
\int_{\mathbb R^d}|h(z)|\nu(|z-x|)\,dz<\infty,\qquad x\notin E.
$$
Consequently, for each $U>0$,
$$\int_0^U P_s|h|(x)\,ds<\infty,\qquad x\notin E.\tag{33}$$"""),
    ],
    "Appendix/LemmaA1Steps": [
        _box(24, r"""proof of Lemma A.1 (AppendixA.tex ll. 26–32)""",
             r"""*Proof.* For $d=1$ the assertion is immediate. For $d\geq2$, the behaviour of the Bessel kernel $g_2$ at the origin (see (4)) gives
$$
\nu(|z|)\leq C_d(1+g_2(z)),\qquad z\ne0.
$$
If $E_N=\{x:(g_2*|h|)(x)>N\}$, the definition of Bessel capacity yields $B_{2,1}(E_N)\leq \|h\|_{L^1}/N$. Thus the set $E=\{x:(g_2*|h|)(x)=\infty\}$ has zero $(2,1)$-capacity. By [AM71, Theorem 1], it has zero $(1,2)$-capacity and is polar. The inequality above gives the first assertion, and (31) gives (33)."""),
    ],
    "Appendix/LemmaA2": [
        _box(25, r"""Lemma A.2 (AppendixA.tex ll. 34–41)""",
             r"""For $a,b\in\mathbb R^d$, write $L_{a,b}$ for the single-increment density $L_\omega^{n,i}$ of Section 4.1, with endpoints $a,b$. In particular, $\int L_{a,b}(z)\,dz=|b-a|^2$.
**Lemma A.2.** Let $R_\tau$ have law $N(0,\tau I_d)$, $\tau>0$. For $1\leq a\leq2$, there exists a constant $C>0$, depending only on $a,d$, such that, for every $c\geq16$ and Lebesgue-almost every $z\in\mathbb R^d$,
$$\mathbb E\big[|R_\tau|^{2(a-1)}L_{0,R_\tau}(z)\big]
\leq C\tau^{a-1}\int_0^{c\tau}p_s(z)\,ds.\tag{34}$$"""),
    ],
    "Appendix/LemmaC1": [
        _box(28, r"""Lemma C.1 (AppendixC.tex ll. 3–13)""",
             r"""**Lemma C.1.** Let $1<p<\infty$, let $\pi$ satisfy (16) with $r=\min(p,2)$, and suppose that
$$
M_2:=\sup_{n,\,1\leq i<m(n)}\frac{\Delta t_i^n}{\Delta t_{i-1}^n}<\infty.
$$
For each fixed nonnegative finite-valued Borel function $g\in L^p(\mathbb R^d)$ there exists a polar set of starting points outside which, almost surely,
$$\limsup_n\sum_{i\geq1}|\Delta_i^n B|^2\big(g(b_i^n)+g(b_{i+1}^n)\big)
\leq d(1+M_2)\int_0^T g(B(s))\,ds.\tag{42}$$"""),
    ],
    "Appendix/PotentialProfile": [
        _box(24, r"""Appendix A, eq. (32) (AppendixA.tex ll. 6–13)""",
             r"""where
$$\nu(r)=\begin{cases}
1,&d=1,\\
1+\log^+(1/r),&d=2,\\
r^{2-d},&d\geq3.
\end{cases}\tag{32}$$"""),
    ],
    "Appendix/SemigroupMaximal": [
        _box(25, r"""Appendix A, eq. (35) (AppendixA.tex ll. 55–58)""",
             r"""We will also use the following elementary maximal-function estimate: for $h\geq0$, $c\geq1$ fixed and $u>0$,
$$P_{cu}h(x)\leq C_{c,d}P_u(Mh)(x).\tag{35}$$"""),
    ],
    "Basic/ContDiffBounded": [
        _box(10, r"""Corollary 3.2, the hypothesis $f\in C^2_b$ (itosobolev.tex l. 384)""",
             r"""Let $\omega \in C([0,T], {\mathbb{R}}^d)\cap Q^\pi([0, T], \mathbb{R}^d)$ satisfy (6), and let $f\in C^2_b(\mathbb{R}^d, {\mathbb{R}})$."""),
    ],
    "Basic/IsCubeOrBall": [
        _box(6, r"""Section 2.1, cubes or balls $Q$ (itosobolev.tex ll. 115–119)""",
             r"""Let $Q\subset\mathbb R^d$ be a cube or a ball. For $h\in L^1(Q)$ and
$\alpha>0$, write
$$
I_Q^\alpha h(x):=\int_Q\frac{|h(z)|}{|x-z|^{d-\alpha}}\,dz.
$$"""),
    ],
    "Basic/Partition": [
        _box(9, r"""Section 3, partitions and mesh (itosobolev.tex l. 308, 330)""",
             r"""Consider a sequence $\pi_n = \{0 = t_0^n < t_1^n < ... < t^n_{m(n)} = T\}$ of partitions of $[0, T]$.

[...]

Alternatively we can assume $|\pi_n| \rightarrow 0$, where $|\pi_n| := \sup\{|t_{i + 1}^n - t_i^n|, i = 0, \ldots, m(n)-1 \}$ denotes the mesh size of the partition $\pi_n$. This will imply (6) due to the continuity of $\omega.$"""),
    ],
    "Basic/SmoothHessian": [
        _box(6, r"""Section 2.1, the Hessian matrix $\nabla^2 f$ (itosobolev.tex ll. 100–101)""",
             r"""In what follows we denote $\nabla^m f$ the vector with components $D^{\alpha }f,\, |\alpha|= m$, and we identify $\nabla^2 f$  with the matrix
$[\frac {\partial ^{2}f} { \partial x_{i} \partial x_{j}}]_{i, j=1}^d.$"""),
    ],
    "Basic/WeakLpTendsto": [
        _box(13, r"""Remark 4.4, weak $L^r$ convergence (itosobolev.tex ll. 519–544)""",
             r"""Let
$$
\omega\in C([0,T];\mathbb{R}^{d})
\cap Q^{\pi}([0,T];\mathbb{R}^{d}),
$$
and suppose that there exists a
nonnegative function
$\ell^{\omega,\pi}_{T}\in L^{r}(\mathbb{R}^{d})$
such that
$$
L_{\omega}^{\pi_n}
\rightharpoonup
\ell^{\omega,\pi}_{T}
\qquad\text{in }L^{r}(\mathbb{R}^{d}),
$$
where the admissible range of exponents is
$$
\begin{cases}
1<r\leq\infty,& d=1,2,\\
1<r<d/(d-2),& d\geq3,
\end{cases}
$$
and weak convergence is replaced by weak-$*$ convergence when
$r=\infty$."""),
    ],
    "Bessel/BesselCapacity": [
        _box(8, r"""Definition 2.7 (itosobolev.tex ll. 265–271)""",
             r"""**Definition 2.7 (Bessel capacity).** For $1\leq p<\infty$ and $\alpha>0$ the Bessel $(\alpha, p)$-capacity of a set $E\subset {\mathbb{R}}^d$ is defined as
$$
B_{\alpha, p}(E):=\inf\{\|h\|_{L^p}^p\colon\, g_{\alpha}\star h\geq  1_E,\, h\geq 0 \}.
$$
We call a set $E$ $(\alpha, p)$-polar if $B_{\alpha, p}(E)=0.$"""),
    ],
    "Bessel/BesselKernel": [
        _box(7, r"""Definition 2.4 (itosobolev.tex ll. 187–202)""",
             r"""**Definition 2.4 (Bessel Kernel).** The Bessel kernel $g_{\alpha}\colon {\mathbb{R}}^d\to {\mathbb{R}},\, \alpha>0$ is defined by its Fourier transform
$$
\hat g_{\alpha}(\xi):= \frac 1 { (1+4\pi ^{2}\vert \xi \vert ^{2})^{\alpha/2}}.
$$
where the Fourier transform is defined as
$$
\hat {f}(\xi )={\mathcal {F}}(f)(\xi)=\int _{\mathbb {R} ^{d}}f(x )e^{-2\pi i\, x\cdot \xi }\,{\rm d} x.
$$
Equivalently, one has
$$
(I-\Delta )^{-\alpha/2}f=g_{\alpha}\ast f,
$$
where $\Delta:= \sum_{i=1}^{d}{\frac {\partial ^{2}}{\partial x_{i}^{2}}}$ is the Laplace operator."""),
    ],
    "Bessel/BesselSpace": [
        _box(8, r"""Definition 2.5 (itosobolev.tex ll. 242–252)""",
             r"""**Definition 2.5 (Bessel Space).** For $p\in [1, \infty]$ and $\alpha> 0$ the Bessel space $\mathcal{L}^p_{\alpha}({\mathbb{R}}^d)$ is defined by
$$
\mathcal{L}^p_{\alpha}({\mathbb{R}}^d):=\{\, g_{\alpha}\star f\colon\, f\in L^p({\mathbb{R}}^d) \,\},
$$
where $g_0:= \delta_0$, so that $g_{0}\star f =f$.  The space $\mathcal{L}^p_{\alpha}({\mathbb{R}}^d)$ is endowed with the norm
$$
\|F\|_{\mathcal{L}^p_{\alpha}({\mathbb{R}}^d)} :=\|f\|_{L^p({\mathbb{R}}^d)}
$$
where $f\in L^p({\mathbb{R}}^d)$ such that $F=g_{\alpha}\star f$."""),
    ],
    "Bessel/CanonicalWienerSpace": [
        _box(8, r"""Section 2.2, canonical Wiener space (itosobolev.tex l. 274)""",
             r"""Hereafter, we denote $\Omega:=C([0, T], {\mathbb{R}}^d)$, let $B$ be the canonical coordinate process on $\Omega$ and $\mathbb{P}_x$ be the law of Brownian motion starting at $x$."""),
    ],
    "Bessel/Capacitability": [
        _box(8, r"""Section 2.2, polarity and $B_{1,2}$-capacity (itosobolev.tex ll. 282–294)""",
             r"""For Borel sets, Brownian polarity is equivalent to vanishing capacity for
the Dirichlet form of Brownian motion; see [FOT11, Theorem 4.2.1 and
Section 4.2]. This is equivalent to vanishing
Bessel $(1,2)$-capacity: the Brownian $1$-resolvent kernel is a constant
multiple of a spatial rescaling of $g_2=g_1*g_1$, and the corresponding
energy capacity has the same null sets as $B_{1,2}$, since the kernels
are comparable near the origin and bounded away from the origin, by the dual
characterization of Bessel capacity [AH96, Sections 2.5--2.6].
Equivalently, the Brownian Dirichlet-form norm and the Bessel $L^2_1$
norm are equivalent on $W^{1,2}(\mathbb R^d)$. Thus $E$ is polar if and
only if it is $(1,2)$-polar. Here and below, polarity refers to hitting at
positive times; using a fixed positive time horizon or the infinite time
horizon yields the same polar sets."""),
    ],
    "Bessel/FiniteEnergy": [
        _box(8, r"""Section 2.2, polarity and $B_{1,2}$-capacity (itosobolev.tex ll. 282–294)""",
             r"""For Borel sets, Brownian polarity is equivalent to vanishing capacity for
the Dirichlet form of Brownian motion; see [FOT11, Theorem 4.2.1 and
Section 4.2]. This is equivalent to vanishing
Bessel $(1,2)$-capacity: the Brownian $1$-resolvent kernel is a constant
multiple of a spatial rescaling of $g_2=g_1*g_1$, and the corresponding
energy capacity has the same null sets as $B_{1,2}$, since the kernels
are comparable near the origin and bounded away from the origin, by the dual
characterization of Bessel capacity [AH96, Sections 2.5--2.6].
Equivalently, the Brownian Dirichlet-form norm and the Bessel $L^2_1$
norm are equivalent on $W^{1,2}(\mathbb R^d)$. Thus $E$ is polar if and
only if it is $(1,2)$-polar. Here and below, polarity refers to hitting at
positive times; using a fixed positive time horizon or the infinite time
horizon yields the same polar sets."""),
    ],
    "Bessel/HittingSteps": [
        _box(8, r"""Section 2.2, polarity and $B_{1,2}$-capacity (itosobolev.tex ll. 282–294)""",
             r"""For Borel sets, Brownian polarity is equivalent to vanishing capacity for
the Dirichlet form of Brownian motion; see [FOT11, Theorem 4.2.1 and
Section 4.2]. This is equivalent to vanishing
Bessel $(1,2)$-capacity: the Brownian $1$-resolvent kernel is a constant
multiple of a spatial rescaling of $g_2=g_1*g_1$, and the corresponding
energy capacity has the same null sets as $B_{1,2}$, since the kernels
are comparable near the origin and bounded away from the origin, by the dual
characterization of Bessel capacity [AH96, Sections 2.5--2.6].
Equivalently, the Brownian Dirichlet-form norm and the Bessel $L^2_1$
norm are equivalent on $W^{1,2}(\mathbb R^d)$. Thus $E$ is polar if and
only if it is $(1,2)$-polar. Here and below, polarity refers to hitting at
positive times; using a fixed positive time horizon or the infinite time
horizon yields the same polar sets."""),
    ],
    "Bessel/IsBrownianPolar": [
        _box(8, r"""Definition 2.8 and the following paragraph (itosobolev.tex ll. 274–294)""",
             r"""A probabilistic definition of a polar set, associated with Brownian motion, is the following [Fuk93]:
**Definition 2.8 (Polar set).** A set $E\subset {\mathbb{R}}^d$ is called polar if
$$
\mathbb{P}_x\left( B(t)\in E \text{ for some } t>0\right)=0,\quad \forall x\in {\mathbb{R}}^d.
$$

For Borel sets, Brownian polarity is equivalent to vanishing capacity for
the Dirichlet form of Brownian motion; see [FOT11, Theorem 4.2.1 and
Section 4.2]. This is equivalent to vanishing
Bessel $(1,2)$-capacity: the Brownian $1$-resolvent kernel is a constant
multiple of a spatial rescaling of $g_2=g_1*g_1$, and the corresponding
energy capacity has the same null sets as $B_{1,2}$, since the kernels
are comparable near the origin and bounded away from the origin, by the dual
characterization of Bessel capacity [AH96, Sections 2.5--2.6].
Equivalently, the Brownian Dirichlet-form norm and the Bessel $L^2_1$
norm are equivalent on $W^{1,2}(\mathbb R^d)$. Thus $E$ is polar if and
only if it is $(1,2)$-polar. Here and below, polarity refers to hitting at
positive times; using a fixed positive time horizon or the infinite time
horizon yields the same polar sets."""),
    ],
    "Bessel/NonnegPotential": [
        _box(7, r"""Section 2.2, the convolution $g_\alpha\star f$ (itosobolev.tex ll. 237–240)""",
             r"""To define the Bessel potential spaces, note that for any function $f\in L^p({\mathbb{R}}^d),$ where $1\leq p \leq \infty$ the convolution $g_{\alpha}\star f$ is well defined as a function in $L^p({\mathbb{R}}^d)$, since
$$
\|g_{\alpha}\star f\|_{L^p({\mathbb{R}}^d)} \leq \|g_{\alpha}\|_{L^1({\mathbb{R}}^d)} \|f\|_{L^p({\mathbb{R}}^d)} .
$$"""),
    ],
    "Bessel/NonnegPotentialBasic": [
        _box(8, r"""Definition 2.7 (itosobolev.tex ll. 265–271)""",
             r"""**Definition 2.7 (Bessel capacity).** For $1\leq p<\infty$ and $\alpha>0$ the Bessel $(\alpha, p)$-capacity of a set $E\subset {\mathbb{R}}^d$ is defined as
$$
B_{\alpha, p}(E):=\inf\{\|h\|_{L^p}^p\colon\, g_{\alpha}\star h\geq  1_E,\, h\geq 0 \}.
$$
We call a set $E$ $(\alpha, p)$-polar if $B_{\alpha, p}(E)=0.$"""),
    ],
    "Bessel/SecondMoment": [
        _box(8, r"""Section 2.2, polarity and $B_{1,2}$-capacity (itosobolev.tex ll. 282–294)""",
             r"""For Borel sets, Brownian polarity is equivalent to vanishing capacity for
the Dirichlet form of Brownian motion; see [FOT11, Theorem 4.2.1 and
Section 4.2]. This is equivalent to vanishing
Bessel $(1,2)$-capacity: the Brownian $1$-resolvent kernel is a constant
multiple of a spatial rescaling of $g_2=g_1*g_1$, and the corresponding
energy capacity has the same null sets as $B_{1,2}$, since the kernels
are comparable near the origin and bounded away from the origin, by the dual
characterization of Bessel capacity [AH96, Sections 2.5--2.6].
Equivalently, the Brownian Dirichlet-form norm and the Bessel $L^2_1$
norm are equivalent on $W^{1,2}(\mathbb R^d)$. Thus $E$ is polar if and
only if it is $(1,2)$-polar. Here and below, polarity refers to hitting at
positive times; using a fixed positive time horizon or the infinite time
horizon yields the same polar sets."""),
    ],
    "Bessel/Theorem26": [
        _box(8, r"""Theorem 2.6 (itosobolev.tex ll. 256–262)""",
             r"""**Theorem 2.6 ([Ste70]).** Let $k$ be a positive integer and $1<p<+\infty$, then
$$
\mathcal{L}^p_{k}({\mathbb{R}}^d) = W^{k, p}({\mathbb{R}}^d).
$$
In the sense that $F\in \mathcal{L}^p_{k}({\mathbb{R}}^d)$ if and only if $F\in W^{k, p}({\mathbb{R}}^d)$ and the norms $\|\cdot \|_{\mathcal{L}^p_{k}({\mathbb{R}}^d)}$ and $\|\cdot\|_{W^{k, p}({\mathbb{R}}^d)}$ are equivalent."""),
    ],
    "Bessel/Theorem26Steps": [
        _box(8, r"""Theorem 2.6 (itosobolev.tex ll. 256–262)""",
             r"""**Theorem 2.6 ([Ste70]).** Let $k$ be a positive integer and $1<p<+\infty$, then
$$
\mathcal{L}^p_{k}({\mathbb{R}}^d) = W^{k, p}({\mathbb{R}}^d).
$$
In the sense that $F\in \mathcal{L}^p_{k}({\mathbb{R}}^d)$ if and only if $F\in W^{k, p}({\mathbb{R}}^d)$ and the norms $\|\cdot \|_{\mathcal{L}^p_{k}({\mathbb{R}}^d)}$ and $\|\cdot\|_{W^{k, p}({\mathbb{R}}^d)}$ are equivalent."""),
    ],
    "Bessel/Theorem29": [
        _box(8, r"""Theorem 2.9 (itosobolev.tex ll. 296–299)""",
             r"""Finally we recall the following important theorem [BH93, Corollary 4]:
**Theorem 2.9 ([BH93]).** Let $k\in\mathbb N$ and $1<p<\infty$. The set of points that are not Lebesgue points of $F\in W^{k,p}(\mathbb R^d)$ is $(k,p)$-polar."""),
    ],
    "Bessel/Theorem29Steps": [
        _box(8, r"""Theorem 2.9 (itosobolev.tex ll. 296–299)""",
             r"""Finally we recall the following important theorem [BH93, Corollary 4]:
**Theorem 2.9 ([BH93]).** Let $k\in\mathbb N$ and $1<p<\infty$. The set of points that are not Lebesgue points of $F\in W^{k,p}(\mathbb R^d)$ is $(k,p)$-polar."""),
    ],
    "Bessel/WienerLawExists": [
        _box(8, r"""Section 2.2, the law $\mathbb P_x$ of Brownian motion (itosobolev.tex l. 274)""",
             r"""Hereafter, we denote $\Omega:=C([0, T], {\mathbb{R}}^d)$, let $B$ be the canonical coordinate process on $\Omega$ and $\mathbb{P}_x$ be the law of Brownian motion starting at $x$."""),
    ],
    "Bessel/Young": [
        _box(7, r"""Section 2.2, the convolution bound (itosobolev.tex ll. 237–240)""",
             r"""To define the Bessel potential spaces, note that for any function $f\in L^p({\mathbb{R}}^d),$ where $1\leq p \leq \infty$ the convolution $g_{\alpha}\star f$ is well defined as a function in $L^p({\mathbb{R}}^d)$, since
$$
\|g_{\alpha}\star f\|_{L^p({\mathbb{R}}^d)} \leq \|g_{\alpha}\|_{L^1({\mathbb{R}}^d)} \|f\|_{L^p({\mathbb{R}}^d)} .
$$"""),
    ],
    "Main/BalancedPartitions": [
        _box(22, r"""Assumption 1, eq. (27) (itosobolev.tex ll. 971–977)""",
             r"""**Assumption 1 (Balanced partitions).** The sequence of partitions $\pi$ satisfies
$$M_1:=\sup_n\frac{|\pi_n|}{|\underline\pi_n|}<\infty,
\qquad |\underline\pi_n|:=\min_i\Delta t_i^n.\tag{27}$$"""),
    ],
    "Main/Corollary53": [
        _box(19, r"""Corollary 5.3 (itosobolev.tex ll. 916–931)""",
             r"""**Corollary 5.3.** Let $\pi$ satisfy (16) and let
$$
F\in W^{2,p}(\mathbb R^d)\cap W^{2,1}(\mathbb R^d),\qquad 1<p<\infty.
$$
Then there exists a polar set $E_F$ such that for every $x\notin E_F$, $F\in W^2_{B,\pi}$ almost surely under $\mathbb P_x$. More precisely, for every $x\notin E_F$, there exists
$A_x\in\mathcal{B}(\Omega)$ with $\mathbb{P}_x(A_x)=1$
such that the sequence of standard mollifications
$F_m=\eta_m*F$ satisfies (8) on $A_x$,
with $F$ evaluated using its precise representative
(3). We have
$$\mathcal T_{B,\pi}(\nabla^2 F)=\nabla^2 F\quad\text{in }L^1(\mu_B^T)\tag{21}$$
on $A_x$, where any finite-valued Borel representative of the weak Hessian may be used on the right-hand side."""),
    ],
    "Main/Corollary53Mollify": [
        _box(20, r"""proof of Corollary 5.3, the mollification estimates (itosobolev.tex ll. 940–944)""",
             r"""By Lebesgue differentiation, $u_m\to0$ almost everywhere in $\mathbb R^d$ and hence $u_m(B(s))\to0$ for Lebesgue-almost every $s$, almost surely. Moreover
$$
u_m\leq C M(|\nabla^2 F|)+|\nabla^2 F|=:G\quad\text{a.e.},
$$
where $G\in L^p(\mathbb R^d)$ by the maximal inequality."""),
    ],
    "Main/Corollary53Steps": [
        _box(19, r"""proof of Corollary 5.3 (itosobolev.tex ll. 932–945)""",
             r"""*Proof.* The set of non-Lebesgue points of $F$ is $(2,p)$-polar by Theorem 2.9, hence $(1,2)$-polar by [AM71, Theorem 1], since $2p>2$. Outside this polar set of starting points, Brownian paths almost surely avoid it at all times. Thus $F_m(B(t))\to F(B(t))$ for all $t\in[0,T]$ on the same event, and the precise representative is finite along the path.

Set $u_m=|\nabla^2 F_m-\nabla^2 F|$. Each $u_m$ belongs to $L^p\cap L^1$. By Theorem 5.2, outside a countable union of polar sets,
$$\|\nabla^2 F_m-\nabla^2 F\|_{W^0_{B,\pi}}=d\int_0^T u_m(B(s))\,ds,
\qquad m\geq1,\tag{22}$$
almost surely. By Lebesgue differentiation, $u_m\to0$ almost everywhere in $\mathbb R^d$ and hence $u_m(B(s))\to0$ for Lebesgue-almost every $s$, almost surely. Moreover
$$
u_m\leq C M(|\nabla^2 F|)+|\nabla^2 F|=:G\quad\text{a.e.},
$$
where $G\in L^p(\mathbb R^d)$ by the maximal inequality. Lemma A.1 applied to $G^p$ shows that $\mathbb E_x\int_0^T G^p(B(s))\,ds<\infty$ outside a polar set, so dominated convergence gives $\int_0^T u_m(B(s))\,ds\to0$ almost surely. This proves (8). Since $\mu_B^T=d\int_0^T\delta_{B(s)}\,ds$, the same convergence proves (21) by uniqueness in Theorem 5.1. The assertion holds for any fixed representative, since Brownian motion spends zero Lebesgue time in each fixed Lebesgue-null set."""),
    ],
    "Main/Definition43Subspace": [
        _box(13, r"""after Definition 4.3 (itosobolev.tex ll. 497–514)""",
             r"""The finite-limit convention in (3) is linear on its domain
of existence. Together with the triangle inequality for the Hessian
seminorm, this shows that $W^2_{\omega,\pi}$ is a vector subspace of
$W^{2,1}(\mathbb R^d)$. The Hessian of any member has finite
$W^0_{\omega,\pi}$ seminorm, since the Hessians of the smooth approximants
are bounded and the total masses of the discrete measures are bounded.
No pointwise representative of the weak gradient or Hessian is required
on the range of $\omega$.

The space $W^2_{\omega,\pi}$ is a Sobolev trace domain along $(\omega,\pi)$.
It is not the range of a classical trace operator; rather, it is the
domain of Sobolev functions whose values along $\omega$ and whose
second-order contribution along the quadratic-variation occupation
measures can be defined consistently by smooth approximation.
It is immediate that
$$
C_b^2(\mathbb R^d)\cap W^{2,1}(\mathbb R^d)\subset W^2_{\omega,\pi}.
$$"""),
    ],
    "Main/DoobL2": [
        _box(21, r"""proof of Proposition 5.4, the $L^2$ isometry for stopped martingales (FPSrecovered.tex l. 26)""",
             r"""For continuous local martingales starting at zero, uniform convergence in probability to zero implies convergence of the quadratic variation at $T$ to zero in probability. This follows, for example, by stopping when the absolute value first exceeds $\varepsilon$ and applying the $L^2$ isometry to the bounded stopped martingales."""),
    ],
    "Main/IsItoIntegral": [
        _box(20, r"""proof of Proposition 5.4, the smooth Itô martingales (FPSrecovered.tex ll. 4–8)""",
             r"""It remains to establish stochastic integrability of the weak gradient and identify the pathwise integral. Define the smooth Ito martingales
$$
J_m(t)=\int_0^t\nabla F_m(B(s))\,dB(s).
$$
The stochastic and pathwise Ito formulas for $F_m$ coincide on a single event of full probability for all $m$ and $t$, since both second-order terms are $\frac12\int_0^t\Delta F_m(B(s))\,ds$. Thus by Theorem 5.1, $J_m(t)$ converges almost surely for all $t$ to the pathwise integral."""),
    ],
    "Main/IsL2ItoIntegral": [
        _box(20, r"""proof of Proposition 5.4, the smooth Itô martingales (FPSrecovered.tex ll. 4–7)""",
             r"""It remains to establish stochastic integrability of the weak gradient and identify the pathwise integral. Define the smooth Ito martingales
$$
J_m(t)=\int_0^t\nabla F_m(B(s))\,dB(s).
$$"""),
    ],
    "Main/IsProgressive": [
        _box(21, r"""proof of Proposition 5.4, the Brownian filtration (FPSrecovered.tex l. 22)""",
             r"""Doob's maximal inequality in $L^1$ (in its weak form) now implies that $J_m$ converges uniformly in probability to the martingale $J(t)=\mathbb E_x[Y\mid\mathcal F_t]$, where we use the usual augmentation of the natural Brownian filtration."""),
    ],
    "Main/ItoL2Theory": [
        _box(21, r"""proof of Proposition 5.4, the classical Itô formula for $F_m$ (FPSrecovered.tex ll. 10–13)""",
             r"""We show that the limit is a stochastic Ito integral. By the classical Ito formula,
$$
J_m(T)=F_m(B(T))-F_m(x)-\frac12\int_0^T\Delta F_m(B(s))\,ds.
$$"""),
    ],
    "Main/ItoRiemannSum": [
        _box(21, r"""proof of Proposition 5.4, stochastic and pathwise integrals of $F_m$ (FPSrecovered.tex l. 8)""",
             r"""The stochastic and pathwise Ito formulas for $F_m$ coincide on a single event of full probability for all $m$ and $t$, since both second-order terms are $\frac12\int_0^t\Delta F_m(B(s))\,ds$. Thus by Theorem 5.1, $J_m(t)$ converges almost surely for all $t$ to the pathwise integral."""),
    ],
    "Main/MeshSummability": [
        _box(18, r"""eq. (16) (itosobolev.tex ll. 892–896)""",
             r"""Given $1<p<\infty$, set $r=\min(p,2)$ and assume that
$$\sum_{n\geq1}|\pi_n|^{r-1}<\infty.\tag{16}$$
In particular $\sum_n|\pi_n|<\infty$. Brownian paths then belong to $Q^\pi([0,T];\mathbb R^d)$ with $[B]_\pi(t)=t I_d$, almost surely for every starting point (see Appendix B)."""),
    ],
    "Main/PartitionEta": [
        _box(21, r"""proof of Proposition 5.4, stochastic and pathwise integrals of $F_m$ (FPSrecovered.tex l. 8)""",
             r"""The stochastic and pathwise Ito formulas for $F_m$ coincide on a single event of full probability for all $m$ and $t$, since both second-order terms are $\frac12\int_0^t\Delta F_m(B(s))\,ds$. Thus by Theorem 5.1, $J_m(t)$ converges almost surely for all $t$ to the pathwise integral."""),
    ],
    "Main/Proposition54": [
        _box(20, r"""Proposition 5.4 (itosobolev.tex ll. 949–964)""",
             r"""**Proposition 5.4.** Under the assumptions of Corollary 5.3, there exists a polar set $E$ such that for every $x\notin E$, almost surely,
$$\int_0^T|\nabla F(B(s))|^2\,ds<\infty,\tag{23}$$
and, simultaneously for all $t\in[0,T]$,
\begin{align*}
\int_0^t\nabla F(B(s))\,d^\pi B(s)&=\int_0^t\nabla F(B(s))\,dB(s),\tag{24}\\
[\nabla F(B),B]_\pi(t)&=\int_0^t\Delta F(B(s))\,ds,\tag{25}\end{align*}
where $\Delta F$ denotes the weak Laplacian. In particular,
$$F(B(t))-F(B(0))=\int_0^t\nabla F(B(s))\,dB(s)+\frac12\int_0^t\Delta F(B(s))\,ds.\tag{26}$$
The gradient and Laplacian may be evaluated using any  finite-valued Borel representative and $F$ is evaluated using (3)."""),
    ],
    "Main/Proposition54Steps": [
        _box(20, r"""proof of Proposition 5.4, eq. (25) (FPSrecovered.tex l. 2)""",
             r"""Let $F_m$ be the smooth mollifications of Corollary 5.3. The trace representation (13), the identity (21), and $[B]_\pi(t)=tI_d$ give (25) immediately. In particular, (22) gives uniform convergence of the integrated Laplacians of the approximants to the integrated weak Laplacian."""),
    ],
    "Main/Proposition54Stochastic": [
        _box(20, r"""proof of Proposition 5.4, the smooth Itô martingales (FPSrecovered.tex ll. 4–21)""",
             r"""It remains to establish stochastic integrability of the weak gradient and identify the pathwise integral. Define the smooth Ito martingales
$$
J_m(t)=\int_0^t\nabla F_m(B(s))\,dB(s).
$$
The stochastic and pathwise Ito formulas for $F_m$ coincide on a single event of full probability for all $m$ and $t$, since both second-order terms are $\frac12\int_0^t\Delta F_m(B(s))\,ds$. Thus by Theorem 5.1, $J_m(t)$ converges almost surely for all $t$ to the pathwise integral.

We show that the limit is a stochastic Ito integral. By the classical Ito formula,
$$
J_m(T)=F_m(B(T))-F_m(x)-\frac12\int_0^T\Delta F_m(B(s))\,ds.
$$
Since $F_m\to F$ in $L^1(\mathbb R^d)$ and the transition density at time $T>0$ is bounded, $F_m(B(T))\to F(B(T))$ in $L^1(\mathbb P_x)$. Also $F_m(x)\to F(x)$ outside the polar set of Corollary 5.3. In its proof, $|\nabla^2 F_m-\nabla^2 F|$ is bounded by a single function $G\in L^p$ with $\mathbb E_x\int_0^T G^p(B(s))\,ds<\infty$ outside a polar set. Hence dominated convergence on $[0,T]\times\Omega$ gives
$$
\mathbb E_x\int_0^T|\Delta F_m-\Delta F|(B(s))\,ds\longrightarrow0.
$$
By Lemma A.1, the time integral of $|\Delta F(B(s))|$ has finite expectation outside a polar set. Consequently $J_m(T)$ converges in $L^1(\mathbb P_x)$ to
$$
Y=F(B(T))-F(x)-\frac12\int_0^T\Delta F(B(s))\,ds.
$$"""),
    ],
    "Main/Proposition55": [
        _box(22, r"""Proposition 5.5 (itosobolev.tex ll. 978–990)""",
             r"""**Proposition 5.5.** Under the assumptions of Corollary 5.3, suppose in addition that $\pi$ satisfies Assumption 1. Choose a finite-valued Borel representative of $\nabla F$, agreeing with its precise representative at Lebesgue points. Define
\begin{align*}
S_n(t)&:=\sum_{t_{i+1}^n\leq t}\nabla F(b_i^n)\cdot\Delta_i^n B,\\
C_n(t)&:=\sum_{t_{i+1}^n\leq t}\big(\nabla F(b_{i+1}^n)-\nabla F(b_i^n)\big)\cdot\Delta_i^n B.
\end{align*}
Then there exists a polar set $E$ such that, for every $x\notin E$, almost surely,
\begin{align*}
\sup_{0\leq t\leq T}\left|S_n(t)-\int_0^t\nabla F(B(s))\,d^\pi B(s)\right|&\longrightarrow0,\tag{28}\\
\sup_{0\leq t\leq T}\left|C_n(t)-[\nabla F(B),B]_\pi(t)\right|&\longrightarrow0.\tag{29}\end{align*}
The limits are independent of the choice of finite-valued Borel representative (for each such choice, almost surely). The sums in this proposition are taken over completed partition intervals."""),
    ],
    "Main/Proposition55Covariation": [
        _box(23, r"""proof of Proposition 5.5, Taylor remainder and covariation sums (itosobolev.tex ll. 1014–1031)""",
             r"""Define the Taylor remainder sums for a function $H$ by
$$
R_n(H,t):=\sum_{t_{i+1}^n\leq t}\big(H(b_{i+1}^n)-H(b_i^n)-\nabla H(b_i^n)\cdot\Delta_i^n B\big),
$$
and write $C_n(H,t)$ for the corresponding covariation sums. For the smooth $F_m$, Taylor's formula, the uniform continuity of the Hessian on compact sets, and $[B]_\pi(t)=tI_d$ give, uniformly in $t$,
\begin{align*}
R_n(F_m,t)&\longrightarrow \frac12\int_0^t\Delta F_m(B(s))\,ds,\\
C_n(F_m,t)&\longrightarrow\int_0^t\Delta F_m(B(s))\,ds.
\end{align*}
Uniform convergence of the weighted quadratic sums with continuous integrands follows from the uniform convergence of quadratic variation sums and approximation of continuous integrands by step functions. The preceding estimates give
\begin{align*}
\lim_{m\to\infty}\limsup_{n\to\infty}\sup_{t\leq T}\big(&|R_n(H_m,t)|+|C_n(H_m,t)|\big)=0.
\end{align*}
The integrated Laplacians of the smooth approximants converge uniformly by (22). Thus $R_n(F,\cdot)$ and $C_n(F,\cdot)$ converge uniformly to one half of, and to, the integrated weak Laplacian, respectively. This proves (29) by (25). If $\tau_n(t)=\max\{t_i^n:t_i^n\leq t\}$, then
$$
S_n(t)=F(B(\tau_n(t)))-F(B(0))-R_n(F,t).
$$
Continuity of $F(B(\cdot))$ and (26) prove (28). All exceptional sets used above form a countable union of polar sets. Any other fixed finite-valued Borel representative gives the same sums at positive partition points almost surely, and its effect on the first increment tends to zero by continuity of $B$."""),
    ],
    "Main/Proposition55Steps": [
        _box(22, r"""proof of Proposition 5.5, endpoint control (30) (itosobolev.tex ll. 994–1012)""",
             r"""For $i\geq1$, Theorem 2.3, applied in both directions, gives
\begin{align*}
|H_m(b_{i+1}^n)-H_m(b_i^n)-\nabla H_m(b_i^n)\cdot\Delta_i^n B|
&\leq C_d |\Delta_i^n B|^2\big(g_m(b_i^n)+g_m(b_{i+1}^n)\big),\\
|\big(\nabla H_m(b_{i+1}^n)-\nabla H_m(b_i^n)\big)\cdot\Delta_i^n B|
&\leq 2C_d |\Delta_i^n B|^2\big(g_m(b_i^n)+g_m(b_{i+1}^n)\big).
\end{align*}
By Lemma C.1 in Appendix C, since $g_m\in L^p$, outside a polar set we have, for every $m$,
$$\limsup_n\sum_{i\geq1}|\Delta_i^n B|^2\big(g_m(b_i^n)+g_m(b_{i+1}^n)\big)\leq C\int_0^T g_m(B(s))\,ds\tag{30}$$
almost surely. As $\|g_m\|_{L^p}\to0$, we may pass to a deterministic subsequence with $G:=\sum_m g_m\in L^p$. Lemma A.1 applied to $G^p$ and Hölder's inequality show that $\int_0^T G(B(s))\,ds<\infty$ almost surely outside a polar set. In particular the right-hand side of (30) tends to zero along this subsequence.

It remains to consider the first interval, since $x=b_0^n$ need not be a Lebesgue point of $\nabla F$. For every fixed $m$, continuity of $H_m(B(\cdot))$ and finiteness of $\nabla H_m(x)$ show that the first Taylor remainder tends to zero. Applying the second inequality of Theorem 2.1 with the gradient evaluated at $b_1^n$ instead, and using Lemma 2.2 at $b_1^n$, we obtain
\begin{align*}
&|H_m(x)-H_m(b_1^n)+\nabla H_m(b_1^n)\cdot\Delta_0^n B|\\
&\qquad\leq C_d\int_{Q_0^n}\frac{|\nabla^2 H_m(z)|}{|z-x|^{d-2}}\,dz+C_d|\Delta_0^n B|^2g_m(b_1^n).
\end{align*}
The first term tends to zero since $Q_0^n\subset B(x,|\Delta_0^n B|)$ shrinks to $x$ and Lemma A.1 gives integrability of $|\nabla^2 H_m(z)|\nu(|z-x|)$ outside a polar set (the order-two kernel is bounded by a constant times $\nu$ on small balls). The second term tends to zero by the uniform convergence of the nonnegative right endpoint sums (20) for $g_m$, whose limit is continuous and vanishes at zero. Adding the two Taylor remainders controls the first covariation increment, so this increment also tends to zero."""),
    ],
    "Main/Remark56": [
        _box(24, r"""Remark 5.6 (itosobolev.tex ll. 1034–1036)""",
             r"""**Remark 5.6.** The proof of Proposition 5.5 uses balancedness of the partition only to control the left endpoint terms in (30). In fact, it suffices that $\sup_{n,\,i\geq1}\Delta t_i^n/\Delta t_{i-1}^n<\infty$. No condition on the ratio of successive mesh sizes is imposed. For the right endpoint sums and for the generalized integral of Proposition 5.4, neither of these restrictions is needed."""),
    ],
    "Main/SmoothItoAt": [
        _box(18, r"""proof of Theorem 5.1, the smooth pathwise Itô formula (itosobolev.tex ll. 882–885)""",
             r"""Finally, the smooth pathwise Ito formula gives
$$
\int_0^t\nabla F_m(\omega(s))\,d^\pi\omega(s)=F_m(\omega(t))-F_m(\omega(0))-\frac12[\nabla F_m(\omega),\omega]_\pi(t).
$$"""),
    ],
    "Main/SuccessiveRatioBound": [
        _box(28, r"""Lemma C.1, the ratio $M_2$ (AppendixC.tex ll. 4–7)""",
             r"""Let $1<p<\infty$, let $\pi$ satisfy (16) with $r=\min(p,2)$, and suppose that
$$
M_2:=\sup_{n,\,1\leq i<m(n)}\frac{\Delta t_i^n}{\Delta t_{i-1}^n}<\infty.
$$"""),
    ],
    "Main/Theorem51": [
        _box(17, r"""Theorem 5.1 (itosobolev.tex ll. 829–859)""",
             r"""**Theorem 5.1 (Pathwise integration and weak change-of-variable formula).** Let $\omega\in Q^\pi([0,T];\mathbb R^d)$ satisfy (6), and let $F\in W^2_{\omega,\pi}$. For any sequence $(F_m)_{m\geq1}$ satisfying Definition 4.3, there exists a unique
$$
\mathcal T_{\omega,\pi}(\nabla^2 F)\in L^1(\mu_\omega^T;\mathbb S^d)
$$
where $\mathbb S^d$ denotes the space of symmetric $d\times d$ matrices, such that
$$\nabla^2 F_m\longrightarrow\mathcal T_{\omega,\pi}(\nabla^2 F)
\quad\text{in }L^1(\mu_\omega^T).\tag{9}$$
This trace of the weak Hessian is independent of the approximating sequence and satisfies
$$\|\mathcal T_{\omega,\pi}(\nabla^2 F)\|_{L^1(\mu_\omega^T)}=\|\nabla^2 F\|_{W^0_{\omega,\pi}}.\tag{10}$$
For every $t\in[0,T]$, the limits
\begin{align*}
\int_0^t\nabla F(\omega(s))\,d^\pi\omega(s)
&:=\lim_{m\to\infty}\int_0^t\nabla F_m(\omega(s))\,d^\pi\omega(s),\tag{11}\\
[\nabla F(\omega),\omega]_\pi(t)
&:=\lim_{m\to\infty}[\nabla F_m(\omega),\omega]_\pi(t)\tag{12}\end{align*}
exist and are independent of the approximating sequence. The convergence in (12) holds in total variation on $[0,T]$, and
$$[\nabla F(\omega),\omega]_\pi(t)=\int_0^t
\left\langle\mathcal T_{\omega,\pi}(\nabla^2 F)(\omega(s)),d[\omega]_\pi(s)\right\rangle.\tag{13}$$
In particular the generalized covariation is a continuous function of finite variation, vanishing at zero. We have the change of variable formula
$$F(\omega(t))-F(\omega(0))=\int_0^t\nabla F(\omega(s))\,d^\pi\omega(s)+\frac12[\nabla F(\omega),\omega]_\pi(t).\tag{14}$$"""),
    ],
    "Main/Theorem51CovariationBound": [
        _box(18, r"""proof of Theorem 5.1, the covariation bound (itosobolev.tex ll. 874–882)""",
             r"""Since the matrix-valued measure $d[\omega]_\pi$ is positive semidefinite, its Radon--Nikodym derivative with respect to $d\operatorname{tr}[\omega]_\pi$ is a positive semidefinite matrix $A_\omega(s)$ of trace one, almost everywhere with respect to the latter measure. The right-hand side of (13) is defined as
$$
\int_0^t\langle\mathcal T_{\omega,\pi}(\nabla^2 F)(\omega(s)),A_\omega(s)\rangle\,d\operatorname{tr}[\omega]_\pi(s).
$$
It is independent of the $\mu_\omega^T$-representative of the trace. Proposition 3.1 and $|A_\omega|\leq1$ imply that the total variation of the difference between $[\nabla F_m(\omega),\omega]_\pi$ and this function is bounded by
$$
\|\nabla^2 F_m-\mathcal T_{\omega,\pi}(\nabla^2 F)\|_{L^1(\mu_\omega^T)},
$$
which tends to zero."""),
    ],
    "Main/Theorem51Steps": [
        _box(17, r"""proof of Theorem 5.1 (itosobolev.tex ll. 860–887)""",
             r"""*Proof.* For continuous $h$ on $\mathbb R^d$, Lemma 4.2 yields
$$\|h\|_{W^0_{\omega,\pi}}=\int_{\mathbb R^d}|h(z)|\,d\mu_\omega^T(z),\tag{15}$$
since the measures $L_\omega^{\pi_n}(z)\,dz$ have supports in a common compact set. Applying (15) to $\nabla^2 F_m-\nabla^2 F_k$, we obtain
\begin{align*}
\|\nabla^2 F_m-\nabla^2 F_k\|_{L^1(\mu_\omega^T)}
&=\|\nabla^2 F_m-\nabla^2 F_k\|_{W^0_{\omega,\pi}}\\
&\leq\|\nabla^2 F_m-\nabla^2 F\|_{W^0_{\omega,\pi}}
+\|\nabla^2 F_k-\nabla^2 F\|_{W^0_{\omega,\pi}}.
\end{align*}
The right-hand side tends to zero by (8). Completeness of $L^1(\mu_\omega^T;\mathbb S^d)$ gives (9). Applying the same estimate to the difference of Hessians from two approximating sequences shows that their limits coincide. By the reverse triangle inequality for the seminorm, (15) then gives (10).

Since the matrix-valued measure $d[\omega]_\pi$ is positive semidefinite, its Radon--Nikodym derivative with respect to $d\operatorname{tr}[\omega]_\pi$ is a positive semidefinite matrix $A_\omega(s)$ of trace one, almost everywhere with respect to the latter measure. The right-hand side of (13) is defined as
$$
\int_0^t\langle\mathcal T_{\omega,\pi}(\nabla^2 F)(\omega(s)),A_\omega(s)\rangle\,d\operatorname{tr}[\omega]_\pi(s).
$$
It is independent of the $\mu_\omega^T$-representative of the trace. Proposition 3.1 and $|A_\omega|\leq1$ imply that the total variation of the difference between $[\nabla F_m(\omega),\omega]_\pi$ and this function is bounded by
$$
\|\nabla^2 F_m-\mathcal T_{\omega,\pi}(\nabla^2 F)\|_{L^1(\mu_\omega^T)},
$$
which tends to zero. This proves (12) and (13). The limit is continuous since $d\operatorname{tr}[\omega]_\pi$ has no atoms. Finally, the smooth pathwise Ito formula gives
$$
\int_0^t\nabla F_m(\omega(s))\,d^\pi\omega(s)=F_m(\omega(t))-F_m(\omega(0))-\frac12[\nabla F_m(\omega),\omega]_\pi(t).
$$
Passing to the limit using (8) and (12) proves (11) and (14), as well as independence of the approximating sequence."""),
    ],
    "Main/Theorem51Trace": [
        _box(17, r"""proof of Theorem 5.1, the trace of the weak Hessian (itosobolev.tex ll. 861–872)""",
             r"""For continuous $h$ on $\mathbb R^d$, Lemma 4.2 yields
$$\|h\|_{W^0_{\omega,\pi}}=\int_{\mathbb R^d}|h(z)|\,d\mu_\omega^T(z),\tag{15}$$
since the measures $L_\omega^{\pi_n}(z)\,dz$ have supports in a common compact set. Applying (15) to $\nabla^2 F_m-\nabla^2 F_k$, we obtain
\begin{align*}
\|\nabla^2 F_m-\nabla^2 F_k\|_{L^1(\mu_\omega^T)}
&=\|\nabla^2 F_m-\nabla^2 F_k\|_{W^0_{\omega,\pi}}\\
&\leq\|\nabla^2 F_m-\nabla^2 F\|_{W^0_{\omega,\pi}}
+\|\nabla^2 F_k-\nabla^2 F\|_{W^0_{\omega,\pi}}.
\end{align*}
The right-hand side tends to zero by (8). Completeness of $L^1(\mu_\omega^T;\mathbb S^d)$ gives (9). Applying the same estimate to the difference of Hessians from two approximating sequences shows that their limits coincide. By the reverse triangle inequality for the seminorm, (15) then gives (10)."""),
    ],
    "Main/Theorem52": [
        _box(19, r"""Theorem 5.2 (itosobolev.tex ll. 898–913)""",
             r"""**Theorem 5.2 (Convergence of weighted occupation measures).** Let $1<p<\infty$ and let $\pi$ satisfy (16) with $r=\min(p,2)$. For each  finite-valued function $h\in L^p_{\rm loc}(\mathbb R^d)$ there exists a polar set $E_h$ such that, for every $x\notin E_h$, almost surely,
$$\sup_{0\leq t\leq T}\left|\sum_{t_{i+1}^n\leq t}\int_{\mathbb R^d} h(z)L_B^{n,i}(z)\,dz-d\int_0^t h(B(s))\,ds\right|\longrightarrow0.\tag{17}$$
In particular,
$$\|h\|_{W^0_{B,\pi}}=d\int_0^T|h(B(s))|\,ds<\infty.\tag{18}$$
On the same event (enlarging $E_h$ if necessary), the right endpoint sums satisfy
\begin{align*}
\sum_{t_{i+1}^n\leq t}\Delta t_i^n h(b_{i+1}^n)&\longrightarrow\int_0^t h(B(s))\,ds,\tag{19}\\
\sum_{t_{i+1}^n\leq t}|\Delta_i^n B|^2 h(b_{i+1}^n)&\longrightarrow d\int_0^t h(B(s))\,ds,\tag{20}\end{align*}
uniformly in $t\in[0,T]$."""),
    ],
    "Main/Theorem52Original": [
        _box(19, r"""Theorem 5.2 (itosobolev.tex ll. 898–913)""",
             r"""**Theorem 5.2 (Convergence of weighted occupation measures).** Let $1<p<\infty$ and let $\pi$ satisfy (16) with $r=\min(p,2)$. For each  finite-valued function $h\in L^p_{\rm loc}(\mathbb R^d)$ there exists a polar set $E_h$ such that, for every $x\notin E_h$, almost surely,
$$\sup_{0\leq t\leq T}\left|\sum_{t_{i+1}^n\leq t}\int_{\mathbb R^d} h(z)L_B^{n,i}(z)\,dz-d\int_0^t h(B(s))\,ds\right|\longrightarrow0.\tag{17}$$
In particular,
$$\|h\|_{W^0_{B,\pi}}=d\int_0^T|h(B(s))|\,ds<\infty.\tag{18}$$
On the same event (enlarging $E_h$ if necessary), the right endpoint sums satisfy
\begin{align*}
\sum_{t_{i+1}^n\leq t}\Delta t_i^n h(b_{i+1}^n)&\longrightarrow\int_0^t h(B(s))\,ds,\tag{19}\\
\sum_{t_{i+1}^n\leq t}|\Delta_i^n B|^2 h(b_{i+1}^n)&\longrightarrow d\int_0^t h(B(s))\,ds,\tag{20}\end{align*}
uniformly in $t\in[0,T]$."""),
    ],
    "Main/WeakCovariation": [
        _box(17, r"""Theorem 5.1, eqs. (12)–(13) (itosobolev.tex ll. 843–854)""",
             r"""For every $t\in[0,T]$, the limits
\begin{align*}
\int_0^t\nabla F(\omega(s))\,d^\pi\omega(s)
&:=\lim_{m\to\infty}\int_0^t\nabla F_m(\omega(s))\,d^\pi\omega(s),\tag{11}\\
[\nabla F(\omega),\omega]_\pi(t)
&:=\lim_{m\to\infty}[\nabla F_m(\omega),\omega]_\pi(t)\tag{12}\end{align*}
exist and are independent of the approximating sequence. The convergence in (12) holds in total variation on $[0,T]$, and
$$[\nabla F(\omega),\omega]_\pi(t)=\int_0^t
\left\langle\mathcal T_{\omega,\pi}(\nabla^2 F)(\omega(s)),d[\omega]_\pi(s)\right\rangle.\tag{13}$$"""),
    ],
    "Main/WeakPathwiseIntegral": [
        _box(17, r"""Theorem 5.1, eq. (11) (itosobolev.tex ll. 843–850)""",
             r"""For every $t\in[0,T]$, the limits
\begin{align*}
\int_0^t\nabla F(\omega(s))\,d^\pi\omega(s)
&:=\lim_{m\to\infty}\int_0^t\nabla F_m(\omega(s))\,d^\pi\omega(s),\tag{11}\\
[\nabla F(\omega),\omega]_\pi(t)
&:=\lim_{m\to\infty}[\nabla F_m(\omega),\omega]_\pi(t)\tag{12}\end{align*}
exist and are independent of the approximating sequence."""),
    ],
    "Occupation/ApproximatingSequence": [
        _box(13, r"""Definition 4.3, eq. (8) (itosobolev.tex ll. 488–495)""",
             r"""for which there
exists a sequence $(F_m)_{m\geq1}\subset C_b^2(\mathbb R^d)\cap W^{2,1}(\mathbb R^d)$ satisfying
$$\begin{aligned}
F_m(\omega(t))&\longrightarrow F(\omega(t)),\qquad t\in[0,T],\\
\|\nabla^2F_m-\nabla^2F\|_{W^0_{\omega,\pi}}&\longrightarrow0.
\end{aligned}\tag{8}$$"""),
    ],
    "Occupation/DiscreteLocalTime": [
        _box(15, r"""Remark 4.5, discrete local times (itosobolev.tex ll. 664–693)""",
             r"""**Remark 4.5 (One dimensional case).**  When $d=1$, the seminorm of Definition  4.3 may be related to the
discrete local times of Davis--Obłój--Siorpaes [DOS18] as follows.
Let $\lambda_T^{n,+}$ denote the discrete local time of $\omega$
along $\pi_n$, and let $\lambda_T^{n,-}$ denote the discrete local
time of the reversed path $\overleftarrow{\omega}(t):=\omega(T-t)$
along the time-reversed partition $\overleftarrow{\pi}_n$. Up to the
irrelevant choice of interval endpoints,
$$
L_{\omega}^{\pi_n}(u) =
\frac12
\left(
\lambda_{T}^{n,+}(u)+\lambda_{T}^{n,-}(u)
\right).
$$
Indeed, for a single increment from $a$ to $b$, the forward and
reversed discrete local-time contributions are
$$
2|b-u|\mathbf{1}_{[a\wedge b,a\vee b)}(u)\quad
{\rm and}
\quad
2|a-u|\mathbf{1}_{[a\wedge b,a\vee b)}(u),
$$
respectively. Their half-sum is
$|b-a|\mathbf{1}_{[a\wedge b,a\vee b)}(u),$
which is precisely the corresponding contribution to
$L_{\omega}^{\pi_n}$ in dimension one."""),
    ],
    "Occupation/DiscreteOccupationDensity": [
        _box(11, r"""Section 4.1, eq. (7) (itosobolev.tex ll. 412–437)""",
             r"""Let $\pi_n := \{0 = t_0^n < t_1^n < ... < t^n_{m(n)} = T\}$ be a sequence of partitions of $[0, T]$, and  $\omega\in C([0,T],\mathbb R^d)$ be a path with finite quadratic variation $[\omega]_{\pi}$ along the partitions $\pi_n$ with (6).

Motivated by the order-two potential estimate in Lemma 2.2,  we introduce the following sequence of functions in $L^1({\mathbb{R}}^d)$, which resemble the approximations of semimartingale local time in dimension $d=1$ defined in [Ber87, PP15, CD23, CP19, CJ24, DOS18]:
$$    L^{\pi_n}_{\omega}(x):= \sum_{i=0}^{m(n)-1} \underbrace{c_{d} \left(\frac 1 {|x - \omega(t^n_i)|^{d-2}}\, +\, \frac 1 {|x - \omega(t^n_{i+1})|^{d-2}}\right) 1_{Q^n_i}(x)}_{L^{n,i}_\omega(x)}\tag{7}$$
If $\omega(t_{i+1}^n)=\omega(t_i^n)$, we set
$L_{\omega}^{n,i}\equiv 0$.

Here, $Q^n_i:=\left\{x\colon \left|x- \frac{\omega(t^n_i)\,+\,\omega(t^n_{i+1})}{2}\right|\leq \frac{|\omega(t^n_{i+1})\,-\,\omega(t^n_i)|}2\right\}$, and the constant $c_d$ is chosen such that
$$
c_d
:=
\left[
\int_{B(0,1/2)}
\left(
\frac{1}{\left|x-\frac12 e_1\right|^{d-2}} +
\frac{1}{\left|x+\frac12 e_1\right|^{d-2}}
\right)\,dx
\right]^{-1} =
\frac{2}{|B(0,1)|}.
$$
so that by homogeneity $\int_{{\mathbb{R}}^d} L^{n,i}_{\omega}(x) dx=|\omega(t^n_{i+1})\,-\,\omega(t^n_i)|^2$ and $$\int_{{\mathbb{R}}^d} L^{\pi_n}_{\omega}(x) dx= \sum_{i=0}^{m(n)-1} |\omega(t^n_{i+1})\,-\,\omega(t^n_i)|^2.$$"""),
    ],
    "Occupation/IncrementBall": [
        _box(11, r"""Section 4.1, the balls $Q^n_i$ (itosobolev.tex l. 422)""",
             r"""Here, $Q^n_i:=\left\{x\colon \left|x- \frac{\omega(t^n_i)\,+\,\omega(t^n_{i+1})}{2}\right|\leq \frac{|\omega(t^n_{i+1})\,-\,\omega(t^n_i)|}2\right\}$"""),
    ],
    "Occupation/Lemma42": [
        _box(12, r"""Lemma 4.2 (itosobolev.tex ll. 443–454)""",
             r"""**Lemma 4.2.** For any path $\omega\in Q^{\pi}([0,T],\mathbb R^d)$ satisfying (6), the sequence $L^{\pi_n}_{\omega}$ converges weakly to the weighted occupation  measure $\mu^T_{\omega}$ defined by
$$
\forall A\in {\cal B}(\mathbb{R}^d),\qquad \mu^T_{\omega}(A):= {\rm tr}\int_0^T 1_A(\omega(t)) {\rm d} [\omega]_{\pi} (t).
$$
For every $\phi\in C_c(\mathbb R^d)$,
$$
\int_{\mathbb R^d}\phi(x)L^{\pi_n}_\omega(x)\,dx
\xrightarrow{n\to\infty}\int_{\mathbb R^d}\phi(x)\,d\mu_\omega^T(x)
=\int_0^T\phi(\omega(s))\,d\operatorname{tr}[\omega]_\pi(s).
$$"""),
    ],
    "Occupation/OccupationConstant": [
        _box(11, r"""Section 4.1, the constant $c_d$ (itosobolev.tex ll. 422–437)""",
             r"""the constant $c_d$ is chosen such that
$$
c_d
:=
\left[
\int_{B(0,1/2)}
\left(
\frac{1}{\left|x-\frac12 e_1\right|^{d-2}} +
\frac{1}{\left|x+\frac12 e_1\right|^{d-2}}
\right)\,dx
\right]^{-1} =
\frac{2}{|B(0,1)|}.
$$
so that by homogeneity $\int_{{\mathbb{R}}^d} L^{n,i}_{\omega}(x) dx=|\omega(t^n_{i+1})\,-\,\omega(t^n_i)|^2$ and $$\int_{{\mathbb{R}}^d} L^{\pi_n}_{\omega}(x) dx= \sum_{i=0}^{m(n)-1} |\omega(t^n_{i+1})\,-\,\omega(t^n_i)|^2.$$"""),
    ],
    "Occupation/OccupationSeminorm": [
        _box(13, r"""Section 4.2, the seminorm (itosobolev.tex ll. 476–483)""",
             r"""For a measurable scalar-, vector- or matrix-valued function $h$, define
$$
\|h\|_{W^0_{\omega,\pi}}:=\limsup_{n\to\infty}
\int_{\mathbb R^d}|h(x)|L^{\pi_n}_\omega(x)\,dx,
$$
where $|\cdot|$ denotes the Euclidean or Frobenius norm, as appropriate.
This is an extended-valued seminorm on equivalence classes modulo
Lebesgue-null sets, and a seminorm on its finite domain."""),
    ],
    "Occupation/PathwiseSobolevSpace": [
        _box(13, r"""Definition 4.3 (itosobolev.tex ll. 484–496)""",
             r"""**Definition 4.3 (Pathwise Sobolev space $W^2_{\omega,\pi}$).** Let $\omega\in Q^\pi([0,T],\mathbb R^d)$ satisfy (6).
Define $W^2_{\omega,\pi}$ to be the set of $F\in W^{2,1}(\mathbb R^d)$
for which the precise representative (3) of $F$ exists
and is finite at every point of $\omega([0,T])$, and for which there
exists a sequence $(F_m)_{m\geq1}\subset C_b^2(\mathbb R^d)\cap W^{2,1}(\mathbb R^d)$ satisfying
$$\begin{aligned}
F_m(\omega(t))&\longrightarrow F(\omega(t)),\qquad t\in[0,T],\\
\|\nabla^2F_m-\nabla^2F\|_{W^0_{\omega,\pi}}&\longrightarrow0.
\end{aligned}\tag{8}$$"""),
    ],
    "Occupation/Remark44": [
        _box(13, r"""Remark 4.4 (itosobolev.tex ll. 517–554, 654–662)""",
             r"""**Remark 4.4 (Case of paths with weighted occupation density).**
Let
$$
\omega\in C([0,T];\mathbb{R}^{d})
\cap Q^{\pi}([0,T];\mathbb{R}^{d}),
$$
and suppose that there exists a
nonnegative function
$\ell^{\omega,\pi}_{T}\in L^{r}(\mathbb{R}^{d})$
such that
$$
L_{\omega}^{\pi_n}
\rightharpoonup
\ell^{\omega,\pi}_{T}
\qquad\text{in }L^{r}(\mathbb{R}^{d}),
$$
where the admissible range of exponents is
$$
\begin{cases}
1<r\leq\infty,& d=1,2,\\
1<r<d/(d-2),& d\geq3,
\end{cases}
$$
and weak convergence is replaced by weak-$*$ convergence when
$r=\infty$. Indeed, for $d=1,2$ each discrete density is bounded and
has compact support. For $d\geq3$, each nonzero single-increment density
has a singularity of order $|z-a|^{2-d}$ at an endpoint $a$ of its
increment ball. A neighbourhood of $a$ in the ball contains a truncated
cone of positive solid angle. Integration in polar coordinates then
shows that this density belongs to $L^r$ if and only if $r<d/(d-2)$
(for $1\leq r\leq\infty$). Since the densities are nonnegative,
the same restriction holds for every nonzero $L_\omega^{\pi_n}$.
The identically zero densities are of course an exception.
Let $r'=r/(r-1)$, with $r'=1$ when $r=\infty$; in particular,
$r'>d/2$ when $d\geq3$.

[...]

The assumption of weak $L^r$ convergence is in particular not satisfied
by paths whose range has Lebesgue measure zero and whose quadratic variation
has nonzero trace, since their weighted occupation measure is singular
with respect to Lebesgue measure. This is the case almost surely for
Brownian motion in dimension $d\geq2$: singletons are polar in these
dimensions, so Fubini's theorem implies that the Brownian range has
Lebesgue measure zero. The Brownian trace results in Section 5
do not require an occupation density."""),
    ],
    "Occupation/Remark45": [
        _box(16, r"""Remark 4.5, left sums and covariation sums (itosobolev.tex ll. 782–802)""",
             r"""For $F\in W^2_{\omega,\pi}$, the one-dimensional integral and
covariation in Theorem 5.1 also agree with the
usual limits of left sums and covariation sums along $\pi$. To see this,
write $H=F-F_m$ with $(F_m)$ as in Definition 4.3.
Since $H'$ is absolutely continuous, for any completed increment
from $a$ to $b$ we have
\begin{align*}
|(H'(b)-H'(a))(b-a)|
&\leq |b-a|\int_{a\wedge b}^{a\vee b}|H''(u)|\,du,\\
|H(b)-H(a)-H'(a)(b-a)|
&\leq |b-a|\int_{a\wedge b}^{a\vee b}|H''(u)|\,du.
\end{align*}
In each case the sum over completed increments is bounded by
$$
\int_{\mathbb R}|H''(u)|L^{\pi_n}_\omega(u)\,du.
$$
For fixed $m$, the contribution of the single truncated increment
at $t$ tends to zero by continuity of $H$ and $H'$ and
(6). Using the telescoping sum for the second estimate,
then taking the limsup in $n$ and letting $m\to\infty$ in
(8), proves the two identifications."""),
    ],
    "Occupation/WeightedOccupationMeasure": [
        _box(12, r"""Lemma 4.2, the weighted occupation measure (itosobolev.tex ll. 443–447)""",
             r"""**Lemma 4.2.** For any path $\omega\in Q^{\pi}([0,T],\mathbb R^d)$ satisfying (6), the sequence $L^{\pi_n}_{\omega}$ converges weakly to the weighted occupation  measure $\mu^T_{\omega}$ defined by
$$
\forall A\in {\cal B}(\mathbb{R}^d),\qquad \mu^T_{\omega}(A):= {\rm tr}\int_0^T 1_A(\omega(t)) {\rm d} [\omega]_{\pi} (t).
$$"""),
    ],
    "Smooth/Corollary32": [
        _box(10, r"""Corollary 3.2 (itosobolev.tex ll. 383–395)""",
             r"""**Corollary 3.2.** Let $\omega \in C([0,T], {\mathbb{R}}^d)\cap Q^\pi([0, T], \mathbb{R}^d)$ satisfy (6), and let $f\in C^2_b(\mathbb{R}^d, {\mathbb{R}})$. Then, for every $t\in[0,T]$,
$$
f(\omega(t))=f(\omega(0))+\int_0^t\nabla f(\omega(s))\,d^\pi\omega(s)
+\frac12[\nabla f(\omega),\omega]_\pi(t),
$$
where the integral is the limit of the left Riemann sums
$$
\int_0^t\nabla f(\omega(s))\,d^\pi\omega(s)
:=\lim_{n\to\infty}\sum_{t_k^n<t}\nabla f(\omega(t_k^n))\cdot
\big(\omega(t_{k+1}^n\wedge t)-\omega(t_k^n)\big).
$$"""),
    ],
    "Smooth/DiscreteQuadraticVariation": [
        _box(9, r"""Section 3, eq. (5) (itosobolev.tex ll. 308–311)""",
             r"""Let us recall the definition of pathwise quadratic variation along a sequence of time partitions [Föl81, AC17] in the continuous case. Consider a sequence $\pi_n = \{0 = t_0^n < t_1^n < ... < t^n_{m(n)} = T\}$ of partitions of $[0, T]$. A continuous path $x \in C^0([0, T], \mathbb{R})$ is said to have finite **quadratic variation** along the sequence of partition $\pi = (\pi_n)_{n \geq 1}$ if for all $t \in [0, T]$ the limit
\begin{align*}
[x]_\pi(t) := \lim_{n \rightarrow \infty} \sum_{t^n_{i + 1} \leq t}\left(x(t_{i+1}^n) - x(t_i^n)\right)^2 < \infty\tag{5}\end{align*}"""),
    ],
    "Smooth/FollmerIntegral": [
        _box(10, r"""Corollary 3.2, the left Riemann sums (itosobolev.tex ll. 389–394)""",
             r"""where the integral is the limit of the left Riemann sums
$$
\int_0^t\nabla f(\omega(s))\,d^\pi\omega(s)
:=\lim_{n\to\infty}\sum_{t_k^n<t}\nabla f(\omega(t_k^n))\cdot
\big(\omega(t_{k+1}^n\wedge t)-\omega(t_k^n)\big).
$$"""),
    ],
    "Smooth/FollmerItoFormula": [
        _box(11, r"""proof of Corollary 3.2, the Föllmer–Itô formula (itosobolev.tex ll. 398–401)""",
             r"""By the Föllmer--Itô change of variable formula [Föl81], applied to the partitions truncated at $t$,
$$
f(\omega(t)) = f(\omega(0)) + \int_0^t \nabla f(\omega)d^\pi\omega + \frac{1}{2}\int_0^t \langle\nabla^2 f(\omega),\, d[\omega]_\pi(s)\rangle.
$$"""),
    ],
    "Smooth/HasQuadraticVariation": [
        _box(9, r"""Section 3, quadratic covariation (itosobolev.tex ll. 314–323)""",
             r"""The definition in the case where the path $x$ is $d$-dimensional is slightly different. A path $x = (x^1, ..., x^d) \in C^0([0, T], \mathbb{R}^d)$ is said to have finite quadratic variation along $\pi$ if $x^i \in Q^\pi([0, T], \mathbb{R})$ for all $i = 1, \ldots, d$ and if $x^i + x^j \in Q^\pi([0, T], \mathbb{R})$ for all $i, j = 1, \ldots, d$. If this is the case, then we have:
\begin{align*}
\sum_{t_k^n \in \pi_n, t_{k+1}^n \leq  t} \left(x^i(t_{k+1}^n) - x^i(t_k^n)\right) \cdot \left(x^j(t_{k+1}^n) - x^j(t_k^n)\right)
\\
\xrightarrow{n \to\infty}[x]_{ij}(t) = \frac{[x^i+x^j](t) - [x^i](t) - [x^j](t)}{2}.
\end{align*}
The matrix function $[x]_\pi : [0,T]\to S_d^+$, whose elements $[x]_{ij}$
are defined as above, is called the quadratic covariation of $x$. Its
increments are positive semidefinite, so $d[x]_\pi$ is a positive
semidefinite matrix-valued measure."""),
    ],
    "Smooth/HasScalarQuadraticVariation": [
        _box(9, r"""Section 3, eq. (5) (itosobolev.tex ll. 308–313)""",
             r"""Let us recall the definition of pathwise quadratic variation along a sequence of time partitions [Föl81, AC17] in the continuous case. Consider a sequence $\pi_n = \{0 = t_0^n < t_1^n < ... < t^n_{m(n)} = T\}$ of partitions of $[0, T]$. A continuous path $x \in C^0([0, T], \mathbb{R})$ is said to have finite **quadratic variation** along the sequence of partition $\pi = (\pi_n)_{n \geq 1}$ if for all $t \in [0, T]$ the limit
\begin{align*}
[x]_\pi(t) := \lim_{n \rightarrow \infty} \sum_{t^n_{i + 1} \leq t}\left(x(t_{i+1}^n) - x(t_i^n)\right)^2 < \infty\tag{5}\end{align*}
exists and the    function $t\mapsto [x]_\pi(t)$  is a continuous  increasing function.
We denote the set of paths with finite quadratic variation along $\pi$ by $Q^\pi([0, T], \mathbb{R})$."""),
    ],
    "Smooth/PathOscillation": [
        _box(9, r"""Section 3, eq. (6) (itosobolev.tex ll. 325–330)""",
             r"""In the sequel we will fix a sequence of partitions $\pi$ and assume that
\begin{align*}
osc(\omega, \pi_n) :=\max_{i=\overline{0,\, m(n)-1}}\sup_{t\in [t^n_i, t^n_{i+1}]}|\omega(t) - \omega(t^n_i)| \rightarrow 0.\tag{6}\end{align*}

Alternatively we can assume $|\pi_n| \rightarrow 0$, where $|\pi_n| := \sup\{|t_{i + 1}^n - t_i^n|, i = 0, \ldots, m(n)-1 \}$ denotes the mesh size of the partition $\pi_n$. This will imply (6) due to the continuity of $\omega.$"""),
    ],
    "Smooth/PathwiseCovariation": [
        _box(9, r"""Proposition 3.1 (itosobolev.tex ll. 333–344)""",
             r"""**Proposition 3.1.** Let $\omega \in C^0([0,T], {\mathbb{R}}^d)\cap Q^\pi([0, T], \mathbb{R}^d)$ satisfying (6). For any $f\in C^1_b(\mathbb{R}^d, {\mathbb{R}}^d)$ the limit
\begin{align*}
[f(\omega),\omega]_\pi(t)
&:=\lim_{n\to\infty}\sum_{k=0}^{m(n)-1}
\big(f(\omega(t^n_{k+1}\wedge t))-f(\omega(t^n_k\wedge t))\big)\\
&\qquad\qquad\cdot\big(\omega(t^n_{k+1}\wedge t)-\omega(t^n_k\wedge t)\big)
\end{align*}
exists, and is equal to the Riemann–Stieltjes integral
$$
\int_0^t \langle \nabla f(\omega(u)),\, d[\omega]_{\pi}(u)\rangle.
$$"""),
    ],
    "Smooth/Proposition31": [
        _box(9, r"""Proposition 3.1 (itosobolev.tex ll. 333–344)""",
             r"""**Proposition 3.1.** Let $\omega \in C^0([0,T], {\mathbb{R}}^d)\cap Q^\pi([0, T], \mathbb{R}^d)$ satisfying (6). For any $f\in C^1_b(\mathbb{R}^d, {\mathbb{R}}^d)$ the limit
\begin{align*}
[f(\omega),\omega]_\pi(t)
&:=\lim_{n\to\infty}\sum_{k=0}^{m(n)-1}
\big(f(\omega(t^n_{k+1}\wedge t))-f(\omega(t^n_k\wedge t))\big)\\
&\qquad\qquad\cdot\big(\omega(t^n_{k+1}\wedge t)-\omega(t^n_k\wedge t)\big)
\end{align*}
exists, and is equal to the Riemann–Stieltjes integral
$$
\int_0^t \langle \nabla f(\omega(u)),\, d[\omega]_{\pi}(u)\rangle.
$$"""),
    ],
    "Sobolev/DimOne": [
        _box(15, r"""Remark 4.5, dimension one (itosobolev.tex ll. 664–666)""",
             r"""**Remark 4.5 (One dimensional case).**  When $d=1$, the seminorm of Definition  4.3 may be related to the
discrete local times of Davis--Obłój--Siorpaes [DOS18] as follows."""),
    ],
    "Sobolev/HardyLittlewood": [
        _box(6, r"""Section 2.1, the maximal functions $M_R$ and $M$ (itosobolev.tex ll. 137–141)""",
             r"""Recall the Hardy--Littlewood maximal functions
$$
M_Rf(x):=\sup_{0<r\leq R}\fint_{B(x,r)}|f(y)|\,dy,
\qquad Mf(x):=\sup_{r>0}\fint_{B(x,r)}|f(y)|\,dy.
$$"""),
    ],
    "Sobolev/IsLebesguePoint": [
        _box(6, r"""Section 2.1, precise representatives at Lebesgue points (itosobolev.tex ll. 103–110)""",
             r"""For a Sobolev function $f\in W^{k,p}(\mathbb R^d)$, we use the precise
representatives of $f$ and its weak derivatives wherever the following
limits exist and are finite:
$$D^\alpha f(x)=\lim_{r\downarrow0}\fint_{B(x,r)}D^\alpha f(y)\,dy,
\qquad |\alpha|\leq k.\tag{3}$$
In particular these representatives are defined at Lebesgue points."""),
    ],
    "Sobolev/IsWeakDerivative": [
        _box(6, r"""Section 2.1, weak derivatives $D^\alpha f$ (itosobolev.tex ll. 96–101)""",
             r"""For $k\in \mathbb {N} ,p\in [1,\infty ],$ denote by $W^{k,p}({\mathbb{R}}^d)$  the Sobolev space of functions $f\in L^p({\mathbb{R}}^d)$ such that for every multi-index $\alpha=(\alpha_1, \ldots, \alpha_d)\in \mathbf{N}^d$ with $|\alpha|:=\alpha_1\,+ \ldots\,+\, \alpha_d\leq k$,
$$
D^{\alpha }f=\frac {\partial ^{|\alpha |}f} { \partial x_{1}^{\alpha _{1}} \dots \partial x_{d}^{\alpha _{d}} }\in L^p({\mathbb{R}}^d).
$$
In what follows we denote $\nabla^m f$ the vector with components $D^{\alpha }f,\, |\alpha|= m$, and we identify $\nabla^2 f$  with the matrix
$[\frac {\partial ^{2}f} { \partial x_{i} \partial x_{j}}]_{i, j=1}^d.$"""),
    ],
    "Sobolev/IsWeakGradient": [
        _box(6, r"""Section 2.1, the gradient $\nabla^m f$ (itosobolev.tex ll. 96–101)""",
             r"""For $k\in \mathbb {N} ,p\in [1,\infty ],$ denote by $W^{k,p}({\mathbb{R}}^d)$  the Sobolev space of functions $f\in L^p({\mathbb{R}}^d)$ such that for every multi-index $\alpha=(\alpha_1, \ldots, \alpha_d)\in \mathbf{N}^d$ with $|\alpha|:=\alpha_1\,+ \ldots\,+\, \alpha_d\leq k$,
$$
D^{\alpha }f=\frac {\partial ^{|\alpha |}f} { \partial x_{1}^{\alpha _{1}} \dots \partial x_{d}^{\alpha _{d}} }\in L^p({\mathbb{R}}^d).
$$
In what follows we denote $\nabla^m f$ the vector with components $D^{\alpha }f,\, |\alpha|= m$, and we identify $\nabla^2 f$  with the matrix
$[\frac {\partial ^{2}f} { \partial x_{i} \partial x_{j}}]_{i, j=1}^d.$"""),
    ],
    "Sobolev/IsWeakHessian": [
        _box(6, r"""Section 2.1, the Hessian matrix $\nabla^2 f$ (itosobolev.tex ll. 100–101)""",
             r"""In what follows we denote $\nabla^m f$ the vector with components $D^{\alpha }f,\, |\alpha|= m$, and we identify $\nabla^2 f$  with the matrix
$[\frac {\partial ^{2}f} { \partial x_{i} \partial x_{j}}]_{i, j=1}^d.$"""),
    ],
    "Sobolev/Lemma22": [
        _box(6, r"""Lemma 2.2 (itosobolev.tex ll. 142–152)""",
             r"""**Lemma 2.2.** For $\alpha>0$ there exists $C_{\alpha,d}>0$ such that for every
$f\in L^1(Q)$ and $x\in Q$,
$$
I_Q^\alpha f(x)\leq C_{\alpha,d}\operatorname{diam}(Q)^\alpha
M_{\operatorname{diam}(Q)}f(x),
$$
where $f$ is extended by zero outside $Q$ when evaluating the maximal
function. The same estimate holds with the maximal function of any
integrable extension of $f$ to $\mathbb R^d$."""),
    ],
    "Sobolev/LocalMaximalFunction": [
        _box(6, r"""Section 2.1, $M_R f$ and $Mf$ (itosobolev.tex ll. 137–141)""",
             r"""Recall the Hardy--Littlewood maximal functions
$$
M_Rf(x):=\sup_{0<r\leq R}\fint_{B(x,r)}|f(y)|\,dy,
\qquad Mf(x):=\sup_{r>0}\fint_{B(x,r)}|f(y)|\,dy.
$$"""),
    ],
    "Sobolev/MemW": [
        _box(6, r"""Section 2.1, $W^{k,p}(\mathbb R^d)$ (itosobolev.tex ll. 96–99)""",
             r"""For $k\in \mathbb {N} ,p\in [1,\infty ],$ denote by $W^{k,p}({\mathbb{R}}^d)$  the Sobolev space of functions $f\in L^p({\mathbb{R}}^d)$ such that for every multi-index $\alpha=(\alpha_1, \ldots, \alpha_d)\in \mathbf{N}^d$ with $|\alpha|:=\alpha_1\,+ \ldots\,+\, \alpha_d\leq k$,
$$
D^{\alpha }f=\frac {\partial ^{|\alpha |}f} { \partial x_{1}^{\alpha _{1}} \dots \partial x_{d}^{\alpha _{d}} }\in L^p({\mathbb{R}}^d).
$$"""),
    ],
    "Sobolev/PreciseRepresentative": [
        _box(6, r"""Section 2.1, eq. (3) (itosobolev.tex ll. 103–113)""",
             r"""For a Sobolev function $f\in W^{k,p}(\mathbb R^d)$, we use the precise
representatives of $f$ and its weak derivatives wherever the following
limits exist and are finite:
$$D^\alpha f(x)=\lim_{r\downarrow0}\fint_{B(x,r)}D^\alpha f(y)\,dy,
\qquad |\alpha|\leq k.\tag{3}$$
In particular these representatives are defined at Lebesgue points.
Values at other points, where the limits do not exist or are infinite,
are not specified by this convention. In statements involving only
Lebesgue integration, any Borel representative may be used."""),
    ],
    "Sobolev/StandardMollification": [
        _box(19, r"""Corollary 5.3, the standard mollifications (itosobolev.tex ll. 921–926)""",
             r"""More precisely, for every $x\notin E_F$, there exists
$A_x\in\mathcal{B}(\Omega)$ with $\mathbb{P}_x(A_x)=1$
such that the sequence of standard mollifications
$F_m=\eta_m*F$ satisfies (8) on $A_x$,
with $F$ evaluated using its precise representative
(3). We have"""),
    ],
    "Sobolev/Theorem21": [
        _box(6, r"""Theorem 2.1 (itosobolev.tex ll. 120–135)""",
             r"""The following pointwise estimates are special cases of
[BH93, Theorem 2].
**Theorem 2.1.** There exists a constant $C_d$ such that for $f\in W^{1,1}(\mathbb R^d)$
and Lebesgue points $x,y\in Q$ of $f$,
$$
|f(y)-f(x)|\leq C_d\big(I_Q^1(|\nabla f|)(x)+I_Q^1(|\nabla f|)(y)\big).
$$
If $f\in W^{2,1}(\mathbb R^d)$, $x,y\in Q$ are Lebesgue points of $f$,
and $x$ is a Lebesgue point of $\nabla f$, then
\begin{align*}
|f(y)-f(x)-\nabla f(x)\cdot(y-x)|
&\leq C_d\big(I_Q^2(|\nabla^2 f|)(x)+I_Q^2(|\nabla^2 f|)(y)\\
&\hspace{18mm}+\operatorname{diam}(Q)I_Q^1(|\nabla^2 f|)(x)\big).
\end{align*}"""),
    ],
    "Sobolev/Theorem21First": [
        _box(6, r"""Theorem 2.1, first estimate (itosobolev.tex ll. 120–127)""",
             r"""The following pointwise estimates are special cases of
[BH93, Theorem 2].
**Theorem 2.1.** There exists a constant $C_d$ such that for $f\in W^{1,1}(\mathbb R^d)$
and Lebesgue points $x,y\in Q$ of $f$,
$$
|f(y)-f(x)|\leq C_d\big(I_Q^1(|\nabla f|)(x)+I_Q^1(|\nabla f|)(y)\big).
$$"""),
    ],
    "Sobolev/Theorem21Second": [
        _box(6, r"""Theorem 2.1, second estimate (itosobolev.tex ll. 128–135)""",
             r"""If $f\in W^{2,1}(\mathbb R^d)$, $x,y\in Q$ are Lebesgue points of $f$,
and $x$ is a Lebesgue point of $\nabla f$, then
\begin{align*}
|f(y)-f(x)-\nabla f(x)\cdot(y-x)|
&\leq C_d\big(I_Q^2(|\nabla^2 f|)(x)+I_Q^2(|\nabla^2 f|)(y)\\
&\hspace{18mm}+\operatorname{diam}(Q)I_Q^1(|\nabla^2 f|)(x)\big).
\end{align*}"""),
    ],
    "Sobolev/Theorem23": [
        _box(7, r"""Theorem 2.3 (itosobolev.tex ll. 160–177)""",
             r"""Applying Theorem 2.1 and Lemma 2.2
to the ball of diameter $|x-y|$ with endpoints $x,y$ gives the following
estimates (the case $x=y$ is immediate).
**Theorem 2.3.** There exists $C_d>0$ such that for $f\in W^{1,1}(\mathbb R^d)$ and
Lebesgue points $x,y$ of $f$,
$$
|f(y)-f(x)|\leq C_d\big(M_{|x-y|}(|\nabla f|)(x)
+M_{|x-y|}(|\nabla f|)(y)\big)|x-y|.
$$
If $f\in W^{2,1}(\mathbb R^d)$, $x,y$ are Lebesgue points of $f$,
and $x$ is a Lebesgue point of $\nabla f$, then
\begin{align*}
&|f(y)-f(x)-\nabla f(x)\cdot(y-x)|\\
&\qquad\leq C_d\big(M_{|x-y|}(|\nabla^2 f|)(x)
+M_{|x-y|}(|\nabla^2 f|)(y)\big)|x-y|^2.
\end{align*}"""),
    ],
    "Sobolev/Theorem23Steps": [
        _box(7, r"""Theorem 2.3 (itosobolev.tex ll. 160–177)""",
             r"""Applying Theorem 2.1 and Lemma 2.2
to the ball of diameter $|x-y|$ with endpoints $x,y$ gives the following
estimates (the case $x=y$ is immediate).
**Theorem 2.3.** There exists $C_d>0$ such that for $f\in W^{1,1}(\mathbb R^d)$ and
Lebesgue points $x,y$ of $f$,
$$
|f(y)-f(x)|\leq C_d\big(M_{|x-y|}(|\nabla f|)(x)
+M_{|x-y|}(|\nabla f|)(y)\big)|x-y|.
$$
If $f\in W^{2,1}(\mathbb R^d)$, $x,y$ are Lebesgue points of $f$,
and $x$ is a Lebesgue point of $\nabla f$, then
\begin{align*}
&|f(y)-f(x)-\nabla f(x)\cdot(y-x)|\\
&\qquad\leq C_d\big(M_{|x-y|}(|\nabla^2 f|)(x)
+M_{|x-y|}(|\nabla^2 f|)(y)\big)|x-y|^2.
\end{align*}"""),
    ],
    "Sobolev/WeakDerivReal": [
        _box(16, r"""Remark 4.5, absolute continuity of $H'$ (itosobolev.tex ll. 785–797)""",
             r"""Since $H'$ is absolutely continuous, for any completed increment
from $a$ to $b$ we have
\begin{align*}
|(H'(b)-H'(a))(b-a)|
&\leq |b-a|\int_{a\wedge b}^{a\vee b}|H''(u)|\,du,\\
|H(b)-H(a)-H'(a)(b-a)|
&\leq |b-a|\int_{a\wedge b}^{a\vee b}|H''(u)|\,du.
\end{align*}
In each case the sum over completed increments is bounded by
$$
\int_{\mathbb R}|H''(u)|L^{\pi_n}_\omega(u)\,du.
$$"""),
    ],
    "Sobolev/WeakDerivativeBasic": [
        _box(6, r"""Section 2.1, weak derivatives (itosobolev.tex ll. 96–99)""",
             r"""For $k\in \mathbb {N} ,p\in [1,\infty ],$ denote by $W^{k,p}({\mathbb{R}}^d)$  the Sobolev space of functions $f\in L^p({\mathbb{R}}^d)$ such that for every multi-index $\alpha=(\alpha_1, \ldots, \alpha_d)\in \mathbf{N}^d$ with $|\alpha|:=\alpha_1\,+ \ldots\,+\, \alpha_d\leq k$,
$$
D^{\alpha }f=\frac {\partial ^{|\alpha |}f} { \partial x_{1}^{\alpha _{1}} \dots \partial x_{d}^{\alpha _{d}} }\in L^p({\mathbb{R}}^d).
$$"""),
    ],
    "Sobolev/WeakLaplacian": [
        _box(20, r"""Proposition 5.4, the weak Laplacian (itosobolev.tex l. 959, 963)""",
             r"""where $\Delta F$ denotes the weak Laplacian.

[...]

The gradient and Laplacian may be evaluated using any  finite-valued Borel representative and $F$ is evaluated using (3)."""),
    ],
    "Stochastic/BrownianIncrements": [
        _box(26, r"""Appendix B, increments of $B$ (AppendixB.tex ll. 2–6)""",
             r"""We first note that $[B]_\pi(t)=tI_d$ almost surely under $\mathbb P_x$ for every $x$. Indeed, for each pair of coordinates $j,k$, the variables
$$
\Delta_i^n B^j\Delta_i^n B^k-\delta_{jk}\Delta t_i^n
$$
are independent and centred for each $n$, with total variance bounded by $C_d T|\pi_n|$, where $\delta_{jk}$ is the Kronecker symbol. Doob's $L^2$ inequality and Borel--Cantelli, using $\sum_n|\pi_n|<\infty$, give convergence of the partial sums to zero uniformly over partition points. Since $|\pi_n|\to0$, the claimed quadratic variation identity follows uniformly in $t$ for sums over completed partition intervals."""),
    ],
    "Stochastic/BrownianLaw": [
        _box(24, r"""Appendix A, the Brownian transition density (AppendixA.tex l. 2)""",
             r"""Let $p_s(z)=(2\pi s)^{-d/2}\exp(-|z|^2/(2s))$, $s>0$, denote the Brownian transition density, and let $P_s$ denote the corresponding semigroup."""),
    ],
    "Stochastic/DoobLr": [
        _box(27, r"""Appendix B, eq. (39) (AppendixB.tex ll. 45–50)""",
             r"""The variables $D_i(h)=Y_i(h)-\mathbb E_x[Y_i(h)\mid\mathcal F_{t_i^n}]$ are martingale differences. For $1<r\leq2$, the discrete martingale moment inequality gives
$$\mathbb E_x\max_{k\leq m(n)}\left|\sum_{i<k}D_i(h)\right|^r
\leq C_r\sum_i\mathbb E_x|D_i(h)|^r.\tag{39}$$
Indeed, the discrete Burkholder--Davis--Gundy inequality and $(\sum_i |D_i|^2)^{r/2}\leq\sum_i|D_i|^r$ give this bound. By conditional Jensen, the right-hand side is bounded by a constant times (38). By (16) and Borel--Cantelli,"""),
    ],
    "Stochastic/GeneralLocalIto": [
        _box(20, r"""Section 5.3 and Proposition 5.4, eq. (23) (itosobolev.tex ll. 948–953)""",
             r"""We can now recover a version of the Föllmer-Protter formula for functions of multidimensional Brownian motion [FP00], without imposing a separate square-integrability condition on the weak gradient.
**Proposition 5.4.** Under the assumptions of Corollary 5.3, there exists a polar set $E$ such that for every $x\notin E$, almost surely,
$$\int_0^T|\nabla F(B(s))|^2\,ds<\infty,\tag{23}$$"""),
    ],
    "Stochastic/IsGeneralLocalItoIntegral": [
        _box(21, r"""proof of Proposition 5.4, martingale representation (FPSrecovered.tex ll. 22–26)""",
             r"""Since $\mathbb E_x Y=0$, the Brownian martingale representation theorem yields a continuous version
$$
J(t)=\int_0^t\theta(s)\,dB(s),\qquad \int_0^T|\theta(s)|^2\,ds<\infty
$$
almost surely."""),
    ],
    "Stochastic/ItoIncrement": [
        _box(21, r"""proof of Proposition 5.4, the martingale $J$ (FPSrecovered.tex l. 22)""",
             r"""Doob's maximal inequality in $L^1$ (in its weak form) now implies that $J_m$ converges uniformly in probability to the martingale $J(t)=\mathbb E_x[Y\mid\mathcal F_t]$, where we use the usual augmentation of the natural Brownian filtration."""),
    ],
    "Stochastic/ItoLimit": [
        _box(21, r"""proof of Proposition 5.4, limits of $J_m$ (FPSrecovered.tex ll. 26–30)""",
             r"""Applying this to $J_m-J$ gives
$$
\int_0^T|\nabla F_m(B(s))-\theta(s)|^2\,ds\longrightarrow0
$$
in probability. On the other hand $\nabla F_m\to\nabla F$ almost everywhere in $\mathbb R^d$, so absolute continuity of the laws of $B(s)$, $s>0$, and Fubini's theorem give $\nabla F_m(B(s))\to\nabla F(B(s))$ for $ds\otimes d\mathbb P_x$-almost every $(s,\omega)$. By extracting a subsequence in the quadratic variation convergence and applying Fatou's lemma, we conclude that $\theta(s)=\nabla F(B(s))$ for $ds\otimes d\mathbb P_x$-almost every $(s,\omega)$. This proves (23)."""),
    ],
    "Stochastic/ItoLocality": [
        _box(21, r"""proof of Proposition 5.4, stopping (FPSrecovered.tex l. 26)""",
             r"""For continuous local martingales starting at zero, uniform convergence in probability to zero implies convergence of the quadratic variation at $T$ to zero in probability. This follows, for example, by stopping when the absolute value first exceeds $\varepsilon$ and applying the $L^2$ isometry to the bounded stopped martingales."""),
    ],
    "Stochastic/ItoMaximal": [
        _box(21, r"""proof of Proposition 5.4, Doob's maximal inequality (FPSrecovered.tex l. 22)""",
             r"""Doob's maximal inequality in $L^1$ (in its weak form) now implies that $J_m$ converges uniformly in probability to the martingale $J(t)=\mathbb E_x[Y\mid\mathcal F_t]$, where we use the usual augmentation of the natural Brownian filtration."""),
    ],
    "Stochastic/ItoRiemannSums": [
        _box(21, r"""proof of Proposition 5.4, stochastic and pathwise integrals of $F_m$ (FPSrecovered.tex l. 8)""",
             r"""The stochastic and pathwise Ito formulas for $F_m$ coincide on a single event of full probability for all $m$ and $t$, since both second-order terms are $\frac12\int_0^t\Delta F_m(B(s))\,ds$. Thus by Theorem 5.1, $J_m(t)$ converges almost surely for all $t$ to the pathwise integral."""),
    ],
    "Stochastic/VonBahrEsseen": [
        _box(27, r"""Appendix B, eq. (39) (AppendixB.tex ll. 45–50)""",
             r"""The variables $D_i(h)=Y_i(h)-\mathbb E_x[Y_i(h)\mid\mathcal F_{t_i^n}]$ are martingale differences. For $1<r\leq2$, the discrete martingale moment inequality gives
$$\mathbb E_x\max_{k\leq m(n)}\left|\sum_{i<k}D_i(h)\right|^r
\leq C_r\sum_i\mathbb E_x|D_i(h)|^r.\tag{39}$$
Indeed, the discrete Burkholder--Davis--Gundy inequality and $(\sum_i |D_i|^2)^{r/2}\leq\sum_i|D_i|^r$ give this bound. By conditional Jensen, the right-hand side is bounded by a constant times (38). By (16) and Borel--Cantelli,"""),
    ],
}
