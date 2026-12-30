# Proof guide

**One Circle Bi-Lipschitz Conjugate to an Irrational Rotation Makes a Foliated Analytic Exact Twist Map Analytically Integrable Nearby**

Theorem numbers as in version 1 of the paper.

Start with [Definitions.lean](TwistBand/Definitions.lean) and [Paper.lean](TwistBand/Paper.lean). The first file states the geometric and analytic conditions and both inputs from the literature. The second gives the six comparison targets. For example, `TwistBand.Results.chart` uses the proposition `Theorem11`. Unfold it to see the quantification over the map, the band, the leaf, the step and the conjugacy.

The comments above the compared theorems name all hypotheses. All other comments of the library, also those at the head of a file, are short descriptions. They do not always repeat each hypothesis. What is proved is the Lean statement below the comment.

## Coordinates and notation

Throughout, a twist map is analytic, exact and positive on an open horizontally 2π-periodic domain, as specified in `Twist`. The invariant graphs are continuous, 2π-periodic and contained in this domain. An open filled band has a jointly continuous family of such graphs, strictly increasing in the label on a nonempty open interval. Its joint leaf map sends (x,c) to (x,γ(c,x)). A base conjugacy is an increasing surjective degree-one bi-Lipschitz lift. Irrationality refers to the step divided by 2π. For the two results involving a generating function, `Generating` and `GeneratesGraph` specify the holomorphic extension, simultaneous periodicity, conjugation symmetry, positive mixed derivative at real pairs, the map it generates and its agreement with the graph.

A circle has period 2π. A real step is irrational when its ratio to the period is irrational. The base map of a graph is the first coordinate of the image of a point on it. `BaseConjugacy` is a surjective degree-one lift with positive lower and finite upper secant bounds, intertwining the rotation and the base map. `Band` uses a continuous increasing label for the leaves. It does not require that label to be analytic.

A frequency chart identifies the actual leaves, conjugates the map to translation by the frequency and has positive horizontal derivative. `Action` gives the change of frequency to action, with derivative equal to the chart Jacobian, and an analytic inverse with positive derivative. The frequency parameter and the original label of the foliation need not agree.

## The two cited inputs

The source is [B. Chen, *A local analytic integral at every rational leaf of a filled twist band*, revision 96a097f](https://github.com/bochencs/pc12138-interior-caustic-annulus-analyticity-algebraic-rigidity/blob/96a097f0908ef105642ff08e9149180e5cb775b0/modules/JOINT-12138.md).

* **`Tilt.ChenDivision`** is used in Theorem 1.1 and through it in Corollary 1.2. It gives the two estimates in “Divisions”, equations (3)–(4), also argued in Section 5 of the paper. It concerns a periodic, real-symmetric holomorphic function with zero mean and small Fourier coefficients at rational centers. It supplies a periodic approximate inverse of the symmetric difference and controls its defect. Take positive bounds M for the input and η for its weighted Fourier coefficients at the tested centers. For cutoff N, loss of width δ, and a fixed exponent p, put K = (1 + N + 1/δ)^p. At index 12 the bound for the solution is K(M + η) on the domain with tilt ν − 1/2. The defect bound is K(η + M exp(−δN)) on the domain with tilt ν at the same index. The input does not supply a correction for the twist map, a solution of the stationary equations or convergence.
* **`ChenRational`** is used in Corollary 1.2. Chen’s theorem and “Convergence and interpretation” give analytic coordinates parametrizing the actual foliation near the specified rational leaf. The formal input asks for these coordinates only when the specified leaf already has a base conjugacy. It does not require the chart to use that particular conjugacy as its parametrization. The positivity and action conclusions are derived in the library.

For the first input, the formal statement takes the starting domain at index 0, the test strip at 10 and the parameter cutoff at 3. It includes the endpoints among the tested centers. The closed output at index 12 sits inside Chen’s open domain at index 11. At frequency n, testing the weight exp(−nv) on every row of height v is equivalent to the exponential coefficient bound in the source. For some fixed positive σ, the allowed widths satisfy r ≤ σ, 0 < d < r/4 and 0 < δ < d/100. The integer cutoff N is at least one. The tilt ν is 1 or 1/2. Chen’s construction gives a uniform estimate in this range. The number of centers per mode is bounded by one plus the cutoff for small widths. Outside the small circles the bound on 1/abs(sin(nt/2)) costs at most an absolute multiple of the cutoff plus the reciprocal loss. On each small circle the exponential weight changes by at most a fixed factor. The maximum principle and summation therefore cost only a fixed power of the same quantity. In the second application the starting widths are decreased again.

The two inputs are explicit propositions supplied as arguments. The combined statement of Theorem 1.1 takes the division estimate. The forward proof uses it, while [Converse.lean](TwistBand/Converse.lean) proves the reverse implication separately from the local coordinates alone. Both parts of the corollary are bundled under both inputs. Printing axioms reports the kernel dependencies of the resulting implications. It does not prove either input.

## Argument by result

### Lemma 2.1

[Graph.lean](TwistBand/Graph.lean) combines a continuous tangent construction, a positive-speed conjugacy and an integral estimate on opposite secants. [FrameShear.lean](TwistBand/FrameShear.lean) treats the derivative in a moving frame. [Curvature.lean](TwistBand/Curvature.lean) and [Sobolev.lean](TwistBand/Sobolev.lean) convert the estimates into square-integrable second derivatives for the graph and successor on a period.

### Lemma 3.1

For every positive error parameter and all sufficiently small widths s, [Smoothing.lean](TwistBand/Smoothing.lean) constructs a real-symmetric degree-one lift with a finite Fourier displacement supported on the modes with abs(n) s ≤ 1. It splits the weighted Euler error into a backward difference and a remainder. The proof first verifies that the shifted argument pairs lie in the holomorphic generating domain. See `wide_lift` in [Wide.lean](TwistBand/Wide.lean) and `on_original_strip`. This domain condition is proved during the construction and is not a separate field of `SmoothAt`. The row bounds use the square mean for the flux and the absolute mean for the remainder. The error parameters tend to zero after division by the second and third powers of the strip width, respectively. [AverageControl.lean](TwistBand/AverageControl.lean) applies the maximal-function estimate. [SmoothEstimate.lean](TwistBand/SmoothEstimate.lean) assembles the bounds.

### Proposition 4.1

[ScaledResult.lean](TwistBand/ScaledResult.lean) and [StageProof.lean](TwistBand/StageProof.lean) give the scaled argument, independently of both cited inputs. The rational correction uses centered phase increments. Uniqueness and periodicity give the phase relation after the orbit closes. [Compatibility.lean](TwistBand/Compatibility.lean) proves exact stationarity at the center and the vanishing of the parameter derivative at resonant Fourier modes. The second test uses these derivatives at the resonant modes.

[StageBoth.lean](TwistBand/StageBoth.lean) treats the two regularized Fourier divisions. [PoissonTail.lean](TwistBand/PoissonTail.lean) bounds the discarded part in both row norms. [TestSecond.lean](TwistBand/TestSecond.lean) compares the first inverse with the corrected flux after removing its constant term. [StageUpdate.lean](TwistBand/StageUpdate.lean) gives the next lift and error pair. The cutoff and error schedules differ from those in the paper. Both proofs halve the loss of width at each step. For each positive integer m they give a derivative-weighted Euler residual at most 1/Q^m for arbitrarily large convergent denominators Q of the step divided by 2π.

### Theorem 1.1

[InteriorResult.lean](TwistBand/InteriorResult.lean) sets the interior schedule. [TiltStep.lean](TwistBand/TiltStep.lean) proves the step with shrinking widths. [TiltTests.lean](TwistBand/TiltTests.lean) builds the local data at rational parameters. [TiltSolve.lean](TwistBand/TiltSolve.lean) invokes the two instances of Chen’s estimate. [TiltCompare.lean](TwistBand/TiltCompare.lean) uses the first division’s defect on the smaller disks to control the second test. This avoids specifying an interpolation formula as part of the hypothesis. [TiltChange.lean](TwistBand/TiltChange.lean) controls the phase composition on a rectangle and estimates its Euler error by Taylor expansion on the tilted domain.

[InteriorLimit.lean](TwistBand/InteriorLimit.lean) and [JointAnalytic.lean](TwistBand/JointAnalytic.lean) pass to a jointly analytic solution. [Identification.lean](TwistBand/Identification.lean) and [Finish.lean](TwistBand/Finish.lean) identify the leaves and the chart. The converse uses the base coordinate of an analytic chart.

### Corollary 1.2

[Thin.lean](TwistBand/Thin.lean) obtains a rotation conjugacy from the thin-region bounds. Distinct other leaves approach the given one uniformly. A single constant bounds the ratio between the vertical gaps at any two base points on each approaching leaf. [ThinCompact.lean](TwistBand/ThinCompact.lean) supplies those bounds under local bi-Lipschitz regularity. [Band.lean](TwistBand/Band.lean) uses the irrational chart theorem and the rational-leaf input. [Atlas.lean](TwistBand/Atlas.lean) and [Completion.lean](TwistBand/Completion.lean) glue normalized charts. The local assertion applies to the specified leaf alone.

### Theorem 1.3

Admissibility means that for some fixed c > 0 and τ ≥ 2 there are arbitrarily large positive integers Q such that abs(nα − 2πz) ≥ c / (Q (1 + n/Q)^τ) for every positive integer n and every integer z. [Exceptional.lean](TwistBand/Exceptional.lean) bounds the Hausdorff dimension of the exceptional steps on the full real line by one half. [SingleGraph.lean](TwistBand/SingleGraph.lean) uses a fixed rotation, with exact divisions at admissible scales. This branch requires no neighboring invariant graphs. [TypicalStep.lean](TwistBand/TypicalStep.lean) separately proves the almost-everywhere assertion in Section 6 with exponent two on one period. Its covering argument counts both end intervals at full length. That weaker intermediate measure estimate still gives the asserted null set. This supporting result is checked with the library and is outside the six comparison targets.

## Source and verification

Mathlib supplies the real and complex analysis, measure theory, continued fractions, Fourier and Hausdorff measure results used here. The [third-party notices](THIRD_PARTY.md) list the additional Lean source for maximal functions and complexification. The versions and dependencies are pinned by [lean-toolchain](lean-toolchain) and [lake-manifest.json](lake-manifest.json).

The [verification command](README.md#how-to-verify) checks the declarations in [CLAIM_MAP.tsv](CLAIM_MAP.tsv) with Lean. [PrintAxioms.lean](PrintAxioms.lean) prints each type and its kernel dependencies. Comparator checks that the six proved declarations agree with the separately compiled Lean statements. Matching the Lean definitions to the mathematical text is a separate reading task. The standard comparison uses Lean 4.37.1 and its bundled nanoda 0.4.31 on the exported proof terms. The standalone nanoda 0.4.32 is a second version of the same checker. These comparisons cover the six targets in [comparator.json](comparator.json). The separate library check covers all seven entries in the claim map.

Copyright (C) Dave Goel 2026–now. All rights reserved.
