-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.InteriorResult

@[expose] public section

namespace TwistBand.Results

/-- Theorem 1.1. Both conclusions are stated given Chen's division
estimates. Let an analytic exact positive twist map on an open horizontally
periodic domain preserve an open filled band as in Band. On a specified
leaf, an increasing surjective degree-one bi-Lipschitz base conjugacy at a
step with irrational ratio to 2π gives a local analytic frequency chart
and action. Such coordinates give a base conjugacy on the specified leaf. -/
theorem chart (division : Tilt.ChenDivision) : Theorem11 := theorem_1_1 division

/-- Corollary 1.2. Both assertions are given Chen's division estimates and
rational-leaf theorem. Let an analytic exact positive twist map on an open
horizontally periodic domain preserve an open filled band as in Band. If
the joint leaf map is locally bi-Lipschitz, the band admits a global chart
and action. A leaf approached uniformly by distinct other band leaves whose
vertical gaps are uniformly comparable on each such leaf has a local chart
and action. -/
theorem band (division : Tilt.ChenDivision) (rational : ChenRational) : Corollary12 := band_result division rational

/-- Theorem 1.3. For fixed c > 0 and τ ≥ 2, the bound in Admissible at
arbitrarily large integer scales implies irrationality of the ratio to 2π.
The set of steps admitting no such constants has Hausdorff dimension at
most one half. Let an analytic exact positive twist map on an open horizontally
periodic domain preserve a continuous periodic graph in that domain. At an
admissible step, an increasing surjective degree-one bi-Lipschitz base
conjugacy and the graph are analytic. -/
theorem single : Theorem13 := theorem_1_3

/-- Lemma 2.1. Let an analytic exact positive twist map on an open
horizontally periodic domain preserve a continuous periodic graph in that
domain. Given an increasing surjective degree-one bi-Lipschitz base conjugacy
at a step with irrational ratio to 2π, the graph and its successor have
square-integrable second derivatives. The conjugacy has continuous positive
speed. -/
theorem regularity : Lemma21 := lemma_2_1

/-- Lemma 3.1. Under the hypotheses of Lemma 2.1, suppose a holomorphic
generating function for the graph satisfies Generating and GeneratesGraph.
For each positive error parameter and all sufficiently small positive
widths s, there are real-symmetric cutoff lifts with the approximation and
coefficient bounds and a decomposition satisfying the two error bounds
on every row of height between −s and s. -/
theorem smoothing : Lemma31 := lemma_3_1

/-- Proposition 4.1. Let an analytic exact positive twist map on an open
horizontally periodic domain preserve an open filled band as in Band. On
a specified leaf assume an increasing surjective degree-one bi-Lipschitz
base conjugacy at a step with irrational ratio to 2π and a holomorphic
generating function satisfying Generating and GeneratesGraph. Every positive
integer order is attained at arbitrarily large convergent denominators, with
the scaled domains, residual and margins in Approximate. -/
theorem scaled : Proposition41 := proposition_4_1

end TwistBand.Results
