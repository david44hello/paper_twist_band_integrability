<!-- LIVE-LINKS-START -->
**Checked by two separate proof checkers, Lean 4 and nanoda. Statements compared with Comparator.**

All six numbered results are proved, given two cited results from the literature. Theorem 1.1 uses Chen’s division estimates. Corollary 1.2 also uses Chen’s rational-leaf theorem. These two external inputs are not proved here. The other four results require no additional inputs.

| Check | What it tells the reader | Result |
|---|---|---|
| Lean 4 | The kernel accepts the proofs. | passed |
| nanoda | An independent checker accepts the exported proofs. | passed |
| Comparator | The six proved theorems match their stated Lean declarations. | passed |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_twist_band_integrability/
<!-- LIVE-LINKS-END -->

# One Circle Bi-Lipschitz Conjugate to an Irrational Rotation Makes a Foliated Analytic Exact Twist Map Analytically Integrable Nearby

Theorem numbers as in version 1 of the paper.

Throughout, a twist map is analytic, exact and positive on an open horizontally 2π-periodic domain, as specified in `Twist`. The invariant graphs are continuous, 2π-periodic and contained in this domain. An open filled band has a jointly continuous family of such graphs, strictly increasing in the label on a nonempty open interval. Its joint leaf map sends (x,c) to (x,γ(c,x)). A base conjugacy is an increasing surjective degree-one bi-Lipschitz lift. Irrationality refers to the step divided by 2π. For the two results involving a generating function, `Generating` and `GeneratesGraph` specify the holomorphic extension, simultaneous periodicity, conjugation symmetry, positive mixed derivative at real pairs, the map it generates and its agreement with the graph.

The six results are in [Paper.lean](TwistBand/Paper.lean). The two results about analytic coordinates in a filled band use explicit hypotheses from [B. Chen’s *A local analytic integral at every rational leaf of a filled twist band*](https://github.com/bochencs/pc12138-interior-caustic-annulus-analyticity-algebraic-rigidity/blob/96a097f0908ef105642ff08e9149180e5cb775b0/modules/JOINT-12138.md). The other four results use the hypotheses of their statements alone.

| Result | Conclusion | Additional input |
|---|---|---|
| Theorem 1.1 | In an open filled band a base conjugacy on an irrational leaf gives analytic action-angle coordinates nearby. Local frequency coordinates with the specified action give a base conjugacy on that leaf. | Chen’s division estimates (3)–(4) in the combined statement |
| Corollary 1.2 | Global analytic action-angle coordinates if the joint leaf map is locally bi-Lipschitz, and local coordinates at a leaf uniformly approached by distinct other leaves whose vertical gaps are uniformly comparable on each leaf | The same estimates and Chen’s rational-leaf theorem |
| Theorem 1.3 | Admissibility implies irrationality. The exceptional set has dimension at most one half. At an admissible step, the single invariant graph and its base conjugacy are analytic | None |
| Lemma 2.1 | Given a base conjugacy at an irrational step, Sobolev regularity of the graph and its successor, and continuous positive speed of the conjugacy | None |
| Lemma 3.1 | Under Lemma 2.1’s assumptions with a generating function, analytic smoothing with bounds on both parts of the error | None |
| Proposition 4.1 | In a filled band with an irrational base conjugacy and a generating function on the specified leaf, approximations of every positive integer order in 1/Q, for convergent denominators Q of the step divided by 2π | None |

The argument `division` has type `Tilt.ChenDivision`. The corollary also takes `rational` of type `ChenRational`. The library introduces no custom axioms. The [proof guide](WHAT_TO_READ.md) describes the inputs and the arguments. The [claim map](CLAIM_MAP.tsv) also lists a supporting almost-everywhere result from Section 6.

## How to verify

Install [Elan](https://github.com/leanprover/elan), Git, Python 3, Bash and GNU coreutils. The pinned toolchain is Lean 4.37.1. From this folder run

```sh
./scripts/check.sh
```

The command checks the frozen statement hashes, scans the sources, builds the proof library, prints the types and checks the reported axioms. It ends with `PASS Build, source scan and claim audit.` The first build downloads the pinned dependencies and may need several gigabytes of memory and disk space.

To compare the six Lean statements with their proofs using Lake, run

```sh
lake --no-cache comparator
```

[RegistryChallenge.lean](RegistryChallenge.lean) contains six intentionally open proof bodies. It compiles separately. [RegistrySolution.lean](RegistrySolution.lean) imports the proofs and does not import the challenge. See [comparator.json](comparator.json) for the target list.

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_twist_band_integrability).

## Rights

Copyright (C) Dave Goel 2026–now. All rights reserved. The [third-party source notices](THIRD_PARTY.md) list the reused components and their separate terms.
