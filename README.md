# One Circle Bi-Lipschitz Conjugate to an Irrational Rotation Makes a Foliated Analytic Exact Twist Map Analytically Integrable Nearby

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v1` (2026-12-29)  
**Permanent record:** https://mathpreprints.org/DXPWG.TPNSG  
**Preprint (Zenodo, v1):** https://doi.org/10.5281/zenodo.25770070  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25770069

## Abstract

Let a real analytic exact symplectic positive twist map preserve each graph of a continuous foliation of an open band. We prove that an irrational leaf has a neighborhood with analytic action-angle coordinates if and only if its base dynamics is bi-Lipschitz conjugate to a rotation. There is no arithmetic restriction on the rotation number. In particular, if the foliation has a locally bi-Lipschitz parametrization by graphs, it admits analytic action-angle coordinates throughout the band. Outside a set of rotation numbers of Hausdorff dimension at most one half, a bi-Lipschitz conjugacy on a single continuous invariant graph implies that the graph and the conjugacy are analytic, even without a surrounding foliation. The proof first obtains square-integrable curvature on a single graph by comparing opposite secants. In a filled band an iteration at the scale of a convergent denominator then uses the nearby periodic graphs to remove the small divisors.

## Lean 4 verification

- **Lean 4 source:** https://github.com/david44hello/paper_twist_band_integrability/tree/main/lean
- **Scope (version 1):** All six numbered results (`Theorem 1.1`, `Corollary 1.2`, `Theorem 1.3`, `Lemma 2.1`, `Lemma 3.1`, and `Proposition 4.1`) are proved in Lean 4, given two cited results from the literature (`Theorem 1.1` uses Chen's division estimates and `Corollary 1.2` also uses Chen's rational-leaf theorem; these two external inputs are not proved here and appear as explicit hypotheses, while the other four results require no additional inputs and no steps of this paper's own proof are assumed). See [`lean/README.md`](lean/README.md), [`lean/CLAIM_MAP.tsv`](lean/CLAIM_MAP.tsv), and [`lean/WHAT_TO_READ.md`](lean/WHAT_TO_READ.md) for the exact per-claim statements and inputs.
- **Verification:** Checked with Lean 4 (4.37.1), `lake comparator`, and `nanoda`, with no custom axioms.

## Contents

- `paper/twist_band_integrability_v1.pdf`: the paper (v1, 17 pages).
- `paper/twist_band_integrability_v1.tex`: its LaTeX source.
- `lean/`: Lean 4 formalization (`lean/README.md`, `lean/CLAIM_MAP.tsv`, `lean/WHAT_TO_READ.md`, and proof sources).
- `LICENSE` and `NOTICE`: copyright, rights, and third-party attribution notices.
- `SHA256SUMS`: checksums of the files.
- `timestamps/`: cryptographic RFC 3161 and OpenTimestamps proofs (`timestamps/v1/`, `timestamps/lean_v1/`).

## License

- The paper (`paper/`) and author's own Lean 4 source files and documentation (`lean/`): Copyright (C) Dave Goel 2026–now. All rights reserved. See [LICENSE](LICENSE).
- Adapted third-party Lean modules (`lean/TwistBand/Complexification.lean` from Google DeepMind PaperLib and three modules under `lean/TauCeti/` from Tau Ceti): retain the Apache License 2.0; see [NOTICE](NOTICE) and [`lean/THIRD_PARTY.md`](lean/THIRD_PARTY.md).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_twist_band_integrability/blob/main/timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_twist_band_integrability/blob/main/timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-29 22:00:06 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #982218** (`2026-12-29 22:41:59 UTC`)
- **`lean_v1`** — [`timestamps/lean_v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_twist_band_integrability/blob/main/timestamps/lean_v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/lean_v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_twist_band_integrability/blob/main/timestamps/lean_v1/SHA256SUMS.txt) (768 files: Lean 4 formalization under `lean/`) | RFC 3161 (DigiCert): `2026-12-30 08:56:01 UTC` (verified) | Bitcoin (OpenTimestamps): Pending Bitcoin confirmation (submitted `2026-12-30 08:56 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
