# Irregular subgraph in a regular graph

**Paper authors:** Tianyue Cao, Quanyu Tang, Hehui Wu.

**Lean formalization.** Doubao (豆包) was the primary contributor to the Lean formalization, working from the authors’ proof at Quanyu Tang’s request. Codex assisted with checking the statements and proof dependencies and improving verification. The source is [Cao, Tang and Wu, arXiv:2607.06465v1](https://arxiv.org/abs/2607.06465v1).

## Results

The formalization proves Theorem 2.1 in its full stated degree range. For every real ε > 0 there is a threshold N, depending only on ε. For every finite simple d-regular graph on n ≥ N vertices with 2 ≤ d ≤ n^(1/12 − ε), let q be a nonnegative integer histogram on 0,…,d. If its entries sum to n, its weighted degree sum is even, and each entry differs from n/(d+1) by at most one, a spanning subgraph realizes q exactly. The additive-one consequence also gives such a spanning subgraph without prescribing q.

- `CaoTangWu.exact_degree_histogram`: the exact realization theorem.
- `CaoTangWu.degree_histogram_within_one`: the additive-one consequence.

The graphs share the same vertex type, and `H ≤ G` means every edge of `H` is an edge of `G`. The decidable adjacency instances let Lean enumerate the edges of a finite graph; they are not additional graph hypotheses. The proof follows the paper’s threshold graph, two anti-diagonals, concentration, and vertex-disjoint edge corrections. The comparison and proof dependencies do not assume the probability estimates or the correction step.

The local proof uses direct finite binomial estimates in place of the local limit and Poisson approximation theorems cited by the paper. It proves the uniform convolution estimate at the parameters used for the candidate rectangles, not the entire parameterized version of Lemma 3.2(2). The proof of existence also uses an explicit positive-probability budget; it does not assert a separate sharp asymptotic statement for the supply event. The two results above are proved in full, but this is not a line-by-line formalization of the whole paper.

## Verification

`Challenge.lean` states the two results with one deliberate proof hole each. The default `lake build` builds the proof library and `Solution.lean`, which exports both proved declarations. The main proof combines the uniform single-edge probability bound with the supply and correction argument. [Main theorems](IrregularRegular/MainTheorems.lean) · [Proof interface](Solution.lean)

For a fresh Git checkout with Elan and Python 3 installed, run `python3 verification/check.py --fetch-cache` (on Windows, `python verification/check.py --fetch-cache`). The existing Bash entry point also accepts `--fetch-cache`. This downloads the Mathlib dependencies used by the project, builds the proofs, checks import isolation, and checks both results against a separate transcription of Theorem 2.1.

The transcription uses one threshold for both conclusions. It assumes a finite vertex type, defines degrees and their frequencies by set cardinality, and writes out edge inclusion and all three conditions on the target. The axiom audit covers this transcription and both published proofs. Lean reports `propext`, `Classical.choice`, and `Quot.sound`. [Statement check](verification/StatementProbe.lean) · [Project metadata](formalization.yaml)

GitHub Actions checks the metadata against the pinned v0.4 schema and the actual axiom report. It then runs the isolated Comparator with Lean, con-ron, and NanoDa. To repeat the kernel comparison on Linux with bubblewrap installed, run `bash verification/comparator.sh` after the build. [Verification workflow](.github/workflows/lean.yml) · [Palomar submission guide](https://palomar-registry.org/how-to-submit)
