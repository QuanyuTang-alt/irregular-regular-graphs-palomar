# Irregular subgraph in a regular graph

**Paper authors:** Tianyue Cao, Quanyu Tang, Hehui Wu.

**Lean formalization:** Doubao (豆包), based on the authors’ original informal proof in [arXiv:2607.06465v1](https://arxiv.org/abs/2607.06465v1), at Quanyu Tang’s request. This repository does not include the original TeX and does not claim independent human review of the Lean code.

## Results

The formalization proves Theorem 2.1 in its full stated degree range. For every real ε > 0 there is a threshold N, depending only on ε. For every finite simple d-regular graph on n ≥ N vertices with 2 ≤ d ≤ n^(1/12 − ε), let q be a nonnegative integer histogram on 0,…,d. If its entries sum to n, its weighted degree sum is even, and each entry differs from n/(d+1) by at most one, a spanning subgraph realizes q exactly. The additive-one consequence also gives such a spanning subgraph without prescribing q.

- `CaoTangWu.exact_degree_histogram`: the exact realization theorem.
- `CaoTangWu.degree_histogram_within_one`: the additive-one consequence.

The graphs share a vertex type, so `H ≤ G` means the subgraph is spanning. The certificate does not assume the probabilistic estimates or the correction step. It follows the paper’s threshold graph, two anti-diagonals, concentration, and vertex-disjoint edge corrections. For the local probabilities it uses direct binomial estimates and disjoint cylinder events in place of citing the local limit and Poisson approximation theorems. The scope is the two results above, not a line-by-line formalization of the whole paper.

## Verification

`Challenge.lean` is an independent statement module with two deliberate proof holes. `Solution.lean` proves the same statements and does not import the Challenge. The actual proofs are in `IrregularRegular/`, with the main assembly in `IrregularRegular/MainTheorems.lean`. `comparator.json` selects both declarations; `formalization.yaml` records provenance and scope.

Install Lean via Elan, then run `lake exe cache get` followed by `bash verification/check.sh`. To run the sandboxed comparison on Linux with bubblewrap installed, use `bash verification/comparator.sh`. GitHub Actions runs the build, axiom audit, and comparison. See the [Palomar submission guide](https://palomar-registry.org/how-to-submit) for submitting a public commit when ready; this repository is a staging copy and has not been submitted.
