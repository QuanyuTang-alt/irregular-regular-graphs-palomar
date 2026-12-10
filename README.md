# Irregular subgraph in a regular graph

**Paper authors:** Tianyue Cao, Quanyu Tang, Hehui Wu.

**Lean formalization:** Doubao (豆包), based on the authors’ original informal proof in [arXiv:2607.06465v1](https://arxiv.org/abs/2607.06465v1), at Quanyu Tang’s request. This repository does not include the original TeX and does not claim independent human review of the Lean code.

## Results

The formalization proves Theorem 2.1 in its full stated degree range. For every real ε > 0 there is a threshold N, depending only on ε. For every finite simple d-regular graph on n ≥ N vertices with 2 ≤ d ≤ n^(1/12 − ε), let q be a nonnegative integer histogram on 0,…,d. If its entries sum to n, its weighted degree sum is even, and each entry differs from n/(d+1) by at most one, a spanning subgraph realizes q exactly. The additive-one consequence also gives such a spanning subgraph without prescribing q.

- `CaoTangWu.exact_degree_histogram`: the exact realization theorem.
- `CaoTangWu.degree_histogram_within_one`: the additive-one consequence.

The graphs share the same vertex type, and `H ≤ G` means every edge of `H` is an edge of `G`. The decidable adjacency instances let Lean enumerate the edges of a finite graph; they are not additional graph hypotheses. The proof follows the paper’s threshold graph, two anti-diagonals, concentration, and vertex-disjoint edge corrections. The comparison and proof dependencies do not assume the probability estimates or the correction step.

The local proof uses direct finite binomial estimates in place of the local limit and Poisson approximation theorems cited by the paper. It proves the uniform convolution estimate at the parameters used for the candidate rectangles, not the entire parameterized version of Lemma 3.2(2). The proof of existence also uses an explicit positive-probability budget; it does not assert a separate sharp asymptotic statement for the supply event. The two results above are proved in full, but this is not a line-by-line formalization of the whole paper.

## Verification

`Challenge.lean` is an independent statement module with two deliberate proof holes. `Solution.lean` proves the same statements and does not import the Challenge. The actual proofs are in `IrregularRegular/`, with the main assembly in `IrregularRegular/MainTheorems.lean`. `comparator.json` selects both declarations; `formalization.yaml` records provenance and scope.

Install Lean via Elan, then run `lake exe cache get` followed by `bash verification/check.sh` from a Git checkout. This checks the repository layout, builds both interfaces, verifies the Challenge’s transitive import isolation, compiles an independent set-cardinality transcription of the two statements, and audits the proof dependencies against the three standard Lean axioms. To run the sandboxed comparison on Linux with bubblewrap installed, use `bash verification/comparator.sh`. GitHub Actions also validates `formalization.yaml` against the pinned upstream schema and runs the isolated Comparator with Lean, con-ron and NanoDa. For registration, see the [Palomar submission guide](https://palomar-registry.org/how-to-submit). The repository itself does not constitute a Palomar submission or editorial review.
