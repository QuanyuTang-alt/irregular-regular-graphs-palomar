module

import Solution

/-! Regression checks: the published proof terms inhabit the exact target types. -/

open IrregularRegular

universe u

/- Exact assertion of Theorem 2.1. One `N` is chosen before the degree,
vertex type, graph, and target. -/
example : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ,
  ∀ (V : Type u) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ),
    N ≤ Fintype.card V → 2 ≤ d →
    (d : ℝ) ≤ (Fintype.card V : ℝ) ^ ((1 : ℝ) / 12 - ε) →
    G.IsRegularOfDegree d →
    ∀ q : Fin (d + 1) → ℕ, Admissible d (Fintype.card V) q →
      ∃ (H : SimpleGraph V) (_ : DecidableRel H.Adj),
        H ≤ G ∧ ∀ i : Fin (d + 1), degreeCount H i.val = q i :=
  CaoTangWu.exact_degree_histogram.{u}

/- Additive-one consequence of Theorem 2.1. -/
example : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ,
  ∀ (V : Type u) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ),
    N ≤ Fintype.card V → 2 ≤ d →
    (d : ℝ) ≤ (Fintype.card V : ℝ) ^ ((1 : ℝ) / 12 - ε) →
    G.IsRegularOfDegree d →
    ∃ (H : SimpleGraph V) (_ : DecidableRel H.Adj),
      H ≤ G ∧ ∀ i : Fin (d + 1),
        |(degreeCount H i.val : ℝ) - (Fintype.card V : ℝ) / (d + 1 : ℕ)| ≤ 1 :=
  CaoTangWu.degree_histogram_within_one.{u}
