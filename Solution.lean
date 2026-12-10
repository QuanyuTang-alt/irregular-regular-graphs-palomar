module

public import IrregularRegular.MainTheorems

/-! The proved declarations compared against the standalone statement module. -/

public section

namespace CaoTangWu
open IrregularRegular
universe u

/-- Theorem 2.1 of Cao, Tang and Wu: exact realization of each admissible
histogram over the full range of degrees in the paper. -/
theorem exact_degree_histogram (ε : ℝ) (hε : 0 < ε) : ∃ N : ℕ,
    ∀ (V : Type u) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ),
      N ≤ Fintype.card V → 2 ≤ d →
      (d : ℝ) ≤ (Fintype.card V : ℝ) ^ ((1 : ℝ) / 12 - ε) →
      G.IsRegularOfDegree d →
      ∀ q : Fin (d + 1) → ℕ, Admissible d (Fintype.card V) q →
        ∃ (H : SimpleGraph V) (_ : DecidableRel H.Adj),
          H ≤ G ∧ ∀ i : Fin (d + 1), degreeCount H i.val = q i :=
  IrregularRegular.exact_degree_histogram.{u} ε hε

/-- A spanning subgraph exists with all degree classes within one of the mean. -/
theorem degree_histogram_within_one (ε : ℝ) (hε : 0 < ε) : ∃ N : ℕ,
    ∀ (V : Type u) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ),
      N ≤ Fintype.card V → 2 ≤ d →
      (d : ℝ) ≤ (Fintype.card V : ℝ) ^ ((1 : ℝ) / 12 - ε) →
      G.IsRegularOfDegree d →
      ∃ (H : SimpleGraph V) (_ : DecidableRel H.Adj),
        H ≤ G ∧ ∀ i : Fin (d + 1),
          |(degreeCount H i.val : ℝ) - (Fintype.card V : ℝ) / (d + 1 : ℕ)| ≤ 1 :=
  IrregularRegular.degree_histogram_within_one.{u} ε hε

end CaoTangWu
