module

public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Theorem 2.1 and its immediate consequence, arXiv:2607.06465v1. The holes are intentional: only the Solution proves these claims. -/

@[expose] public section
open Finset
open scoped BigOperators
namespace IrregularRegular
/-- Number of vertices of degree `i` in `H`. Graphs on the same type have the same
vertex set, so `H ≤ G` expresses precisely that `H` is a spanning subgraph. -/
def degreeCount {V : Type*} [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (i : ℕ) : ℕ := (univ.filter fun v => H.degree v = i).card

/-- The target has total size `n`, even degree sum, and error at most one in each class. -/
def Admissible (d n : ℕ) (q : Fin (d + 1) → ℕ) : Prop :=
  (∑ i, q i) = n ∧
  Even (∑ i, i.val * q i) ∧
  ∀ i, |(q i : ℝ) - (n : ℝ) / (d + 1 : ℕ)| ≤ 1

end IrregularRegular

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
  by sorry

/-- A spanning subgraph exists with all degree classes within one of the mean. -/
theorem degree_histogram_within_one (ε : ℝ) (hε : 0 < ε) : ∃ N : ℕ,
    ∀ (V : Type u) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ),
      N ≤ Fintype.card V → 2 ≤ d →
      (d : ℝ) ≤ (Fintype.card V : ℝ) ^ ((1 : ℝ) / 12 - ε) →
      G.IsRegularOfDegree d →
      ∃ (H : SimpleGraph V) (_ : DecidableRel H.Adj),
        H ≤ G ∧ ∀ i : Fin (d + 1),
          |(degreeCount H i.val : ℝ) - (Fintype.card V : ℝ) / (d + 1 : ℕ)| ≤ 1 :=
  by sorry

end CaoTangWu
