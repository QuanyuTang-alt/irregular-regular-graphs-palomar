module

import Solution
import Mathlib.Data.Set.Card

/-! Statement checks against both the published Lean interface and a set-cardinality
transcription of the paper. The latter does not reuse the project's definitions
of a degree histogram or an admissible target. -/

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

private theorem paper_degree {V : Type u} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (v : V) : (G.neighborSet v).ncard = G.degree v := by
  calc
    (G.neighborSet v).ncard = ((G.neighborFinset v : Set V)).ncard :=
      congrArg Set.ncard (G.coe_neighborFinset v).symm
    _ = (G.neighborFinset v).card := Set.ncard_coe_finset _
    _ = G.degree v := G.card_neighborFinset_eq_degree v

private theorem paper_count {V : Type u} [Fintype V] (H : SimpleGraph V)
    [DecidableRel H.Adj] (i : ℕ) :
    ({v : V | (H.neighborSet v).ncard = i} : Set V).ncard = degreeCount H i := by
  have h : {v : V | (H.neighborSet v).ncard = i} =
      ((Finset.univ.filter fun v : V => H.degree v = i) : Set V) := by
    ext v
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ,
      true_and, paper_degree]
  rw [h, Set.ncard_coe_finset]
  rfl

-- Equation (1) is a real-power bound, and each of the three requirements in
-- equation (2) is stated explicitly. No decidability assumption is needed in
-- the mathematical interface: finite graphs admit classical decision functions.
example : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ,
  ∀ (V : Type u) [Fintype V] (G : SimpleGraph V) (d : ℕ),
    N ≤ Fintype.card V → 2 ≤ d →
    (d : ℝ) ≤ Real.rpow (Fintype.card V : ℝ) ((1 : ℝ) / 12 - ε) →
    (∀ v : V, (G.neighborSet v).ncard = d) →
    ∀ q : Fin (d + 1) → ℕ,
      (∑ i, q i) = Fintype.card V →
      (∑ i, i.val * q i) % 2 = 0 →
      (∀ i, |(q i : ℝ) - (Fintype.card V : ℝ) / ((d : ℝ) + 1)| ≤ 1) →
      ∃ H : SimpleGraph V, (∀ u v, H.Adj u v → G.Adj u v) ∧
        ∀ i : Fin (d + 1), ({v : V | (H.neighborSet v).ncard = i.val} : Set V).ncard = q i := by
  intro ε hε
  obtain ⟨N, hN⟩ := CaoTangWu.exact_degree_histogram.{u} ε hε
  refine ⟨N, ?_⟩
  intro V _ G d hn hd hr hreg q hsum hparity hclose
  classical
  have hG : G.IsRegularOfDegree d := fun v => (paper_degree G v).symm.trans (hreg v)
  have hq : Admissible d (Fintype.card V) q :=
    ⟨hsum, Nat.even_iff.mpr hparity, fun i => by simpa only [Nat.cast_add, Nat.cast_one] using hclose i⟩
  obtain ⟨H, hDec, hHG, hcount⟩ := hN V G d hn hd hr hG q hq
  exact ⟨H, fun _ _ huv => hHG huv, fun i => (paper_count H i.val).trans (hcount i)⟩

example : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ,
  ∀ (V : Type u) [Fintype V] (G : SimpleGraph V) (d : ℕ),
    N ≤ Fintype.card V → 2 ≤ d →
    (d : ℝ) ≤ Real.rpow (Fintype.card V : ℝ) ((1 : ℝ) / 12 - ε) →
    (∀ v : V, (G.neighborSet v).ncard = d) →
    ∃ H : SimpleGraph V, (∀ u v, H.Adj u v → G.Adj u v) ∧
      ∀ i : Fin (d + 1),
        |((({v : V | (H.neighborSet v).ncard = i.val} : Set V).ncard : ℝ)) -
          (Fintype.card V : ℝ) / ((d : ℝ) + 1)| ≤ 1 := by
  intro ε hε
  obtain ⟨N, hN⟩ := CaoTangWu.degree_histogram_within_one.{u} ε hε
  refine ⟨N, ?_⟩
  intro V _ G d hn hd hr hreg
  classical
  have hG : G.IsRegularOfDegree d := fun v => (paper_degree G v).symm.trans (hreg v)
  obtain ⟨H, hDec, hHG, hcount⟩ := hN V G d hn hd hr hG
  refine ⟨H, fun _ _ huv => hHG huv, fun i => ?_⟩
  rw [paper_count H i.val]
  simpa only [Nat.cast_add, Nat.cast_one] using hcount i
