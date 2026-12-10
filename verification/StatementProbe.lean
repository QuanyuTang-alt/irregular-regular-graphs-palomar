module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Data.Set.Card
import Solution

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

/-- Both conclusions of Theorem 2.1 at one threshold. Degrees and their
frequencies are cardinalities of sets. Finiteness is the only typeclass
assumption on the vertices. -/
public theorem PaperStatement.theorem_2_1 : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ,
  ∀ (V : Type u) [Finite V] (G : SimpleGraph V) (d : ℕ),
    N ≤ Nat.card V → 2 ≤ d →
    (d : ℝ) ≤ Real.rpow (Nat.card V : ℝ) ((1 : ℝ) / 12 - ε) →
    (∀ v : V, (G.neighborSet v).ncard = d) →
    (∀ q : Fin (d + 1) → ℕ,
      (∑ i, q i) = Nat.card V →
      (∑ i, i.val * q i) % 2 = 0 →
      (∀ i, |(q i : ℝ) - (Nat.card V : ℝ) / ((d : ℝ) + 1)| ≤ 1) →
      ∃ H : SimpleGraph V, (∀ u v, H.Adj u v → G.Adj u v) ∧
        ∀ i : Fin (d + 1), ({v : V | (H.neighborSet v).ncard = i.val} : Set V).ncard = q i) ∧
    (∃ H : SimpleGraph V, (∀ u v, H.Adj u v → G.Adj u v) ∧
      ∀ i : Fin (d + 1),
        |(({v : V | (H.neighborSet v).ncard = i.val} : Set V).ncard : ℝ) -
          (Nat.card V : ℝ) / ((d : ℝ) + 1)| ≤ 1) := by
  intro ε hε
  obtain ⟨N₁, hExact⟩ := CaoTangWu.exact_degree_histogram.{u} ε hε
  obtain ⟨N₂, hOne⟩ := CaoTangWu.degree_histogram_within_one.{u} ε hε
  refine ⟨max N₁ N₂, ?_⟩
  intro V _ G d hn hd hr hreg
  classical
  letI := Fintype.ofFinite V
  simp only [Nat.card_eq_fintype_card] at hn hr ⊢
  have hG : G.IsRegularOfDegree d := fun v => (paper_degree G v).symm.trans (hreg v)
  constructor
  · intro q hsum hparity hclose
    have hq : Admissible d (Fintype.card V) q :=
      ⟨hsum, Nat.even_iff.mpr hparity, fun i => by
        simpa only [Nat.cast_add, Nat.cast_one] using hclose i⟩
    obtain ⟨H, hDec, hHG, hcount⟩ := hExact V G d ((le_max_left N₁ N₂).trans hn) hd hr hG q hq
    exact ⟨H, fun _ _ huv => hHG huv, fun i => (paper_count H i.val).trans (hcount i)⟩
  · obtain ⟨H, hDec, hHG, hcount⟩ := hOne V G d ((le_max_right N₁ N₂).trans hn) hd hr hG
    refine ⟨H, fun _ _ huv => hHG huv, fun i => ?_⟩
    rw [paper_count H i.val]
    simpa only [Nat.cast_add, Nat.cast_one] using hcount i

#print axioms PaperStatement.theorem_2_1
