import WOWII177.Basic
import FormalConjecturesForMathlib.Combinatorics.SimpleGraph.SpanningTree
import FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Induced
import FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Degrees

/-!
# WOWII Conjecture 177: agreement with the `formal-conjectures` library definitions

The `FormalConjecturesForMathlib` library already defines the invariants occurring in Graffiti.pc
conjectures: `SimpleGraph.Ls` (maximum number of leaves of a spanning tree, as a real number, via
spanning `Subgraph`s), `SimpleGraph.b` (largest induced bipartite subgraph, as a real number) and
`SimpleGraph.secondSmallestDegree`. We show that our first-principles definitions agree with them,
so `Conjecture177` is equivalent to the statement phrased with the library definitions.
-/

open Finset SimpleGraph

namespace WOWII177

set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Our `σ(G)` is the library's `secondSmallestDegree` (definitionally). -/
theorem secondSmallestDegree_eq_repo : secondSmallestDegree G = G.secondSmallestDegree := rfl

/-- Our `b(G)` is the library's `b` (definitionally, up to the cast to `ℝ`). -/
theorem bipartiteNumber_eq_repo : (bipartiteNumber G : ℝ) = SimpleGraph.b G := rfl

/-- The supremum of the image of a bounded set of naturals in `ℝ`. -/
lemma real_sSup_image_natCast {s : Set ℕ} (hs : BddAbove s) :
    sSup ((Nat.cast : ℕ → ℝ) '' s) = ((sSup s : ℕ) : ℝ) := by
  rcases s.eq_empty_or_nonempty with rfl | hne
  · simp [Real.sSup_empty]
  · have hmem := Nat.sSup_mem hne hs
    apply IsGreatest.csSup_eq
    refine ⟨⟨_, hmem, rfl⟩, ?_⟩
    rintro _ ⟨k, hk, rfl⟩
    exact_mod_cast le_csSup hs hk

/-- Degrees in equal graphs agree (whatever the `Fintype` instances). -/
lemma degree_eq_of_eq {T₁ T₂ : SimpleGraph V} (h : T₁ = T₂) (v : V)
    [Fintype (T₁.neighborSet v)] [Fintype (T₂.neighborSet v)] : T₁.degree v = T₂.degree v := by
  subst h
  congr 1
  exact Subsingleton.elim _ _

/-- Our `L(G)` is the library's `Ls` (spanning trees as spanning subgraphs `T : G.Subgraph`). -/
theorem leafNumber_eq_Ls : (leafNumber G : ℝ) = G.Ls := by
  classical
  unfold leafNumber Ls
  rw [← real_sSup_image_natCast leafNumber_bdd]
  congr 1
  ext x
  simp only [Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨k, ⟨T, hle, hT, rfl⟩, rfl⟩
    set T' : G.Subgraph := SimpleGraph.toSubgraph (G := G) T hle with hT'def
    have hsp : T'.IsSpanning := SimpleGraph.toSubgraph.isSpanning T hle
    have hcoe : T'.spanningCoe = T := rfl
    refine ⟨T', ⟨hsp, ?_⟩, ?_⟩
    · exact (T'.spanningCoeEquivCoeOfSpanning hsp).isTree_iff.1 (hcoe ▸ hT)
    · norm_cast
      apply congrArg Finset.card
      ext v
      simp only [mem_filter, Set.mem_toFinset, mem_univ, true_and]
      rw [← Subgraph.degree_spanningCoe, degree_eq_of_eq hcoe v]
      have := hsp v
      tauto
  · rintro ⟨T', ⟨hsp, hT'⟩, rfl⟩
    refine ⟨_, ⟨T'.spanningCoe, T'.spanningCoe_le,
      (T'.spanningCoeEquivCoeOfSpanning hsp).isTree_iff.2 hT', rfl⟩, ?_⟩
    norm_cast
    apply congrArg Finset.card
    ext v
    simp only [mem_filter, Set.mem_toFinset, mem_univ, true_and]
    rw [← Subgraph.degree_spanningCoe (G' := T') v]
    have := hsp v
    constructor
    · intro h
      exact ⟨this, by convert h⟩
    · intro h
      convert h.2

/-- `Conjecture177` is equivalent to its formulation with the `formal-conjectures` library
definitions `Ls`, `b`, `secondSmallestDegree` (and Mathlib's `indepNum`). -/
theorem conjecture177_iff_repo : Conjecture177 ↔
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      G.Connected → 2 ≤ Fintype.card V →
        2 * (G.indepNum : ℝ) + (G.secondSmallestDegree : ℝ) ≤ G.Ls + SimpleGraph.b G := by
  unfold Conjecture177
  refine forall_congr' fun V => ?_
  refine forall_congr' fun _ => ?_
  refine forall_congr' fun _ => ?_
  refine forall_congr' fun G => ?_
  refine forall_congr' fun _ => ?_
  rw [← leafNumber_eq_Ls, ← bipartiteNumber_eq_repo, ← secondSmallestDegree_eq_repo]
  exact_mod_cast Iff.rfl

end WOWII177
