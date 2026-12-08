import WOWII177.Main
import WOWII177.Compat

/-!
# WOWII Conjecture 177 in the vocabulary of `formal-conjectures`

The statement below is phrased exactly in the style of the `WrittenOnTheWallII` files of the
`formal-conjectures` benchmark (compare `GraphConjecture176.lean`): it uses the library's
`SimpleGraph.Ls` (maximum number of leaves of a spanning tree), `SimpleGraph.b` (largest induced
bipartite subgraph), `SimpleGraph.secondSmallestDegree` and Mathlib's `indepNum`, all as real
numbers. It follows from `conjecture177` and the equivalence `conjecture177_iff_repo`.
-/

open SimpleGraph

namespace WOWII177

/-- **Graffiti.pc Conjecture 177**, stated with the `formal-conjectures` definitions: for every
finite simple connected graph `G` on at least two vertices, `L(G) + b(G) ≥ 2 α(G) + σ(G)`. -/
theorem conjecture177_formal_conjectures :
    ∀ (V : Type) [Fintype V] [DecidableEq V] [Nontrivial V]
      (G : SimpleGraph V) [DecidableRel G.Adj], G.Connected →
        Ls G + b G ≥ 2 * (G.indepNum : ℝ) + G.secondSmallestDegree := by
  intro V _ _ _ G _ hG
  exact conjecture177_iff_repo.1 conjecture177 V G hG Fintype.one_lt_card
