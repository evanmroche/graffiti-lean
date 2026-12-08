import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Data.Multiset.Sort
import Mathlib.Order.Lattice.Nat

/-!
# Written on the Wall II, Conjecture 177: definitions, statement and infrastructure

Graffiti.pc Conjecture 177 (E. DeLaViña and B. Waller, *Spanning trees with many leaves and
average distance*, Electron. J. Combin. 15 (2008) R33):

> Let `G` be a simple connected graph on at least two vertices. Then
> `L(G) + b(G) ≥ 2 α(G) + σ(G)`,

where
* `L(G)` is the maximum number of leaves of a spanning tree of `G` (`leafNumber`),
* `b(G)` is the maximum order of an induced bipartite subgraph of `G` (`bipartiteNumber`),
* `α(G)` is the independence number of `G` (Mathlib's `SimpleGraph.indepNum`),
* `σ(G)` is the second smallest degree: sort the degrees `d₁ ≤ d₂ ≤ ⋯ ≤ dₙ`; then `σ(G) = d₂`
  (`secondSmallestDegree`).

All definitions below are first-principles definitions in terms of Mathlib's basic graph notions
(`SimpleGraph`, `≤` on graphs, `IsTree`, `degree`, `induce`, `IsBipartite`, `indepNum`).

## Contents

* Definitions and the statement `Conjecture177 : Prop`.
* Leaf number: `le_leafNumber` (every spanning tree is a lower bound), `leafNumber_le_card`,
  `exists_isTree_card_leaves_eq_leafNumber` (attained for connected `G`), and the bridge lemma
  `card_sub_card_le_leafNumber` / `card_le_leafNumber_add_card`: if `D` is a connected dominating
  set then `L(G) ≥ n − |D|`.
* Bipartite number: `induce_isBipartite_iff` (bipartite ⇔ union of two independent sets),
  `le_bipartiteNumber`, `card_add_card_le_bipartiteNumber`, `indepNum_le_bipartiteNumber`,
  `bipartiteNumber_le_two_mul_indepNum`, ...
* Independence: `exists_isIndepSet_card_eq_indepNum`, maximum independent sets are dominating
  (`exists_adj_of_isIndepSet_card_eq_indepNum`), the complement of an independent set in a connected
  graph on `≥ 2` vertices is dominating (`exists_adj_not_mem_of_isIndepSet`).
* Second smallest degree: `secondSmallestDegree_spec` (there is a minimum-degree vertex `u` and a
  vertex `v ≠ u` with `deg v = σ`, and every `w ≠ u` has `deg w ≥ σ`) and corollaries.
-/

open Finset SimpleGraph

namespace WOWII177

set_option linter.unusedSectionVars false

/-! ## Definitions and statement -/

section Defs

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)

open Classical in
/-- The **leaf number** `L(G)`: the maximum number of leaves (vertices of degree exactly one) of a
spanning tree of `G`. A spanning tree of `G` is a graph `T` on the same vertex set with `T ≤ G`
(every edge of `T` is an edge of `G`) and `T.IsTree` (connected and acyclic). The supremum of the
empty set is `0`, so `leafNumber G = 0` when `G` has no spanning tree (i.e. is disconnected). -/
noncomputable def leafNumber : ℕ :=
  sSup {k : ℕ | ∃ T : SimpleGraph V, T ≤ G ∧ T.IsTree ∧
    (univ.filter fun v => T.degree v = 1).card = k}

/-- The **bipartite number** `b(G)`: the maximum order `|S|` of a vertex set `S` whose induced
subgraph `G[S]` is bipartite (i.e. `2`-colourable, Mathlib's `IsBipartite`). -/
noncomputable def bipartiteNumber : ℕ :=
  sSup {k : ℕ | ∃ S : Finset V, (G.induce (S : Set V)).IsBipartite ∧ S.card = k}

/-- The **second smallest degree** `σ(G)`: order the degree sequence nondecreasingly,
`d₁ ≤ d₂ ≤ ⋯ ≤ dₙ`; then `σ(G) = d₂`, the entry at (`0`-based) index `1`. By convention it is `0`
for graphs with fewer than two vertices. -/
def secondSmallestDegree [DecidableRel G.Adj] : ℕ :=
  ((univ.val.map fun v => G.degree v).sort (· ≤ ·)).getD 1 0

end Defs

/-- **WOWII Conjecture 177** (DeLaViña–Waller 2008). For every finite simple connected graph `G`
on at least two vertices, `L(G) + b(G) ≥ 2 α(G) + σ(G)`. -/
def Conjecture177 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.Connected → 2 ≤ Fintype.card V →
      2 * G.indepNum + secondSmallestDegree G ≤ leafNumber G + bipartiteNumber G

/-! ## Leaf number -/

section LeafNumber

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

open Classical in
/-- The set whose supremum defines `leafNumber G` is bounded by `n`. -/
lemma leafNumber_bdd :
    BddAbove {k : ℕ | ∃ T : SimpleGraph V, T ≤ G ∧ T.IsTree ∧
      (univ.filter fun v => T.degree v = 1).card = k} :=
  ⟨Fintype.card V, by rintro k ⟨T, -, -, rfl⟩; exact card_le_univ _⟩

/-- Every spanning tree of `G` has at most `L(G)` leaves. -/
theorem le_leafNumber {T : SimpleGraph V} [DecidableRel T.Adj] (hle : T ≤ G) (hT : T.IsTree) :
    (univ.filter fun v => T.degree v = 1).card ≤ leafNumber G := by
  classical
  unfold leafNumber
  refine le_csSup leafNumber_bdd ⟨T, hle, hT, ?_⟩
  convert rfl

/-- `L(G) ≤ n`. -/
theorem leafNumber_le_card : leafNumber G ≤ Fintype.card V := by
  classical
  unfold leafNumber
  apply csSup_le'
  rintro k ⟨T, -, -, rfl⟩
  exact card_le_univ _

/-- For connected `G` the leaf number is attained by a spanning tree. -/
theorem exists_isTree_card_leaves_eq_leafNumber (hG : G.Connected) :
    ∃ T : SimpleGraph V, T ≤ G ∧ T.IsTree ∧
      ∀ [DecidableRel T.Adj], (univ.filter fun v => T.degree v = 1).card = leafNumber G := by
  classical
  have hmem := Nat.sSup_mem ?_ (leafNumber_bdd (G := G))
  · obtain ⟨T, hle, hT, hk⟩ := hmem
    refine ⟨T, hle, hT, ?_⟩
    intro inst
    unfold leafNumber
    rw [← hk]
    convert rfl
  · obtain ⟨T, hle, hT⟩ := hG.exists_isTree_le
    exact ⟨_, T, hle, hT, rfl⟩

/-- **Bridge lemma (connected dominating sets).** Let `D` be a set of vertices such that the
induced subgraph `G[D]` is connected and every vertex outside `D` has a neighbour in `D`. Then
`G` has a spanning tree in which every vertex outside `D` is a leaf; hence `L(G) ≥ n − |D|`.

Proof: let `H` be the graph consisting of all edges of `G` inside `D` together with one edge
`v — f v` for each `v ∉ D`, where `f v ∈ D` is a chosen neighbour of `v`. `H ≤ G`, `H` is connected,
so it has a spanning tree `T`; in `T` (as in `H`) each `v ∉ D` has the single neighbour `f v`. -/
theorem card_sub_card_le_leafNumber {D : Finset V} (hD : (G.induce (D : Set V)).Connected)
    (hdom : ∀ v, v ∉ D → ∃ w ∈ D, G.Adj v w) :
    Fintype.card V - D.card ≤ leafNumber G := by
  classical
  choose! f hfD hfadj using hdom
  -- auxiliary graph: edges of `G` inside `D`, plus the pendant edges `v — f v` for `v ∉ D`
  let H : SimpleGraph V :=
    SimpleGraph.fromRel fun x y => (x ∈ D ∧ y ∈ D ∧ G.Adj x y) ∨ (x ∉ D ∧ y = f x)
  have hHadj : ∀ x y, H.Adj x y ↔ x ≠ y ∧
      (((x ∈ D ∧ y ∈ D ∧ G.Adj x y) ∨ (x ∉ D ∧ y = f x)) ∨
        ((y ∈ D ∧ x ∈ D ∧ G.Adj y x) ∨ (y ∉ D ∧ x = f y))) :=
    fun x y => SimpleGraph.fromRel_adj _ _ _
  have hHG : H ≤ G := by
    intro x y h
    rw [hHadj] at h
    obtain ⟨-, (⟨-, -, h⟩ | ⟨hx, rfl⟩) | (⟨-, -, h⟩ | ⟨hy, rfl⟩)⟩ := h
    · exact h
    · exact hfadj x hx
    · exact h.symm
    · exact (hfadj y hy).symm
  -- the inclusion `D → V` is a homomorphism `G[D] →g H`
  let φ : G.induce (D : Set V) →g H :=
    { toFun := Subtype.val
      map_rel' := fun {a b} hab => by
        have hab' : G.Adj a.1 b.1 := hab
        rw [hHadj]
        exact ⟨G.ne_of_adj hab', Or.inl (Or.inl ⟨a.2, b.2, hab'⟩)⟩ }
  have hHconn : H.Connected := by
    obtain ⟨⟨d, hd⟩⟩ := hD.nonempty
    have hroot : ∀ x, ∃ y ∈ D, H.Reachable x y := by
      intro x
      by_cases hx : x ∈ D
      · exact ⟨x, hx, Reachable.refl _⟩
      · refine ⟨f x, hfD x hx, Adj.reachable ?_⟩
        rw [hHadj]
        exact ⟨fun h => hx (h ▸ hfD x hx), Or.inl (Or.inr ⟨hx, rfl⟩)⟩
    have hDD : ∀ y ∈ D, ∀ z ∈ D, H.Reachable y z := fun y hy z hz =>
      (hD.preconnected ⟨y, hy⟩ ⟨z, hz⟩).map φ
    refine (connected_iff H).2 ⟨fun x y => ?_, ⟨d⟩⟩
    obtain ⟨x', hx', hxx'⟩ := hroot x
    obtain ⟨y', hy', hyy'⟩ := hroot y
    exact hxx'.trans ((hDD x' hx' y' hy').trans hyy'.symm)
  obtain ⟨T, hTH, hT⟩ := hHconn.exists_isTree_le
  have hleaf : ∀ v, v ∉ D → T.degree v = 1 := by
    intro v hv
    have hne : v ≠ f v := fun h => hv (h ▸ hfD v hv)
    have : Nontrivial V := ⟨⟨v, f v, hne⟩⟩
    obtain ⟨w, hw⟩ := hT.connected.preconnected.exists_adj_of_nontrivial v
    have honly : ∀ w', T.Adj v w' → w' = f v := by
      intro w' hw'
      have h := hTH hw'
      rw [hHadj] at h
      obtain ⟨-, (⟨h, -, -⟩ | ⟨-, rfl⟩) | (⟨-, h, -⟩ | ⟨hw'D, hvf⟩)⟩ := h
      · exact absurd h hv
      · rfl
      · exact absurd h hv
      · exact absurd (by rw [hvf]; exact hfD w' hw'D) hv
    rw [degree_eq_one_iff_existsUnique_adj]
    exact ⟨w, hw, fun w' hw' => (honly w' hw').trans (honly w hw).symm⟩
  have hsub : univ \ D ⊆ univ.filter fun v => T.degree v = 1 := by
    intro v hv
    simp only [mem_sdiff, mem_univ, true_and] at hv
    simp only [mem_filter, mem_univ, true_and]
    exact hleaf v hv
  calc Fintype.card V - D.card = (univ \ D).card := (card_univ_sdiff D).symm
    _ ≤ _ := card_le_card hsub
    _ ≤ leafNumber G := le_leafNumber (hTH.trans hHG) hT

/-- The bridge lemma in additive form: `n ≤ L(G) + |D|` for a connected dominating set `D`. -/
theorem card_le_leafNumber_add_card {D : Finset V} (hD : (G.induce (D : Set V)).Connected)
    (hdom : ∀ v, v ∉ D → ∃ w ∈ D, G.Adj v w) :
    Fintype.card V ≤ leafNumber G + D.card := by
  have h := card_sub_card_le_leafNumber hD hdom
  have h' : D.card ≤ Fintype.card V := card_le_univ D
  omega

end LeafNumber

/-! ## Bipartite number -/

section Bipartite

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

/-- An induced subgraph `G[S]` is bipartite iff `S` is the union of two independent sets. -/
theorem induce_isBipartite_iff (S : Finset V) :
    (G.induce (S : Set V)).IsBipartite ↔
      ∃ A B : Finset V, A ∪ B = S ∧ G.IsIndepSet (A : Set V) ∧ G.IsIndepSet (B : Set V) := by
  constructor
  · rintro ⟨C⟩
    let c : V → Fin 2 := fun v => if h : v ∈ S then C ⟨v, h⟩ else 0
    have hc : ∀ u ∈ S, ∀ v ∈ S, G.Adj u v → c u ≠ c v := by
      intro u hu v hv huv
      simp only [c, dif_pos hu, dif_pos hv]
      exact C.valid huv
    have h01 : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide
    refine ⟨S.filter (c · = 0), S.filter (c · = 1), ?_, ?_, ?_⟩
    · ext v
      simp only [mem_union, mem_filter]
      have := h01 (c v)
      tauto
    · intro x hx y hy _ hxy
      rw [mem_coe, mem_filter] at hx hy
      exact hc x hx.1 y hy.1 hxy (hx.2.trans hy.2.symm)
    · intro x hx y hy _ hxy
      rw [mem_coe, mem_filter] at hx hy
      exact hc x hx.1 y hy.1 hxy (hx.2.trans hy.2.symm)
  · rintro ⟨A, B, hAB, hA, hB⟩
    refine ⟨Coloring.mk (fun v => if (v : V) ∈ A then (0 : Fin 2) else 1) fun {u v} huv => ?_⟩
    have huv' : G.Adj u.1 v.1 := huv
    have hu : u.1 ∈ A ∪ B := by rw [hAB]; exact u.2
    have hv : v.1 ∈ A ∪ B := by rw [hAB]; exact v.2
    rw [mem_union] at hu hv
    by_cases hua : u.1 ∈ A <;> by_cases hva : v.1 ∈ A <;> simp only [hua, hva, if_true, if_false]
    · exact absurd huv' (hA hua hva huv'.ne)
    · decide
    · decide
    · have hub : u.1 ∈ B := hu.resolve_left hua
      have hvb : v.1 ∈ B := hv.resolve_left hva
      exact absurd huv' (hB hub hvb huv'.ne)

/-- The set whose supremum defines `bipartiteNumber G` is bounded by `n`. -/
lemma bipartiteNumber_bdd :
    BddAbove {k : ℕ | ∃ S : Finset V, (G.induce (S : Set V)).IsBipartite ∧ S.card = k} :=
  ⟨Fintype.card V, by rintro k ⟨S, -, rfl⟩; exact card_le_univ _⟩

/-- Every induced bipartite subgraph has at most `b(G)` vertices. -/
theorem le_bipartiteNumber {S : Finset V} (hS : (G.induce (S : Set V)).IsBipartite) :
    S.card ≤ bipartiteNumber G :=
  le_csSup bipartiteNumber_bdd ⟨S, hS, rfl⟩

/-- `b(G) ≤ n`. -/
theorem bipartiteNumber_le_card : bipartiteNumber G ≤ Fintype.card V :=
  csSup_le' (by rintro k ⟨S, -, rfl⟩; exact card_le_univ _)

/-- The bipartite number is attained. -/
theorem exists_isBipartite_card_eq_bipartiteNumber :
    ∃ S : Finset V, (G.induce (S : Set V)).IsBipartite ∧ S.card = bipartiteNumber G := by
  have h0 : (G.induce ((∅ : Finset V) : Set V)).IsBipartite :=
    (induce_isBipartite_iff (G := G) ∅).2 ⟨∅, ∅, by simp, by simp, by simp⟩
  refine Nat.sSup_mem ?_ bipartiteNumber_bdd
  exact ⟨0, ∅, h0, rfl⟩

/-- The bipartite number is attained, in the form of two independent sets. -/
theorem exists_isIndepSet_union_card_eq_bipartiteNumber :
    ∃ A B : Finset V, G.IsIndepSet (A : Set V) ∧ G.IsIndepSet (B : Set V) ∧
      (A ∪ B).card = bipartiteNumber G := by
  obtain ⟨S, hS, hcard⟩ := exists_isBipartite_card_eq_bipartiteNumber (G := G)
  obtain ⟨A, B, hAB, hA, hB⟩ := (induce_isBipartite_iff S).1 hS
  exact ⟨A, B, hA, hB, hAB ▸ hcard⟩

/-- The union of two independent sets induces a bipartite subgraph: `|A ∪ B| ≤ b(G)`. -/
theorem card_union_le_bipartiteNumber {A B : Finset V} (hA : G.IsIndepSet (A : Set V))
    (hB : G.IsIndepSet (B : Set V)) : (A ∪ B).card ≤ bipartiteNumber G :=
  le_bipartiteNumber ((induce_isBipartite_iff _).2 ⟨A, B, rfl, hA, hB⟩)

/-- Two disjoint independent sets: `|A| + |B| ≤ b(G)`. -/
theorem card_add_card_le_bipartiteNumber {A B : Finset V} (hA : G.IsIndepSet (A : Set V))
    (hB : G.IsIndepSet (B : Set V)) (hAB : Disjoint A B) :
    A.card + B.card ≤ bipartiteNumber G := by
  rw [← card_union_of_disjoint hAB]
  exact card_union_le_bipartiteNumber hA hB

/-- `α(G) ≤ b(G)`. -/
theorem indepNum_le_bipartiteNumber : G.indepNum ≤ bipartiteNumber G := by
  obtain ⟨A, hA⟩ := G.exists_isNIndepSet_indepNum
  rw [← hA.card_eq]
  simpa using card_union_le_bipartiteNumber hA.isIndepSet (B := ∅) (by simp)

/-- `b(G) ≤ 2 α(G)`. -/
theorem bipartiteNumber_le_two_mul_indepNum : bipartiteNumber G ≤ 2 * G.indepNum := by
  obtain ⟨A, B, hA, hB, hcard⟩ := exists_isIndepSet_union_card_eq_bipartiteNumber (G := G)
  rw [← hcard]
  have h1 := hA.card_le_indepNum
  have h2 := hB.card_le_indepNum
  have h3 := card_union_le A B
  omega

end Bipartite

/-! ## Independence number -/

section Independence

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

/-- A maximum independent set exists. -/
theorem exists_isIndepSet_card_eq_indepNum :
    ∃ A : Finset V, G.IsIndepSet (A : Set V) ∧ A.card = G.indepNum := by
  obtain ⟨A, hA⟩ := G.exists_isNIndepSet_indepNum
  exact ⟨A, hA.isIndepSet, hA.card_eq⟩

/-- In a maximum independent set `A`, every vertex outside `A` has a neighbour in `A`
(`A` is dominating). -/
theorem exists_adj_of_isIndepSet_card_eq_indepNum {A : Finset V}
    (hA : G.IsIndepSet (A : Set V)) (hcard : A.card = G.indepNum) {v : V} (hv : v ∉ A) :
    ∃ w ∈ A, G.Adj v w := by
  by_contra h
  push Not at h
  have hind : G.IsIndepSet ((insert v A : Finset V) : Set V) := by
    rw [coe_insert, IsIndepSet, Set.pairwise_insert]
    refine ⟨hA, fun w hw _ => ⟨h w hw, fun hwv => h w hw hwv.symm⟩⟩
  have := hind.card_le_indepNum
  rw [card_insert_of_notMem hv] at this
  omega

/-- In a connected graph on at least two vertices, every vertex `v` of an independent set `A`
has a neighbour outside `A`. -/
theorem exists_adj_not_mem_of_isIndepSet (hG : G.Connected) (h2 : 2 ≤ Fintype.card V)
    {A : Finset V} (hA : G.IsIndepSet (A : Set V)) {v : V} (hv : v ∈ A) :
    ∃ w, w ∉ A ∧ G.Adj v w := by
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.1 h2
  obtain ⟨w, hw⟩ := hG.preconnected.exists_adj_of_nontrivial v
  exact ⟨w, fun hwA => hA hv hwA hw.ne hw, hw⟩

/-- In a connected graph on at least two vertices, the complement `V \ A` of an independent set
`A` is a dominating set. -/
theorem exists_adj_mem_sdiff_of_isIndepSet (hG : G.Connected) (h2 : 2 ≤ Fintype.card V)
    {A : Finset V} (hA : G.IsIndepSet (A : Set V)) :
    ∀ v, v ∉ univ \ A → ∃ w ∈ univ \ A, G.Adj v w := by
  intro v hv
  have hvA : v ∈ A := by simpa using hv
  obtain ⟨w, hw, hadj⟩ := exists_adj_not_mem_of_isIndepSet hG h2 hA hvA
  exact ⟨w, by simpa using hw, hadj⟩

end Independence

/-! ## Growing connected vertex sets -/

section Connectivity

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

/-- A single vertex induces a connected subgraph. -/
theorem induce_singleton_connected (x : V) :
    (G.induce ((({x} : Finset V)) : Set V)).Connected := by
  rw [coe_singleton]
  refine (connected_iff _).2 ⟨fun a b => ?_, ⟨⟨x, rfl⟩⟩⟩
  rw [Subsingleton.elim a b]

/-- Two connected vertex sets joined by an edge induce a connected subgraph. -/
theorem induce_union_connected_of_adj {D E : Finset V} (hD : (G.induce (D : Set V)).Connected)
    (hE : (G.induce (E : Set V)).Connected) {x y : V} (hx : x ∈ D) (hy : y ∈ E)
    (hxy : G.Adj x y) : (G.induce ((D ∪ E : Finset V) : Set V)).Connected := by
  rw [coe_union]
  exact connected_induce_union hD.preconnected hE.preconnected hx hy hxy

/-- Two connected vertex sets sharing a vertex induce a connected subgraph. -/
theorem induce_union_connected_of_mem {D E : Finset V} (hD : (G.induce (D : Set V)).Connected)
    (hE : (G.induce (E : Set V)).Connected) {x : V} (hxD : x ∈ D) (hxE : x ∈ E) :
    (G.induce ((D ∪ E : Finset V) : Set V)).Connected := by
  rw [coe_union]
  exact induce_union_connected hD.preconnected hE.preconnected ⟨x, hxD, hxE⟩

/-- Adding to a connected vertex set a vertex adjacent to it keeps it connected. -/
theorem induce_insert_connected {D : Finset V} (hD : (G.induce (D : Set V)).Connected)
    {x d : V} (hd : d ∈ D) (hxd : G.Adj x d) :
    (G.induce ((insert x D : Finset V) : Set V)).Connected := by
  rw [insert_eq, union_comm]
  exact induce_union_connected_of_adj hD (induce_singleton_connected x) hd (mem_singleton_self x)
    hxd.symm

/-- If `G` is connected, so is `G[univ]`. -/
theorem induce_univ_connected (hG : G.Connected) :
    (G.induce ((univ : Finset V) : Set V)).Connected := by
  rw [coe_univ]
  exact (induceUnivIso G).symm.connected_iff.1 hG

end Connectivity

/-! ## Independent subsets of a vertex set -/

section IndepSubset

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

/-- Every vertex set `B` contains a maximum independent subset (of size `α(G[B])`). -/
theorem exists_isIndepSet_subset_max (B : Finset V) :
    ∃ I ⊆ B, G.IsIndepSet (I : Set V) ∧
      ∀ J ⊆ B, G.IsIndepSet (J : Set V) → J.card ≤ I.card := by
  classical
  obtain ⟨I, hI, hmax⟩ := (B.powerset.filter fun J : Finset V => G.IsIndepSet (J : Set V)).exists_max_image
    card ⟨∅, by simp⟩
  rw [mem_filter, mem_powerset] at hI
  refine ⟨I, hI.1, hI.2, fun J hJ hJi => hmax J ?_⟩
  rw [mem_filter, mem_powerset]
  exact ⟨hJ, hJi⟩

/-- A maximum independent subset `I` of `B` dominates `B`: every `v ∈ B \ I` has a neighbour
in `I`. -/
theorem exists_adj_of_isIndepSet_subset_max {B I : Finset V} (hIB : I ⊆ B)
    (hI : G.IsIndepSet (I : Set V))
    (hmax : ∀ J ⊆ B, G.IsIndepSet (J : Set V) → J.card ≤ I.card) {v : V} (hvB : v ∈ B)
    (hvI : v ∉ I) : ∃ w ∈ I, G.Adj v w := by
  by_contra h
  push Not at h
  have hind : G.IsIndepSet ((insert v I : Finset V) : Set V) := by
    rw [coe_insert, IsIndepSet, Set.pairwise_insert]
    exact ⟨hI, fun w hw _ => ⟨h w hw, fun hwv => h w hw hwv.symm⟩⟩
  have := hmax (insert v I) (insert_subset hvB hIB) hind
  rw [card_insert_of_notMem hvI] at this
  omega

end IndepSubset

/-! ## Second smallest degree -/

section SecondSmallestDegree

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- **Characterisation of `σ(G)`.** If `n ≥ 2`, there are distinct vertices `u, v` such that `u`
has minimum degree, `deg v = σ(G)`, and every vertex other than `u` has degree at least `σ(G)`. -/
theorem secondSmallestDegree_spec (h2 : 2 ≤ Fintype.card V) :
    ∃ u v : V, u ≠ v ∧ (∀ w, G.degree u ≤ G.degree w) ∧ G.degree v = secondSmallestDegree G ∧
      ∀ w, w ≠ u → secondSmallestDegree G ≤ G.degree w := by
  have : Nonempty V := by
    have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.1 h2
    infer_instance
  obtain ⟨u, -, hu⟩ := exists_min_image univ (fun v => G.degree v) univ_nonempty
  have hne : (univ.erase u).Nonempty := by
    rw [← card_pos, card_erase_of_mem (mem_univ u), card_univ]
    omega
  obtain ⟨v, hv, hvmin⟩ := exists_min_image (univ.erase u) (fun v => G.degree v) hne
  have hvu : v ≠ u := ne_of_mem_erase hv
  have e1 : (univ : Finset V).val = u ::ₘ (univ.erase u).val := by
    rw [erase_val, Multiset.cons_erase (mem_univ u)]
  have e2 : (univ.erase u).val = v ::ₘ ((univ.erase u).erase v).val := by
    rw [erase_val ((univ.erase u)) v, Multiset.cons_erase hv]
  have s1 : ((G.degree v ::ₘ (((univ.erase u).erase v).val.map fun w => G.degree w)).sort
      (· ≤ ·)) = G.degree v ::
        ((((univ.erase u).erase v).val.map fun w => G.degree w).sort (· ≤ ·)) := by
    apply Multiset.sort_cons
    intro b hb
    obtain ⟨w, hw, rfl⟩ := Multiset.mem_map.1 hb
    exact hvmin w (mem_of_mem_erase hw)
  have s0 : ((G.degree u ::ₘ (G.degree v ::ₘ
      (((univ.erase u).erase v).val.map fun w => G.degree w))).sort (· ≤ ·)) =
      G.degree u :: ((G.degree v ::ₘ
        (((univ.erase u).erase v).val.map fun w => G.degree w)).sort (· ≤ ·)) := by
    apply Multiset.sort_cons
    intro b hb
    rcases Multiset.mem_cons.1 hb with rfl | hb
    · exact hu v (mem_univ v)
    · obtain ⟨w, -, rfl⟩ := Multiset.mem_map.1 hb
      exact hu w (mem_univ w)
  have hσ : secondSmallestDegree G = G.degree v := by
    unfold secondSmallestDegree
    rw [e1, Multiset.map_cons, e2, Multiset.map_cons, s0, s1]
    rfl
  refine ⟨u, v, hvu.symm, fun w => hu w (mem_univ w), hσ.symm, fun w hw => ?_⟩
  rw [hσ]
  exact hvmin w (mem_erase.2 ⟨hw, mem_univ w⟩)

/-- There are two distinct vertices of degree at most `σ(G)`. -/
theorem exists_ne_degree_le_secondSmallestDegree (h2 : 2 ≤ Fintype.card V) :
    ∃ u v : V, u ≠ v ∧ G.degree u ≤ secondSmallestDegree G ∧
      G.degree v ≤ secondSmallestDegree G := by
  obtain ⟨u, v, huv, hu, hv, -⟩ := secondSmallestDegree_spec (G := G) h2
  exact ⟨u, v, huv, hv ▸ hu v, hv.le⟩

/-- All vertices but (at most) one have degree at least `σ(G)`: of any two distinct vertices, one
has degree at least `σ(G)`. -/
theorem secondSmallestDegree_le_or_le {x y : V} (hxy : x ≠ y) :
    secondSmallestDegree G ≤ G.degree x ∨ secondSmallestDegree G ≤ G.degree y := by
  have h2 : 2 ≤ Fintype.card V := Fintype.one_lt_card_iff.2 ⟨x, y, hxy⟩
  obtain ⟨u, -, -, -, -, h⟩ := secondSmallestDegree_spec (G := G) h2
  by_cases hx : x = u
  · exact Or.inr (h y (hx ▸ hxy.symm))
  · exact Or.inl (h x hx)

/-- Of any two distinct vertices, the larger degree is at least `σ(G)`. -/
theorem secondSmallestDegree_le_max {x y : V} (hxy : x ≠ y) :
    secondSmallestDegree G ≤ max (G.degree x) (G.degree y) := by
  rcases secondSmallestDegree_le_or_le (G := G) hxy with h | h
  · exact h.trans (le_max_left _ _)
  · exact h.trans (le_max_right _ _)

/-- At most one vertex has degree smaller than `σ(G)`. -/
theorem card_filter_degree_lt_secondSmallestDegree_le_one :
    (univ.filter fun w => G.degree w < secondSmallestDegree G).card ≤ 1 := by
  by_cases h2 : 2 ≤ Fintype.card V
  · obtain ⟨u, -, -, -, -, h⟩ := secondSmallestDegree_spec (G := G) h2
    calc (univ.filter fun w => G.degree w < secondSmallestDegree G).card
        ≤ ({u} : Finset V).card := by
          apply card_le_card
          intro w hw
          rw [mem_filter] at hw
          rw [mem_singleton]
          by_contra hne
          exact absurd (h w hne) (not_le.2 hw.2)
      _ = 1 := card_singleton u
  · exact (card_filter_le _ _).trans (by rw [card_univ]; omega)

/-- `δ(G) ≤ σ(G)` (for `n ≥ 2`). -/
theorem minDegree_le_secondSmallestDegree (h2 : 2 ≤ Fintype.card V) :
    G.minDegree ≤ secondSmallestDegree G := by
  obtain ⟨u, v, -, -, hv, -⟩ := secondSmallestDegree_spec (G := G) h2
  rw [← hv]
  exact G.minDegree_le_degree v

/-- `σ(G) < n` (for `n ≥ 2`). -/
theorem secondSmallestDegree_lt_card (h2 : 2 ≤ Fintype.card V) :
    secondSmallestDegree G < Fintype.card V := by
  obtain ⟨u, v, -, -, hv, -⟩ := secondSmallestDegree_spec (G := G) h2
  rw [← hv]
  exact G.degree_lt_card_verts v

end SecondSmallestDegree

end WOWII177
