import WOWII177.KeyClaim
import WOWII177.KeyLemma
import WOWII177.Connector

/-!
# WOWII Conjecture 177: main theorem

Theorem 8 (explicit connected dominating set) and Theorem 9 (Graffiti.pc 177) of `proof_177.md`.

* `exists_connected_dominating_set` (Theorem 8): let `G` be connected, `A` independent with
  `|A| ≥ 2`, `w ∈ A`, `k ≥ 1` with `deg a ≥ k` for every `a ∈ A \ {w}`, and `I` a maximum
  independent subset of `B = V \ A` (only `|J| ≤ |I|` for independent `J ⊆ B` is used). Then
  `G` has a connected dominating set `D` with `|D| + k ≤ |B| + |I|`.
* `conjecture177` (Theorem 9): `L(G) + b(G) ≥ 2 α(G) + σ(G)` for every finite connected graph on
  at least two vertices.
-/

open Finset SimpleGraph

namespace WOWII177

set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- **Theorem 8** (explicit connected dominating set). Let `G` be connected, `A` an independent
set with `|A| ≥ 2`, `w ∈ A`, and `k ≥ 1` with `deg a ≥ k` for every `a ∈ A \ {w}`. Let `I` be a
set at least as large as every independent subset of `B = V \ A` (e.g. a maximum independent
subset of `B`, so `|I| = α(G − A)`). Then there is a connected dominating set `D` with
`|D| + k ≤ |B| + |I|`.

Proof: take `a₀`, `K` from Lemma 6 and `X` from Lemma 7, put `D₀ = B \ X` and let `J` be a maximum
independent subset of `D₀`. Lemma 5 (inside `V \ X`) gives a connected `D₁ ⊇ D₀` with
`|D₁| + 1 ≤ |D₀| + |J|`. If some `x ∈ X` has no neighbour in `D₀`, put `D = D₁ ∪ {a₀}` and use
that `J ∪ {x}` is independent in `B`; otherwise put `D = D₁` and use that `J` is independent in
`B`. -/
theorem exists_connected_dominating_set (hG : G.Connected) {A : Finset V}
    (hA : G.IsIndepSet (A : Set V)) (hA2 : 2 ≤ A.card) {w : V} (hw : w ∈ A) {k : ℕ}
    (hk : 1 ≤ k) (hdeg : ∀ a ∈ A, a ≠ w → k ≤ G.degree a) {I : Finset V}
    (hImax : ∀ J ⊆ univ \ A, G.IsIndepSet (J : Set V) → J.card ≤ I.card) :
    ∃ D : Finset V, (G.induce (D : Set V)).Connected ∧ (∀ v, v ∉ D → ∃ u ∈ D, G.Adj v u) ∧
      D.card + k ≤ (univ \ A).card + I.card := by
  obtain ⟨a₀, ha₀A, ha₀w, K, hwK, hKa₀, hKclosed, hKconn, hkey⟩ := exists_key_vertex hA hw hA2
  obtain ⟨X, hXA, hXcard, hXconn, hX2, hX3, hX4⟩ :=
    exists_removable_set hG hA hw ha₀A ha₀w hk hdeg hwK hKa₀ hKclosed hKconn hkey
  set D₀ := (univ \ A) \ X with hD₀def
  have hmemD₀ : ∀ v, v ∈ D₀ ↔ v ∉ A ∧ v ∉ X := fun v => by simp [hD₀def]
  have hXB : X ⊆ univ \ A := fun x hx => by
    simpa using disjoint_left.1 hXA hx
  have hD₀card : D₀.card + X.card = (univ \ A).card := card_sdiff_add_card_eq_card hXB
  have hD₀B : D₀ ⊆ univ \ A := sdiff_subset
  obtain ⟨J, hJD₀, hJ, hJmax⟩ := exists_isIndepSet_subset_max (G := G) D₀
  -- every vertex of `D₀` is joined inside `D₀` to a vertex of `J`
  have hreach : ∀ v ∈ D₀, ∃ j ∈ J, ReachIn G D₀ j v := by
    intro v hv
    by_cases hvJ : v ∈ J
    · exact ⟨v, hvJ, ReachIn.refl hv⟩
    · obtain ⟨u, huJ, hvu⟩ := exists_adj_of_isIndepSet_subset_max hJD₀ hJ hJmax hv hvJ
      exact ⟨u, huJ, ReachIn.of_adj (hJD₀ huJ) hv hvu.symm⟩
  -- `a₀` has a neighbour in `D₀`; in particular `D₀` and `J` are nonempty
  obtain ⟨y₀, hy₀A, hy₀X, ha₀y₀⟩ := hX4 a₀ ha₀A ha₀w
  have hy₀ : y₀ ∈ D₀ := (hmemD₀ y₀).2 ⟨hy₀A, hy₀X⟩
  have hJne : J.Nonempty := by
    obtain ⟨j, hj, -⟩ := hreach y₀ hy₀
    exact ⟨j, hj⟩
  -- Lemma 5 inside `U = V \ X`
  have hU : ∀ x ∈ Xᶜ, ∀ y ∈ Xᶜ, ReachIn G Xᶜ x y := fun x hx y hy =>
    hXconn x y (mem_compl.1 hx) (mem_compl.1 hy)
  have hD₀U : D₀ ⊆ Xᶜ := fun v hv => mem_compl.2 ((hmemD₀ v).1 hv).2
  have hcompl : ∀ x ∈ Xᶜ, ∀ y ∈ Xᶜ, x ∉ D₀ → y ∉ D₀ → ¬ G.Adj x y := by
    intro x hx y hy hxD hyD hxy
    have hxA : x ∈ A := by
      by_contra h
      exact hxD ((hmemD₀ x).2 ⟨h, mem_compl.1 hx⟩)
    have hyA : y ∈ A := by
      by_contra h
      exact hyD ((hmemD₀ y).2 ⟨h, mem_compl.1 hy⟩)
    exact hA hxA hyA hxy.ne hxy
  obtain ⟨D₁, hD₀D₁, -, hD₁conn, hD₁card⟩ :=
    exists_connected_superset_of_subset hU hD₀U hcompl hJD₀ hJne hreach
  -- vertices of `A` are dominated by `D₀`
  have hdomA : ∀ v ∈ A, ∃ u ∈ D₀, G.Adj v u := by
    intro v hv
    by_cases hvw : v = w
    · subst hvw
      obtain ⟨y, hyA, hyX, hvy⟩ := hX3
      exact ⟨y, (hmemD₀ y).2 ⟨hyA, hyX⟩, hvy⟩
    · obtain ⟨y, hyA, hyX, hvy⟩ := hX4 v hv hvw
      exact ⟨y, (hmemD₀ y).2 ⟨hyA, hyX⟩, hvy⟩
  -- a vertex outside `D₁` lies in `A` or in `X`
  have hout : ∀ v, v ∉ D₁ → v ∈ A ∨ v ∈ X := by
    intro v hv
    by_contra h
    push Not at h
    exact hv (hD₀D₁ ((hmemD₀ v).2 h))
  have hJB : J ⊆ univ \ A := hJD₀.trans hD₀B
  by_cases hX' : ∃ x ∈ X, ∀ y ∈ D₀, ¬ G.Adj x y
  · -- some `x ∈ X` has no neighbour in `D₀`: add `a₀`
    obtain ⟨x, hxX, hxD₀⟩ := hX'
    refine ⟨insert a₀ D₁, induce_insert_connected hD₁conn (hD₀D₁ hy₀) ha₀y₀, ?_, ?_⟩
    · intro v hv
      have hvD₁ : v ∉ D₁ := fun h => hv (mem_insert_of_mem h)
      rcases hout v hvD₁ with hvA | hvX
      · obtain ⟨u, hu, hvu⟩ := hdomA v hvA
        exact ⟨u, mem_insert_of_mem (hD₀D₁ hu), hvu⟩
      · rcases hX2 v hvX with hav | ⟨y, hyA, hyX, hvy⟩
        · exact ⟨a₀, mem_insert_self _ _, hav.symm⟩
        · exact ⟨y, mem_insert_of_mem (hD₀D₁ ((hmemD₀ y).2 ⟨hyA, hyX⟩)), hvy⟩
    · have hxJ : x ∉ J := fun h => ((hmemD₀ x).1 (hJD₀ h)).2 hxX
      have hind : G.IsIndepSet ((insert x J : Finset V) : Set V) := by
        rw [coe_insert, IsIndepSet, Set.pairwise_insert]
        refine ⟨hJ, fun j hj _ => ⟨hxD₀ j (hJD₀ hj), fun hjx => hxD₀ j (hJD₀ hj) hjx.symm⟩⟩
      have hle := hImax (insert x J) (insert_subset (hXB hxX) hJB) hind
      rw [card_insert_of_notMem hxJ] at hle
      have hins := card_insert_le a₀ D₁
      omega
  · -- every `x ∈ X` has a neighbour in `D₀`: take `D₁`
    push Not at hX'
    refine ⟨D₁, hD₁conn, ?_, ?_⟩
    · intro v hv
      rcases hout v hv with hvA | hvX
      · obtain ⟨u, hu, hvu⟩ := hdomA v hvA
        exact ⟨u, hD₀D₁ hu, hvu⟩
      · obtain ⟨u, hu, hvu⟩ := hX' v hvX
        exact ⟨u, hD₀D₁ hu, hvu⟩
    · have hle := hImax J hJB hJ
      omega

/-- **Theorem 9: WOWII Conjecture 177** (DeLaViña–Waller 2008). For every finite connected graph
`G` on at least two vertices, `L(G) + b(G) ≥ 2 α(G) + σ(G)`.

Proof: if `σ ≤ 1` this is `conjecture177_of_secondSmallestDegree_le_one`. If `α ≤ 1`, `G` is
complete: a single vertex is a connected dominating set, so `L ≥ n − 1`, while `b ≥ 2` and
`σ ≤ n − 1`. Otherwise take a maximum independent set `A`, a vertex `w ∈ A` of minimum degree in
`A`, `k = σ`, and a maximum independent subset `I` of `V \ A`; Theorem 8 gives a connected
dominating set `D` with `|D| + σ ≤ |V \ A| + |I|`, and `L ≥ n − |D|`, `b ≥ |A| + |I|`. -/
theorem conjecture177 : Conjecture177 := by
  intro V _ _ G _ hG h2
  by_cases hσ : secondSmallestDegree G ≤ 1
  · exact conjecture177_of_secondSmallestDegree_le_one hG h2 hσ
  have hσn := secondSmallestDegree_lt_card (G := G) h2
  obtain ⟨u, v, huv⟩ := Fintype.exists_pair_of_one_lt_card h2
  by_cases hα : G.indepNum ≤ 1
  · -- complete graph: `{u}` is a connected dominating set
    have hdom : ∀ x, x ∉ ({u} : Finset V) → ∃ y ∈ ({u} : Finset V), G.Adj x y := by
      intro x hx
      rw [mem_singleton] at hx
      refine ⟨u, mem_singleton_self u, ?_⟩
      by_contra hxu
      have hind : G.IsIndepSet (({u, x} : Finset V) : Set V) := by
        rw [coe_insert, coe_singleton, IsIndepSet, Set.pairwise_insert]
        exact ⟨Set.pairwise_singleton _ _, fun y hy _ => by
          rw [Set.mem_singleton_iff] at hy
          subst hy
          exact ⟨fun h => hxu h.symm, hxu⟩⟩
      have := hind.card_le_indepNum
      rw [card_insert_of_notMem (by rw [mem_singleton]; exact fun h => hx h.symm),
        card_singleton] at this
      omega
    have hL := card_le_leafNumber_add_card (induce_singleton_connected u) hdom
    have hb := card_add_card_le_bipartiteNumber (G := G) (A := {u}) (B := {v})
      (by rw [coe_singleton]; exact Set.pairwise_singleton _ _)
      (by rw [coe_singleton]; exact Set.pairwise_singleton _ _)
      (disjoint_singleton.2 huv)
    simp only [card_singleton] at hL hb
    omega
  · -- `α ≥ 2`
    obtain ⟨A, hA, hAcard⟩ := exists_isIndepSet_card_eq_indepNum (G := G)
    have hA2 : 2 ≤ A.card := by omega
    have hAne : A.Nonempty := card_pos.1 (by omega)
    obtain ⟨w, hwA, hwmin⟩ := exists_min_image A (fun a => G.degree a) hAne
    have hdeg : ∀ a ∈ A, a ≠ w → secondSmallestDegree G ≤ G.degree a := by
      intro a ha haw
      rcases secondSmallestDegree_le_or_le (G := G) haw with h | h
      · exact h
      · exact h.trans (hwmin a ha)
    obtain ⟨I, hIB, hI, hImax⟩ := exists_isIndepSet_subset_max (G := G) (univ \ A)
    obtain ⟨D, hDconn, hDdom, hDcard⟩ :=
      exists_connected_dominating_set hG hA hA2 hwA (by omega) hdeg hImax
    have hL := card_le_leafNumber_add_card hDconn hDdom
    have hb : A.card + I.card ≤ bipartiteNumber G :=
      card_add_card_le_bipartiteNumber hA hI
        (disjoint_left.2 fun x hxA hxI => (mem_sdiff.1 (hIB hxI)).2 hxA)
    have hn : Fintype.card V = A.card + (univ \ A).card := by
      rw [card_univ_sdiff]
      have := card_le_univ A
      omega
    omega

end WOWII177
