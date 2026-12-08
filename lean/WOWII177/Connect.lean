import WOWII177.Basic

/-!
# WOWII Conjecture 177: connecting dominating sets

* `ReachIn G D x y`: `x` and `y` are joined by a walk of `G` inside `D` (i.e. in `G[D]`), with
  `refl`, `symm`, `trans`, `of_adj`, `mono`, and `induce_connected_iff_reachIn`.
* `exists_gap_vertex`: if `V \ D` is independent, `G` is connected, and `C ⊆ D` is a union of
  components of `G[D]` with `∅ ≠ C ≠ D`, then some `a ∉ D` is adjacent both to `C` and to `D \ C`.
* `exists_connected_superset`: if `V \ D` is independent, `G` is connected, and `J ⊆ D` is a
  nonempty set such that every vertex of `D` is joined inside `D` to some vertex of `J` (e.g. `J`
  meets every component of `G[D]`), then there is `D' ⊇ D` with `G[D']` connected and
  `|D'| + 1 ≤ |D| + |J|`.
* `two_mul_indepNum_add_one_le`: `2 α(G) + 1 ≤ L(G) + b(G)` for connected `G` with `n ≥ 2`; hence
  the conjecture holds when `σ(G) ≤ 1` (`conjecture177_of_secondSmallestDegree_le_one`).
-/

open Finset SimpleGraph

namespace WOWII177

set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

/-- `x` and `y` lie in `D` and are joined by a walk of the induced subgraph `G[D]`. -/
def ReachIn (G : SimpleGraph V) (D : Finset V) (x y : V) : Prop :=
  ∃ (hx : x ∈ D) (hy : y ∈ D), (G.induce (D : Set V)).Reachable ⟨x, hx⟩ ⟨y, hy⟩

namespace ReachIn

variable {D D' : Finset V} {x y z : V}

theorem left_mem (h : ReachIn G D x y) : x ∈ D := h.1

theorem right_mem (h : ReachIn G D x y) : y ∈ D := h.2.1

theorem refl (hx : x ∈ D) : ReachIn G D x x := ⟨hx, hx, Reachable.refl _⟩

theorem symm (h : ReachIn G D x y) : ReachIn G D y x := by
  obtain ⟨hx, hy, h⟩ := h
  exact ⟨hy, hx, h.symm⟩

theorem trans (h₁ : ReachIn G D x y) (h₂ : ReachIn G D y z) : ReachIn G D x z := by
  obtain ⟨hx, hy, h₁⟩ := h₁
  obtain ⟨_, hz, h₂⟩ := h₂
  exact ⟨hx, hz, h₁.trans h₂⟩

theorem of_adj (hx : x ∈ D) (hy : y ∈ D) (h : G.Adj x y) : ReachIn G D x y :=
  ⟨hx, hy, Adj.reachable (G := G.induce (D : Set V)) (u := ⟨x, hx⟩) (v := ⟨y, hy⟩) h⟩

theorem mono (hDD' : D ⊆ D') (h : ReachIn G D x y) : ReachIn G D' x y := by
  obtain ⟨hx, hy, h⟩ := h
  exact ⟨hDD' hx, hDD' hy, h.map (induceHomOfLE G (coe_subset.2 hDD')).toHom⟩

end ReachIn

/-- `G[D]` is connected iff `D` is nonempty and any two vertices of `D` are joined inside `D`. -/
theorem induce_connected_iff_reachIn {D : Finset V} :
    (G.induce (D : Set V)).Connected ↔ D.Nonempty ∧ ∀ x ∈ D, ∀ y ∈ D, ReachIn G D x y := by
  constructor
  · intro h
    obtain ⟨⟨x, hx⟩⟩ := h.nonempty
    exact ⟨⟨x, hx⟩, fun x hx y hy => ⟨hx, hy, h.preconnected _ _⟩⟩
  · rintro ⟨⟨x, hx⟩, h⟩
    refine (connected_iff _).2 ⟨fun a b => ?_, ⟨⟨x, hx⟩⟩⟩
    obtain ⟨_, _, hab⟩ := h a.1 a.2 b.1 b.2
    exact hab

/-- **Gap lemma.** Let `G` be connected and `V \ D` independent. If `C ⊆ D` has no `G`-edge to
`D \ C`, `C` is nonempty and `D \ C` is nonempty, then some vertex `a ∉ D` is adjacent to a
vertex of `C` and to a vertex of `D \ C`. -/
theorem exists_gap_vertex (hG : G.Connected) {D C : Finset V}
    (hclosed : ∀ c ∈ C, ∀ d ∈ D, d ∉ C → ¬ G.Adj c d)
    (hcompl : ∀ x y, x ∉ D → y ∉ D → ¬ G.Adj x y)
    {c₀ d₀ : V} (hc₀ : c₀ ∈ C) (hd₀ : d₀ ∈ D) (hd₀C : d₀ ∉ C) :
    ∃ a, a ∉ D ∧ ∃ c ∈ C, ∃ d ∈ D, d ∉ C ∧ G.Adj a c ∧ G.Adj a d := by
  let X : Set V := {v | v ∈ C ∨ (v ∉ D ∧ ∃ c ∈ C, G.Adj v c)}
  obtain ⟨p⟩ := hG.preconnected c₀ d₀
  have hc₀X : c₀ ∈ X := Or.inl hc₀
  have hd₀X : d₀ ∉ X := by
    rintro (h | ⟨h, -⟩)
    · exact hd₀C h
    · exact h hd₀
  obtain ⟨dt, -, hu, hw⟩ := p.exists_boundary_dart X hc₀X hd₀X
  have hadj : G.Adj dt.fst dt.snd := dt.adj
  have hw1 : dt.snd ∉ C := fun h => hw (Or.inl h)
  have hw2 : ¬ (dt.snd ∉ D ∧ ∃ c ∈ C, G.Adj dt.snd c) := fun h => hw (Or.inr h)
  rcases hu with hu | ⟨huD, c, hc, huc⟩
  · by_cases hwD : dt.snd ∈ D
    · exact absurd hadj (hclosed _ hu _ hwD hw1)
    · exact absurd ⟨hwD, dt.fst, hu, hadj.symm⟩ hw2
  · by_cases hwD : dt.snd ∈ D
    · exact ⟨dt.fst, huD, c, hc, dt.snd, hwD, hw1, huc, hadj⟩
    · exact absurd hadj (hcompl _ _ huD hwD)

/-- **Connecting lemma.** Let `G` be connected and `V \ D` independent. Let `J ⊆ D` be nonempty
such that every vertex of `D` is joined inside `D` to a vertex of `J`. Then there is `D' ⊇ D`
with `G[D']` connected and `|D'| + 1 ≤ |D| + |J|` (one vertex of `V \ D` is added per merge of
two components of `G[D]`). -/
theorem exists_connected_superset (hG : G.Connected) {D J : Finset V}
    (hcompl : ∀ x y, x ∉ D → y ∉ D → ¬ G.Adj x y) (hJD : J ⊆ D) (hJne : J.Nonempty)
    (hreach : ∀ v ∈ D, ∃ j ∈ J, ReachIn G D j v) :
    ∃ D' : Finset V, D ⊆ D' ∧ (G.induce (D' : Set V)).Connected ∧
      D'.card + 1 ≤ D.card + J.card := by
  induction hk : J.card using Nat.strong_induction_on generalizing D J with
  | _ k ih =>
  by_cases hall : ∀ j₁ ∈ J, ∀ j₂ ∈ J, ReachIn G D j₁ j₂
  · refine ⟨D, Subset.refl _, ?_, ?_⟩
    · rw [induce_connected_iff_reachIn]
      obtain ⟨j, hj⟩ := hJne
      refine ⟨⟨j, hJD hj⟩, fun x hx y hy => ?_⟩
      obtain ⟨jx, hjx, hx'⟩ := hreach x hx
      obtain ⟨jy, hjy, hy'⟩ := hreach y hy
      exact hx'.symm.trans ((hall jx hjx jy hjy).trans hy')
    · have := hJne.card_pos
      omega
  · push Not at hall
    obtain ⟨j₁, hj₁, j₂, hj₂, hnr⟩ := hall
    classical
    set C := D.filter (fun v => ReachIn G D j₁ v) with hCdef
    have hCD : C ⊆ D := filter_subset _ _
    have hclosed : ∀ c ∈ C, ∀ d ∈ D, d ∉ C → ¬ G.Adj c d := by
      intro c hc d hd hdC hcd
      apply hdC
      rw [hCdef, mem_filter] at hc ⊢
      exact ⟨hd, hc.2.trans (ReachIn.of_adj hc.1 hd hcd)⟩
    have hj₁C : j₁ ∈ C := mem_filter.2 ⟨hJD hj₁, ReachIn.refl (hJD hj₁)⟩
    have hj₂C : j₂ ∉ C := fun h => hnr (mem_filter.1 h).2
    obtain ⟨a, haD, c, hc, d, hd, hdC, hac, had⟩ :=
      exists_gap_vertex hG hclosed hcompl hj₁C (hJD hj₂) hj₂C
    obtain ⟨jd, hjd, hjdd⟩ := hreach d hd
    have hjd1 : jd ≠ j₁ := by
      rintro rfl
      exact hdC (mem_filter.2 ⟨hd, hjdd⟩)
    have hDD' : D ⊆ insert a D := subset_insert _ _
    have ha' : a ∈ insert a D := mem_insert_self _ _
    have hjd' : jd ∈ J.erase j₁ := mem_erase.2 ⟨hjd1, hjd⟩
    have hJ'card : (J.erase j₁).card + 1 = J.card := card_erase_add_one hj₁
    have hjd_a : ReachIn G (insert a D) jd a :=
      (hjdd.mono hDD').trans (ReachIn.of_adj (hDD' hd) ha' had.symm)
    obtain ⟨D'', hD'D'', hconn, hcard⟩ := ih (J.erase j₁).card (by omega)
      (D := insert a D) (J := J.erase j₁)
      (fun x y hx hy => hcompl x y (fun h => hx (hDD' h)) (fun h => hy (hDD' h)))
      ((erase_subset _ _).trans (hJD.trans hDD')) ⟨jd, hjd'⟩
      (by
        intro v hv
        rcases mem_insert.1 hv with rfl | hvD
        · exact ⟨jd, hjd', hjd_a⟩
        · obtain ⟨j, hj, hjv⟩ := hreach v hvD
          by_cases hj1 : j = j₁
          · rw [hj1] at hjv
            refine ⟨jd, hjd', ?_⟩
            have hcj : ReachIn G D j₁ c := (mem_filter.1 hc).2
            exact hjd_a.trans ((ReachIn.of_adj ha' (hDD' (hCD hc)) hac).trans
              ((hcj.symm.mono hDD').trans (hjv.mono hDD')))
          · exact ⟨j, mem_erase.2 ⟨hj1, hj⟩, hjv.mono hDD'⟩)
      rfl
    refine ⟨D'', hDD'.trans hD'D'', hconn, ?_⟩
    have : (insert a D).card = D.card + 1 := card_insert_of_notMem haD
    omega

/-- `2 α(G) + 1 ≤ L(G) + b(G)` for every connected graph on at least two vertices.

Proof: let `A` be a maximum independent set, `B = V \ A`, `I` a maximum independent subset of `B`.
`b ≥ |A| + |I|`. `I` dominates `B`, so the connecting lemma gives a connected `D ⊇ B` with
`|D| ≤ |B| + |I| − 1`; `D ⊇ B` is dominating, so `L ≥ n − |D| ≥ |A| − |I| + 1`. -/
theorem two_mul_indepNum_add_one_le (hG : G.Connected) (h2 : 2 ≤ Fintype.card V) :
    2 * G.indepNum + 1 ≤ leafNumber G + bipartiteNumber G := by
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.1 h2
  obtain ⟨A, hA, hAcard⟩ := exists_isIndepSet_card_eq_indepNum (G := G)
  obtain ⟨I, hIB, hI, hImax⟩ := exists_isIndepSet_subset_max (G := G) (univ \ A)
  have hmemB : ∀ v, v ∈ univ \ A ↔ v ∉ A := fun v => by simp
  -- `B` is nonempty
  obtain ⟨v₀⟩ := (inferInstance : Nonempty V)
  have hB : ∃ v, v ∉ A := by
    by_cases hv₀ : v₀ ∈ A
    · obtain ⟨w, hw, -⟩ := exists_adj_not_mem_of_isIndepSet hG h2 hA hv₀
      exact ⟨w, hw⟩
    · exact ⟨v₀, hv₀⟩
  obtain ⟨b₀, hb₀⟩ := hB
  -- every vertex of `B` is joined inside `B` to a vertex of `I`
  have hreach : ∀ v ∈ univ \ A, ∃ j ∈ I, ReachIn G (univ \ A) j v := by
    intro v hv
    by_cases hvI : v ∈ I
    · exact ⟨v, hvI, ReachIn.refl hv⟩
    · obtain ⟨w, hwI, hvw⟩ := exists_adj_of_isIndepSet_subset_max hIB hI hImax hv hvI
      exact ⟨w, hwI, ReachIn.of_adj (hIB hwI) hv hvw.symm⟩
  have hIne : I.Nonempty := by
    obtain ⟨j, hj, -⟩ := hreach b₀ ((hmemB b₀).2 hb₀)
    exact ⟨j, hj⟩
  have hcompl : ∀ x y, x ∉ univ \ A → y ∉ univ \ A → ¬ G.Adj x y := by
    intro x y hx hy hxy
    rw [hmemB, not_not] at hx hy
    exact hA hx hy hxy.ne hxy
  obtain ⟨D, hBD, hDconn, hDcard⟩ := exists_connected_superset hG hcompl hIB hIne hreach
  have hdom : ∀ v, v ∉ D → ∃ w ∈ D, G.Adj v w := by
    intro v hv
    have hvA : v ∈ A := by
      by_contra h
      exact hv (hBD ((hmemB v).2 h))
    obtain ⟨w, hw, hvw⟩ := exists_adj_not_mem_of_isIndepSet hG h2 hA hvA
    exact ⟨w, hBD ((hmemB w).2 hw), hvw⟩
  have hL := card_le_leafNumber_add_card hDconn hdom
  have hb : A.card + I.card ≤ bipartiteNumber G :=
    card_add_card_le_bipartiteNumber hA hI
      (disjoint_left.2 fun x hxA hxI => (hmemB x).1 (hIB hxI) hxA)
  have hn : Fintype.card V = A.card + (univ \ A).card := by
    rw [card_univ_sdiff]
    have := card_le_univ A
    omega
  omega

/-- The conjecture holds for graphs with `σ(G) ≤ 1`. -/
theorem conjecture177_of_secondSmallestDegree_le_one [DecidableRel G.Adj] (hG : G.Connected)
    (h2 : 2 ≤ Fintype.card V) (hσ : secondSmallestDegree G ≤ 1) :
    2 * G.indepNum + secondSmallestDegree G ≤ leafNumber G + bipartiteNumber G := by
  have := two_mul_indepNum_add_one_le hG h2
  omega

end WOWII177
