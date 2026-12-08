import WOWII177.Connect

/-!
# WOWII Conjecture 177: connecting inside an ambient set (Lemma 5 of `proof_177.md`)

Relative versions of `exists_gap_vertex` and `exists_connected_superset` (which are the special
case `U = univ`): all walks and all added vertices stay inside a fixed ambient set `U` (in the
application `U = V \ X`, where `G − X` is connected).

* `exists_gap_vertex_of_subset`: if any two vertices of `U` are joined inside `U`, `D ⊆ U`,
  `U \ D` is independent, and `C ⊆ D` has no edge to `D \ C`, with `C` and `D \ C` nonempty, then
  some `a ∈ U \ D` is adjacent to `C` and to `D \ C`.
* `exists_connected_superset_of_subset`: under the same hypotheses on `U` and `D`, if `J ⊆ D` is
  nonempty and every vertex of `D` is joined inside `D` to a vertex of `J`, then there is a
  connected `D'` with `D ⊆ D' ⊆ U` and `|D'| + 1 ≤ |D| + |J|`.
-/

open Finset SimpleGraph

namespace WOWII177

set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

/-- **Gap lemma inside `U`.** Suppose any two vertices of `U` are joined by a walk inside `U`,
`D ⊆ U`, and `U \ D` is independent. If `C ⊆ D` has no `G`-edge to `D \ C`, `C` is nonempty and
`D \ C` is nonempty, then some vertex `a ∈ U \ D` is adjacent to a vertex of `C` and to a vertex
of `D \ C`. -/
theorem exists_gap_vertex_of_subset {U D C : Finset V}
    (hU : ∀ x ∈ U, ∀ y ∈ U, ReachIn G U x y) (hDU : D ⊆ U)
    (hclosed : ∀ c ∈ C, ∀ d ∈ D, d ∉ C → ¬ G.Adj c d)
    (hcompl : ∀ x ∈ U, ∀ y ∈ U, x ∉ D → y ∉ D → ¬ G.Adj x y) (hCD : C ⊆ D)
    {c₀ d₀ : V} (hc₀ : c₀ ∈ C) (hd₀ : d₀ ∈ D) (hd₀C : d₀ ∉ C) :
    ∃ a ∈ U, a ∉ D ∧ ∃ c ∈ C, ∃ d ∈ D, d ∉ C ∧ G.Adj a c ∧ G.Adj a d := by
  obtain ⟨hc₀U, hd₀U, p⟩ := hU c₀ (hDU (hCD hc₀)) d₀ (hDU hd₀)
  obtain ⟨p⟩ := p
  let X : Set (U : Set V) := {v | v.1 ∈ C ∨ (v.1 ∉ D ∧ ∃ c ∈ C, G.Adj v.1 c)}
  have hc₀X : (⟨c₀, hc₀U⟩ : (U : Set V)) ∈ X := Or.inl hc₀
  have hd₀X : (⟨d₀, hd₀U⟩ : (U : Set V)) ∉ X := by
    rintro (h | ⟨h, -⟩)
    · exact hd₀C h
    · exact h hd₀
  obtain ⟨dt, -, hu, hw⟩ := p.exists_boundary_dart X hc₀X hd₀X
  have hadj : G.Adj dt.fst.1 dt.snd.1 := dt.adj
  have hw1 : dt.snd.1 ∉ C := fun h => hw (Or.inl h)
  have hw2 : ¬ (dt.snd.1 ∉ D ∧ ∃ c ∈ C, G.Adj dt.snd.1 c) := fun h => hw (Or.inr h)
  rcases hu with hu | ⟨huD, c, hc, huc⟩
  · by_cases hwD : dt.snd.1 ∈ D
    · exact absurd hadj (hclosed _ hu _ hwD hw1)
    · exact absurd ⟨hwD, dt.fst.1, hu, hadj.symm⟩ hw2
  · by_cases hwD : dt.snd.1 ∈ D
    · exact ⟨dt.fst.1, dt.fst.2, huD, c, hc, dt.snd.1, hwD, hw1, huc, hadj⟩
    · exact absurd hadj (hcompl _ dt.fst.2 _ dt.snd.2 huD hwD)

/-- **Lemma 5 (connecting lemma inside `U`).** Suppose any two vertices of `U` are joined by a
walk inside `U`, `D ⊆ U`, and `U \ D` is independent. Let `J ⊆ D` be nonempty such that every
vertex of `D` is joined inside `D` to a vertex of `J`. Then there is `D'` with `D ⊆ D' ⊆ U`,
`G[D']` connected and `|D'| + 1 ≤ |D| + |J|` (one vertex of `U \ D` is added per merge of two
components of `G[D]`). -/
theorem exists_connected_superset_of_subset {U D J : Finset V}
    (hU : ∀ x ∈ U, ∀ y ∈ U, ReachIn G U x y) (hDU : D ⊆ U)
    (hcompl : ∀ x ∈ U, ∀ y ∈ U, x ∉ D → y ∉ D → ¬ G.Adj x y) (hJD : J ⊆ D) (hJne : J.Nonempty)
    (hreach : ∀ v ∈ D, ∃ j ∈ J, ReachIn G D j v) :
    ∃ D' : Finset V, D ⊆ D' ∧ D' ⊆ U ∧ (G.induce (D' : Set V)).Connected ∧
      D'.card + 1 ≤ D.card + J.card := by
  induction hk : J.card using Nat.strong_induction_on generalizing D J with
  | _ k ih =>
  by_cases hall : ∀ j₁ ∈ J, ∀ j₂ ∈ J, ReachIn G D j₁ j₂
  · refine ⟨D, Subset.refl _, hDU, ?_, ?_⟩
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
    obtain ⟨a, haU, haD, c, hc, d, hd, hdC, hac, had⟩ :=
      exists_gap_vertex_of_subset hU hDU hclosed hcompl hCD hj₁C (hJD hj₂) hj₂C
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
    obtain ⟨D'', hD'D'', hD''U, hconn, hcard⟩ := ih (J.erase j₁).card (by omega)
      (D := insert a D) (J := J.erase j₁) (insert_subset haU hDU)
      (fun x hx y hy hxD hyD =>
        hcompl x hx y hy (fun h => hxD (hDD' h)) (fun h => hyD (hDD' h)))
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
    refine ⟨D'', hDD'.trans hD'D'', hD''U, hconn, ?_⟩
    have : (insert a D).card = D.card + 1 := card_insert_of_notMem haD
    omega

end WOWII177
