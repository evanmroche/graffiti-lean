import WOWII177.Connect

/-!
# WOWII Conjecture 177: the choice of `a₀` (Lemma 6 of `proof_177.md`)

Let `A` be an independent set with `|A| ≥ 2` and `w ∈ A`. For `a ∈ A \ {w}` let `K(a)` be the
vertex set of the component of `G − N[a]` containing `w`. Choose `a₀ ∈ A \ {w}` with `|K(a₀)|`
maximum and put `K = K(a₀)`. Then `K` avoids `N[a₀]`, contains `w`, is connected, every neighbour
of `K` lies in `K ∪ N(a₀)`, and (**key claim**) every vertex `a ∈ A` outside `K ∪ {a₀}` is adjacent
to every neighbour `u` of `a₀` that has a neighbour in `K`.

## Contents

* `ReachIn.of_forall_mem`: a walk inside `S` from `x` stays inside any `T` that contains every
  vertex joined to `x` inside `S`.
* `avoidSet G a`: the vertex set `V \ N[a]` of `G − N[a]`, and `avoidComp G a w`: the vertex set
  of the component of `G − N[a]` containing `w` (empty if `w ∈ N[a]`).
* `exists_key_vertex`: Lemma 6.
-/

open Finset SimpleGraph

namespace WOWII177

set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

/-- If every vertex joined to `x` inside `S` lies in `T`, then every walk inside `S` starting at
`x` is a walk inside `T`. -/
theorem ReachIn.of_forall_mem {S T : Finset V} {x y : V}
    (hT : ∀ v, ReachIn G S x v → v ∈ T) (h : ReachIn G S x y) : ReachIn G T x y := by
  obtain ⟨hx, hy, ⟨p⟩⟩ := h
  suffices H : ∀ (u v : (S : Set V)) (_ : (G.induce (S : Set V)).Walk u v),
      ReachIn G S x u → ReachIn G T u v from H _ _ p (ReachIn.refl hx)
  intro u v q
  induction q with
  | nil => exact fun hu => ReachIn.refl (hT _ hu)
  | @cons a b c hab _ ih =>
    intro ha
    have hb : ReachIn G S x b := ha.trans (ReachIn.of_adj a.2 b.2 hab)
    exact (ReachIn.of_adj (hT _ ha) (hT _ hb) hab).trans (ih hb)

open Classical in
/-- The vertex set `V \ N[a]` of `G − N[a]`. -/
noncomputable def avoidSet (G : SimpleGraph V) (a : V) : Finset V :=
  univ.filter fun v => v ≠ a ∧ ¬ G.Adj a v

theorem mem_avoidSet {a v : V} : v ∈ avoidSet G a ↔ v ≠ a ∧ ¬ G.Adj a v := by
  simp [avoidSet]

open Classical in
/-- The vertex set of the component of `G − N[a]` containing `w` (empty if `w ∈ N[a]`). -/
noncomputable def avoidComp (G : SimpleGraph V) (a w : V) : Finset V :=
  univ.filter fun v => ReachIn G (avoidSet G a) w v

theorem mem_avoidComp {a w v : V} : v ∈ avoidComp G a w ↔ ReachIn G (avoidSet G a) w v := by
  simp [avoidComp]

/-- **Lemma 6** (choice of `a₀` and the key claim). -/
theorem exists_key_vertex {A : Finset V} (hA : G.IsIndepSet (A : Set V)) {w : V} (hw : w ∈ A)
    (hA2 : 2 ≤ A.card) :
    ∃ a₀ ∈ A, a₀ ≠ w ∧ ∃ K : Finset V,
      w ∈ K ∧
      (∀ v ∈ K, v ≠ a₀ ∧ ¬ G.Adj a₀ v) ∧
      (∀ v ∈ K, ∀ u, G.Adj v u → u ∈ K ∨ G.Adj a₀ u) ∧
      (∀ v ∈ K, ReachIn G K w v) ∧
      (∀ a ∈ A, a ∉ K → a ≠ a₀ → ∀ u, G.Adj a₀ u → (∃ v ∈ K, G.Adj u v) → G.Adj a u) := by
  have hind : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → ¬ G.Adj x y := fun x hx y hy hxy => hA hx hy hxy
  have hne : (A.erase w).Nonempty := by
    rw [← card_pos, card_erase_of_mem hw]
    omega
  obtain ⟨a₀, ha₀, hmax⟩ := exists_max_image (A.erase w) (fun a => (avoidComp G a w).card) hne
  obtain ⟨ha₀w, ha₀A⟩ := mem_erase.1 ha₀
  set K := avoidComp G a₀ w with hKdef
  have hwS : w ∈ avoidSet G a₀ := mem_avoidSet.2 ⟨ha₀w.symm, hind a₀ ha₀A w hw ha₀w⟩
  have hwK : w ∈ K := mem_avoidComp.2 (ReachIn.refl hwS)
  have hKS : ∀ v ∈ K, v ≠ a₀ ∧ ¬ G.Adj a₀ v := fun v hv =>
    mem_avoidSet.1 (mem_avoidComp.1 hv).right_mem
  have hclosed : ∀ v ∈ K, ∀ u, G.Adj v u → u ∈ K ∨ G.Adj a₀ u := by
    intro v hv u hvu
    by_cases hu : G.Adj a₀ u
    · exact Or.inr hu
    · left
      have hua₀ : u ≠ a₀ := by
        rintro rfl
        exact (hKS v hv).2 hvu.symm
      have huS : u ∈ avoidSet G a₀ := mem_avoidSet.2 ⟨hua₀, hu⟩
      exact mem_avoidComp.2 ((mem_avoidComp.1 hv).trans
        (ReachIn.of_adj (mem_avoidComp.1 hv).right_mem huS hvu))
  have hconn : ∀ v ∈ K, ReachIn G K w v := fun v hv =>
    ReachIn.of_forall_mem (fun x hx => mem_avoidComp.2 hx) (mem_avoidComp.1 hv)
  refine ⟨a₀, ha₀A, ha₀w, K, hwK, hKS, hclosed, hconn, ?_⟩
  rintro a haA haK haa₀ u ha₀u ⟨v₀, hv₀K, huv₀⟩
  by_contra hau
  have haw : a ≠ w := by
    rintro rfl
    exact haK hwK
  have ha₀a : ¬ G.Adj a₀ a := hind a₀ ha₀A a haA haa₀.symm
  -- `K ⊆ V \ N[a]`
  have hKa : ∀ x ∈ K, x ∈ avoidSet G a := by
    intro x hx
    refine mem_avoidSet.2 ⟨fun h => haK (h ▸ hx), fun hax => ?_⟩
    rcases hclosed x hx a hax.symm with h | h
    · exact haK h
    · exact ha₀a h
  have hKsub : ∀ x ∈ K, x ∈ avoidComp G a w := fun x hx =>
    mem_avoidComp.2 ((hconn x hx).mono fun y hy => hKa y hy)
  have huS : u ∈ avoidSet G a := by
    refine mem_avoidSet.2 ⟨?_, hau⟩
    rintro rfl
    exact ha₀a ha₀u
  have hwu : ReachIn G (avoidSet G a) w u :=
    (mem_avoidComp.1 (hKsub v₀ hv₀K)).trans (ReachIn.of_adj (hKa v₀ hv₀K) huS huv₀.symm)
  have ha₀S : a₀ ∈ avoidSet G a := mem_avoidSet.2 ⟨haa₀.symm, hind a haA a₀ ha₀A haa₀⟩
  have hwa₀ : ReachIn G (avoidSet G a) w a₀ :=
    hwu.trans (ReachIn.of_adj huS ha₀S ha₀u.symm)
  have hsub : insert u (insert a₀ K) ⊆ avoidComp G a w := by
    intro x hx
    rcases mem_insert.1 hx with rfl | hx
    · exact mem_avoidComp.2 hwu
    rcases mem_insert.1 hx with rfl | hx
    · exact mem_avoidComp.2 hwa₀
    · exact hKsub x hx
  have ha₀K : a₀ ∉ K := fun h => (hKS a₀ h).1 rfl
  have huK : u ∉ insert a₀ K := by
    rw [mem_insert, not_or]
    exact ⟨ha₀u.ne.symm, fun h => (hKS u h).2 ha₀u⟩
  have hcard := card_le_card hsub
  rw [card_insert_of_notMem huK, card_insert_of_notMem ha₀K] at hcard
  have := hmax a (mem_erase.2 ⟨haw, haA⟩)
  omega

end WOWII177
