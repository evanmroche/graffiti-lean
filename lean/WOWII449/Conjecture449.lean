import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Data.Sym.Sym2
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Order.Lattice.Nat

/-!
# Written on the Wall II, Conjecture 449 is true

Graffiti.pc Conjecture 449 (E. DeLaViña, *Written on the Wall II*, January 2012; stated as an open
conjecture, Conjecture 3.2, in E. DeLaViña and R. Pepper, *Graffiti.pc on the k-independence number of
a graph*, Congressus Numerantium, zbMATH 1278.05170):

> Let G be a connected graph on n > 3 vertices. Then
> α₂(G) ≤ |V \ H₃| + CEILING[(|E(G[H₃])| − 1)/2],
> where H₃ is the set of vertices of degree at least 3.

Here α₂(G) is the 2-independence number (WOWII definition 118 with k = 2): the largest order of a
vertex set that induces a subgraph of maximum degree at most 1.

We prove the statement for every finite simple graph (connectivity and `n > 3` are not needed).

Proof. Let `S` be 2-independent, `H = H₃`, `L = V \ H`. A vertex `h ∈ S ∩ H` has at least 3
neighbours and at most one of them in `S`, so it has at least 2 neighbours outside `S`. Those lie in
`L \ S` or in `H \ S`. Each vertex of `L \ S` has degree at most 2, so it is counted at most twice.
Each adjacent pair `(h, x)` with `h ∈ S ∩ H`, `x ∈ H \ S` is a distinct edge of `G[H]`.
Hence `2 |S ∩ H| ≤ 2 |L \ S| + |E(G[H])|`, so `|S ∩ H| ≤ |L \ S| + ⌊|E(G[H])| / 2⌋`, and
`|S| = |S ∩ L| + |S ∩ H| ≤ |L| + ⌊|E(G[H])| / 2⌋ = |L| + ⌈(|E(G[H])| − 1) / 2⌉`.
-/

open Finset SimpleGraph

namespace WOWII449

set_option linter.unusedSectionVars false

section Defs

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- WOWII definition 118 with `k = 2`: `S` induces a subgraph of maximum degree at most 1. -/
def IsTwoIndependent (S : Finset V) : Prop :=
  ∀ v ∈ S, (S.filter (G.Adj v)).card ≤ 1

instance (S : Finset V) : Decidable (IsTwoIndependent G S) := by
  unfold IsTwoIndependent; infer_instance

/-- The 2-independence number `α₂(G)`: the largest order of a 2-independent set. -/
noncomputable def twoIndependenceNumber : ℕ :=
  sSup {k : ℕ | ∃ S : Finset V, IsTwoIndependent G S ∧ S.card = k}

/-- `H₃`: the vertices of degree at least 3. -/
def highDeg : Finset V := univ.filter (fun v => 3 ≤ G.degree v)

/-- `E(G[A])`: the edges of the subgraph induced by `A`, i.e. the unordered pairs of `A` that are
edges of `G`. -/
def edgesWithin (A : Finset V) : Finset (Sym2 V) := A.sym2.filter (· ∈ G.edgeSet)

end Defs

/-- WOWII Conjecture 449, stated for every finite connected graph on more than three vertices. -/
def Conjecture449 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.Connected → 3 < Fintype.card V →
      (twoIndependenceNumber G : ℤ) ≤
        ((univ \ highDeg G).card : ℤ) + ⌈(((edgesWithin G (highDeg G)).card : ℝ) - 1) / 2⌉

section Proof

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- `⌈(e - 1)/2⌉ = ⌊e/2⌋` for natural `e`. -/
lemma ceil_sub_one_div_two (e : ℕ) : ⌈((e : ℝ) - 1) / 2⌉ = ((e / 2 : ℕ) : ℤ) := by
  rw [Int.ceil_eq_iff]
  rcases Nat.even_or_odd' e with ⟨q, rfl | rfl⟩
  · have h : 2 * q / 2 = q := by omega
    rw [h]; push_cast; constructor <;> linarith
  · have h : (2 * q + 1) / 2 = q := by omega
    rw [h]; push_cast; constructor <;> linarith

/-- Every vertex `h` of degree at least 3 in a 2-independent set `S` has at least two neighbours
outside `S`. -/
lemma two_le_card_nbrs_outside {S : Finset V} (hS : IsTwoIndependent G S) {h : V} (hh : h ∈ S)
    (hdeg : 3 ≤ G.degree h) : 2 ≤ ((G.neighborFinset h).filter (· ∉ S)).card := by
  have hin : ((G.neighborFinset h).filter (· ∈ S)).card ≤ 1 := by
    have : (G.neighborFinset h).filter (· ∈ S) = S.filter (G.Adj h) := by
      ext x; simp [mem_neighborFinset, and_comm]
    rw [this]; exact hS h hh
  have hsplit := Finset.card_filter_add_card_filter_not (s := G.neighborFinset h) (p := (· ∈ S))
  rw [card_neighborFinset_eq_degree] at hsplit
  omega

/-- Double counting between `A` and `B`: the number of adjacent pairs `(a, b) ∈ A × B` counted from
either side. -/
lemma sum_card_nbrs_comm (A B : Finset V) :
    ∑ a ∈ A, (B.filter (G.Adj a)).card = ∑ b ∈ B, (A.filter (G.Adj b)).card := by
  have := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := A) (t := B) (r := G.Adj)
  simp only [Finset.bipartiteAbove, Finset.bipartiteBelow] at this
  rw [this]
  refine Finset.sum_congr rfl fun b _ => ?_
  congr 1; ext a; simp [G.adj_comm]

/-- Pairs `(h, x)` with `h ∈ A`, `x ∈ B`, `A ⊆ H`, `B ⊆ H`, `A ∩ B = ∅`, `h ~ x` inject into the
edges of `G[H]`. -/
lemma sum_card_nbrs_le_edgesWithin {A B H : Finset V} (hA : A ⊆ H) (hB : B ⊆ H)
    (hAB : Disjoint A B) :
    ∑ a ∈ A, (B.filter (G.Adj a)).card ≤ (edgesWithin G H).card := by
  rw [← Finset.card_sigma]
  refine Finset.card_le_card_of_injOn (fun p => s(p.1, p.2)) ?_ ?_
  · intro p hp
    simp only [Finset.coe_sigma, Set.mem_sigma_iff, Finset.mem_coe, Finset.mem_filter] at hp
    simp only [Finset.mem_coe, edgesWithin, Finset.mem_filter, Finset.mk_mem_sym2_iff,
      SimpleGraph.mem_edgeSet]
    exact ⟨⟨hA hp.1, hB hp.2.1⟩, hp.2.2⟩
  · intro p hp q hq hpq
    simp only [Finset.coe_sigma, Set.mem_sigma_iff, Finset.mem_coe, Finset.mem_filter] at hp hq
    simp only [Sym2.eq_iff] at hpq
    rcases hpq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Sigma.ext h1 (heq_of_eq h2)
    · exfalso
      have : p.1 ∈ B := h1 ▸ hq.2.1
      exact Finset.disjoint_left.mp hAB hp.1 this

/-- The key inequality: `|S| ≤ |V \ H₃| + ⌊|E(G[H₃])| / 2⌋` for every 2-independent set `S`. -/
theorem card_le_of_isTwoIndependent {S : Finset V} (hS : IsTwoIndependent G S) :
    S.card ≤ (univ \ highDeg G).card + (edgesWithin G (highDeg G)).card / 2 := by
  set H := highDeg G with hHdef
  set L := univ \ H with hLdef
  set A := S.filter (· ∈ H) with hAdef
  set B₁ := L.filter (· ∉ S) with hB₁def
  set B₂ := H.filter (· ∉ S) with hB₂def
  set e := (edgesWithin G H).card with hedef
  -- each `h ∈ A` has at least two neighbours in `B₁ ∪ B₂`
  have hlow : ∀ h ∈ A, 2 ≤ (B₁.filter (G.Adj h)).card + (B₂.filter (G.Adj h)).card := by
    intro h hA
    rw [hAdef, Finset.mem_filter] at hA
    have hdeg : 3 ≤ G.degree h := by
      have := hA.2; rw [hHdef, highDeg, Finset.mem_filter] at this; exact this.2
    have h2 := two_le_card_nbrs_outside hS hA.1 hdeg
    have hsub : (G.neighborFinset h).filter (· ∉ S) ⊆
        B₁.filter (G.Adj h) ∪ B₂.filter (G.Adj h) := by
      intro x hx
      simp only [Finset.mem_filter, mem_neighborFinset] at hx
      by_cases hxH : x ∈ H
      · exact Finset.mem_union_right _ (by simp [hB₂def, hxH, hx.2, hx.1])
      · exact Finset.mem_union_left _ (by simp [hB₁def, hLdef, hxH, hx.2, hx.1])
    exact h2.trans ((Finset.card_le_card hsub).trans (Finset.card_union_le _ _))
  -- vertices of `B₁` have degree at most 2
  have hB₁ : ∑ b ∈ B₁, (A.filter (G.Adj b)).card ≤ 2 * B₁.card := by
    rw [mul_comm, ← smul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun b hb => ?_
    have hbL : b ∉ H := by
      rw [hB₁def, Finset.mem_filter, hLdef, Finset.mem_sdiff] at hb; exact hb.1.2
    have hdeg : G.degree b ≤ 2 := by
      by_contra hc; apply hbL; rw [hHdef, highDeg, Finset.mem_filter]; exact ⟨mem_univ _, by omega⟩
    calc (A.filter (G.Adj b)).card ≤ (G.neighborFinset b).card := by
          apply Finset.card_le_card; intro x hx
          rw [Finset.mem_filter] at hx; exact (mem_neighborFinset _ _ _).mpr hx.2
      _ = G.degree b := card_neighborFinset_eq_degree _ _
      _ ≤ 2 := hdeg
  -- pairs into `B₂` are distinct edges of `G[H]`
  have hB₂ : ∑ a ∈ A, (B₂.filter (G.Adj a)).card ≤ e := by
    apply sum_card_nbrs_le_edgesWithin
    · intro x hx; rw [hAdef, Finset.mem_filter] at hx; exact hx.2
    · intro x hx; rw [hB₂def, Finset.mem_filter] at hx; exact hx.1
    · rw [Finset.disjoint_left]; intro x hxA hxB
      rw [hAdef, Finset.mem_filter] at hxA; rw [hB₂def, Finset.mem_filter] at hxB
      exact hxB.2 hxA.1
  have hsum : 2 * A.card ≤ 2 * B₁.card + e := by
    have h1 : 2 * A.card ≤ ∑ a ∈ A, ((B₁.filter (G.Adj a)).card + (B₂.filter (G.Adj a)).card) := by
      rw [mul_comm, ← smul_eq_mul, ← Finset.sum_const]; exact Finset.sum_le_sum hlow
    rw [Finset.sum_add_distrib, sum_card_nbrs_comm A B₁] at h1
    omega
  -- `|S| = |S ∩ L| + |A|` and `|S ∩ L| + |B₁| = |L|`
  have hS1 : S.card = (S.filter (· ∉ H)).card + A.card := by
    rw [add_comm, hAdef]; exact (Finset.card_filter_add_card_filter_not (s := S) (p := (· ∈ H))).symm
  have hS2 : (S.filter (· ∉ H)).card + B₁.card = L.card := by
    have e1 : S.filter (· ∉ H) = L.filter (· ∈ S) := by
      ext x; simp [hLdef, and_comm]
    rw [e1, hB₁def]; exact Finset.card_filter_add_card_filter_not (s := L) (p := (· ∈ S))
  omega

/-- The bound holds for every finite simple graph. -/
theorem twoIndependenceNumber_le :
    (twoIndependenceNumber G : ℤ) ≤
      ((univ \ highDeg G).card : ℤ) + ⌈(((edgesWithin G (highDeg G)).card : ℝ) - 1) / 2⌉ := by
  rw [ceil_sub_one_div_two]
  have : twoIndependenceNumber G ≤
      (univ \ highDeg G).card + (edgesWithin G (highDeg G)).card / 2 := by
    have hne : ({k : ℕ | ∃ S : Finset V, IsTwoIndependent G S ∧ S.card = k}).Nonempty :=
      ⟨0, ∅, fun v hv => by simp at hv, by simp⟩
    refine csSup_le hne ?_
    rintro k ⟨S, hS, rfl⟩
    exact card_le_of_isTwoIndependent hS
  exact_mod_cast this

end Proof

/-- **WOWII Conjecture 449 is true.** -/
theorem conjecture449 : Conjecture449 := by
  intro V _ _ G _ _ _
  exact twoIndependenceNumber_le

/-! ## Sanity check: the bound is attained by the star `K_{1,3}` -/

/-- The star `K_{1,3}` with centre `0`. -/
def K13 : SimpleGraph (Fin 4) where
  Adj a b := (a = 0 ∧ b ≠ 0) ∨ (b = 0 ∧ a ≠ 0)
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨by decide⟩

instance : DecidableRel K13.Adj := fun a b =>
  inferInstanceAs (Decidable ((a = 0 ∧ b ≠ 0) ∨ (b = 0 ∧ a ≠ 0)))

/-- For `K_{1,3}`: `|V \ H₃| = 3` and `G[H₃]` has no edge, so the right-hand side is `3`. -/
lemma K13_rhs : (univ \ highDeg K13).card = 3 ∧ (edgesWithin K13 (highDeg K13)).card = 0 := by
  decide

/-- The three leaves form a 2-independent set, so `α₂(K_{1,3}) = 3` equals the bound. -/
theorem K13_tight : twoIndependenceNumber K13 = 3 := by
  apply le_antisymm
  · have h := twoIndependenceNumber_le (G := K13)
    rw [ceil_sub_one_div_two, K13_rhs.1, K13_rhs.2] at h
    exact_mod_cast h
  · have hb : BddAbove {k : ℕ | ∃ S : Finset (Fin 4), IsTwoIndependent K13 S ∧ S.card = k} :=
      ⟨Fintype.card (Fin 4), fun k ⟨S, _, hk⟩ => hk ▸ S.card_le_univ⟩
    exact le_csSup hb ⟨{1, 2, 3}, by decide, by decide⟩

/-! ## The printed variant with a floor is false

The published statement (DeLaViña–Pepper, Conjecture 3.2) is typeset with floor brackets,
`α₂(G) ≤ |V \ H₃| + ⌊(|E(G[H₃])| − 1)/2⌋`. Read literally, it fails for `K_{1,3}`; the register's
`CEILING` is the intended statement, proved above. -/

/-- The literal printed variant with `⌊·⌋` in place of `⌈·⌉`. -/
def Conjecture449Floor : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.Connected → 3 < Fintype.card V →
      (twoIndependenceNumber G : ℤ) ≤
        ((univ \ highDeg G).card : ℤ) + ⌊(((edgesWithin G (highDeg G)).card : ℝ) - 1) / 2⌋

lemma K13_connected : K13.Connected := by
  have hr : ∀ v : Fin 4, K13.Reachable v 0 := by
    intro v
    by_cases hv : v = 0
    · subst hv; exact Reachable.refl _
    · exact (show K13.Adj v 0 from Or.inr ⟨rfl, hv⟩).reachable
  exact ⟨fun u v => (hr u).trans (hr v).symm⟩

/-- The printed floor variant is refuted by `K_{1,3}`: `α₂ = 3 > 3 + ⌊−1/2⌋ = 2`. -/
theorem not_conjecture449Floor : ¬ Conjecture449Floor := by
  intro h
  have h1 := h (Fin 4) K13 K13_connected (by decide)
  rw [K13_tight, K13_rhs.1, K13_rhs.2] at h1
  have hf : ⌊(((0 : ℕ) : ℝ) - 1) / 2⌋ = -1 := by
    rw [Int.floor_eq_iff]; norm_num
  rw [hf] at h1
  norm_num at h1

end WOWII449

#print axioms WOWII449.conjecture449
#print axioms WOWII449.K13_tight
#print axioms WOWII449.not_conjecture449Floor
