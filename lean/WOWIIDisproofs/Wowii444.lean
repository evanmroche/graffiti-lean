import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Order.Lattice.Nat
import Mathlib.Data.Fintype.Powerset

/-!
# Written on the Wall II, Conjecture 444 is false

Live register entry (UHD, updated 2 Dec 2026; status `open`, no pending review), Jan. 2012:

> Let G be a connected graph on n > 3 vertices. Then α₂(G) ≤ n − FLOOR[dd(K₄(v))/2], where
> dd(K₄(v)) is the number of distinct values that appear in the sequence of the number of K₄
> incident to a vertex.

def 118: a set S is 2-independent if the subgraph induced by S has maximum degree at most 1;
α₂(G) is the order of a largest 2-independent set.

Counterexample (found by computer search; no counterexample exists on ≤ 10 vertices):
the graph on 11 vertices below.  K₄(v) = (0,1,1,4,7,5,10,12,9,13,2), so dd = 10 and the bound is
11 − 5 = 6, but {0,1,2,3,4,5,10} is 2-independent, so α₂ ≥ 7.
-/

open Finset SimpleGraph

namespace Wowii444

section Defs
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- def 118 with k = 2: every vertex of `S` has at most one neighbour in `S`. -/
def IsTwoIndependent (S : Finset V) : Prop := ∀ v ∈ S, (S.filter (fun w => G.Adj v w)).card ≤ 1

instance (S : Finset V) : Decidable (IsTwoIndependent G S) := by
  unfold IsTwoIndependent; infer_instance

/-- α₂(G): the largest cardinality of a 2-independent set. -/
noncomputable def twoIndependenceNumber : ℕ :=
  sSup {k : ℕ | ∃ S : Finset V, IsTwoIndependent G S ∧ S.card = k}

/-- K₄(v): the number of K₄ subgraphs (4-cliques) containing `v`. -/
def k4Count (v : V) : ℕ :=
  ((univ : Finset V).powersetCard 4 |>.filter
    (fun s => v ∈ s ∧ ∀ a ∈ s, ∀ b ∈ s, a ≠ b → G.Adj a b)).card

/-- dd(K₄(v)): the number of distinct values of `K₄(v)`. -/
def ddK4 : ℕ := (univ.image (k4Count G)).card

end Defs

/-- WOWII 444 for every finite connected graph on more than three vertices.
`ddK4 G / 2` is natural-number division, i.e. `FLOOR[dd/2]`; since `ddK4 G ≤ n` the truncated
subtraction is the real subtraction. -/
def Conjecture444 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    3 < Fintype.card V → G.Connected →
      twoIndependenceNumber G ≤ Fintype.card V - ddK4 G / 2

/-! ## The counterexample (graph6 `J?C_y}n^yB_`) -/

/-- Edge list. -/
def edges : List (ℕ × ℕ) :=
  [(0, 8), (1, 7), (1, 9), (1, 10), (2, 5), (2, 8), (2, 9), (3, 4), (3, 6), (3, 7), (3, 9),
   (4, 6), (4, 7), (4, 8), (4, 9), (5, 6), (5, 7), (5, 8), (5, 9), (6, 7), (6, 8), (6, 9),
   (7, 8), (7, 9), (7, 10), (8, 9), (8, 10), (9, 10)]

/-- The counterexample graph on `Fin 11`. -/
def G11 : SimpleGraph (Fin 11) where
  Adj a b := (a.val, b.val) ∈ edges ∨ (b.val, a.val) ∈ edges
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨by decide⟩

instance : DecidableRel G11.Adj := fun a b =>
  inferInstanceAs (Decidable ((a.val, b.val) ∈ edges ∨ (b.val, a.val) ∈ edges))

lemma G11_connected : G11.Connected := by
  have key : ∀ v : Fin 11, v = 9 ∨ G11.Adj v 9 ∨ G11.Adj v 8 := by decide
  have h89 : G11.Adj 8 9 := by decide
  have hr : ∀ v : Fin 11, G11.Reachable v 9 := by
    intro v
    rcases key v with h | h | h
    · subst h; exact Reachable.refl _
    · exact h.reachable
    · exact h.reachable.trans h89.reachable
  exact ⟨fun u v => (hr u).trans (hr v).symm⟩

lemma G11_ddK4 : ddK4 G11 = 10 := by decide

lemma G11_witness : IsTwoIndependent G11 {0, 1, 2, 3, 4, 5, 10} := by decide

lemma G11_alpha2_ge : 7 ≤ twoIndependenceNumber G11 := by
  unfold twoIndependenceNumber
  apply le_csSup
  · refine ⟨Fintype.card (Fin 11), ?_⟩
    rintro k ⟨S, -, rfl⟩
    exact S.card_le_univ
  · exact ⟨_, G11_witness, by decide⟩

theorem not_conjecture444 : ¬ Conjecture444 := by
  intro h
  have h1 := h (Fin 11) G11 (by decide) G11_connected
  rw [G11_ddK4, Fintype.card_fin] at h1
  have h2 := G11_alpha2_ge
  omega

end Wowii444

#print axioms Wowii444.not_conjecture444
