import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Order.Lattice.Nat
import Mathlib.Data.Fintype.Powerset

/-!
# Written on the Wall II, Conjecture 425d is false (under both readings of |T_min(G)|)

Live register (open, no pending review), Jan. 2012:
> Let G be a connected graph on n > 3 vertices and P the set of pendants of G and K₄(v) is the number
> of K₄ subgraphs incident to v. Then i(G) ≤ |T_min(G)| + sum of K₄(v) + γ(G[V − N(P)]).

def 7 (independent domination number i), def 51 (T(v) = number of triangles at v, T_min its minimum),
def 49 (domination number γ), def 100 (induced subgraph), def 123 (pendant = degree-1 vertex).
`|T_min(G)|` is read either as the number of vertices attaining T_min (`Conjecture425d_set`) or as the
value T_min (`Conjecture425d_val`); the 11-vertex counterexample below refutes both.
-/

open Finset SimpleGraph

namespace Wowii425d

section Defs
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

def IsIndepDominating (D : Finset V) : Prop :=
  (∀ a ∈ D, ∀ b ∈ D, ¬ G.Adj a b) ∧ ∀ v : V, v ∈ D ∨ ∃ w ∈ D, G.Adj v w
instance (D : Finset V) : Decidable (IsIndepDominating G D) := by unfold IsIndepDominating; infer_instance
/-- i(G). -/
noncomputable def indepDominationNumber : ℕ :=
  sInf {k : ℕ | ∃ D : Finset V, IsIndepDominating G D ∧ D.card = k}

/-- `D` dominates the induced subgraph `G[S]` (and lies in `S`). -/
def DominatesIn (S D : Finset V) : Prop := D ⊆ S ∧ ∀ v ∈ S, v ∈ D ∨ ∃ w ∈ D, G.Adj v w
instance (S D : Finset V) : Decidable (DominatesIn G S D) := by unfold DominatesIn; infer_instance
/-- γ(G[S]). -/
noncomputable def domNumberIn (S : Finset V) : ℕ :=
  sInf {k : ℕ | ∃ D : Finset V, DominatesIn G S D ∧ D.card = k}

def triangles (v : V) : ℕ :=
  ((univ : Finset V).powersetCard 3 |>.filter (fun s => v ∈ s ∧ ∀ a ∈ s, ∀ b ∈ s, a ≠ b → G.Adj a b)).card
def k4Count (v : V) : ℕ :=
  ((univ : Finset V).powersetCard 4 |>.filter (fun s => v ∈ s ∧ ∀ a ∈ s, ∀ b ∈ s, a ≠ b → G.Adj a b)).card
/-- The set of vertices attaining the minimum number of triangles. -/
def tMinSet : Finset V := univ.filter (fun v => ∀ w, triangles G v ≤ triangles G w)
/-- The value T_min (as the triangle count of any vertex of `tMinSet`; 0 for the empty graph). -/
def tMinVal : ℕ := (tMinSet G).sup (triangles G)
def pendants : Finset V := univ.filter (fun v => G.degree v = 1)
/-- N(P): vertices adjacent to a pendant. -/
def nbrsOfPendants : Finset V := univ.filter (fun v => ∃ p ∈ pendants G, G.Adj v p)

end Defs

def Conjecture425d_set : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    3 < Fintype.card V → G.Connected →
      indepDominationNumber G ≤ (tMinSet G).card + ∑ v, k4Count G v + domNumberIn G (univ \ nbrsOfPendants G)

def Conjecture425d_val : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    3 < Fintype.card V → G.Connected →
      indepDominationNumber G ≤ tMinVal G + ∑ v, k4Count G v + domNumberIn G (univ \ nbrsOfPendants G)

/-! ## Counterexample, graph6 `J????C|rnb_` -/

def edges : List (ℕ × ℕ) :=
  [(0, 9), (0, 10), (1, 9), (1, 10), (2, 8), (2, 10), (3, 8), (3, 10), (4, 8), (4, 9), (5, 8), (5, 9),
   (6, 7), (6, 9), (7, 8), (7, 10), (8, 9), (8, 10), (9, 10)]

def G11 : SimpleGraph (Fin 11) where
  Adj a b := (a.val, b.val) ∈ edges ∨ (b.val, a.val) ∈ edges
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨by decide⟩

instance : DecidableRel G11.Adj := fun a b =>
  inferInstanceAs (Decidable ((a.val, b.val) ∈ edges ∨ (b.val, a.val) ∈ edges))

lemma G11_connected : G11.Connected := by
  have key : ∀ v : Fin 11, v = 9 ∨ G11.Adj v 9 ∨ G11.Adj v 8 := by decide
  have h : G11.Adj 8 9 := by decide
  have hr : ∀ v : Fin 11, G11.Reachable v 9 := by
    intro v
    rcases key v with e | e | e
    · subst e; exact Reachable.refl _
    · exact e.reachable
    · exact e.reachable.trans h.reachable
  exact ⟨fun u v => (hr u).trans (hr v).symm⟩

lemma G11_tmin_card : (tMinSet G11).card = 1 := by decide
lemma G11_tmin_val : tMinVal G11 = 0 := by decide
lemma G11_k4 : ∑ v, k4Count G11 v = 0 := by decide
lemma G11_np : nbrsOfPendants G11 = ∅ := by decide

lemma G11_dom_le : domNumberIn G11 (univ \ nbrsOfPendants G11) ≤ 2 := by
  rw [G11_np]
  exact Nat.sInf_le ⟨{8, 9}, by decide, by decide⟩

set_option maxRecDepth 100000 in
lemma G11_i_ge (D : Finset (Fin 11)) (hD : IsIndepDominating G11 D) : 4 ≤ D.card := by
  revert D; decide +kernel

lemma G11_i : 4 ≤ indepDominationNumber G11 := by
  unfold indepDominationNumber
  apply le_csInf
  · exact ⟨_, {0, 1, 6, 8}, by decide, rfl⟩
  · rintro k ⟨D, hD, rfl⟩; exact G11_i_ge D hD

theorem not_conjecture425d_set : ¬ Conjecture425d_set := by
  intro h
  have h1 := h (Fin 11) G11 (by decide) G11_connected
  rw [G11_tmin_card, G11_k4] at h1
  have := G11_dom_le; have := G11_i; omega

theorem not_conjecture425d_val : ¬ Conjecture425d_val := by
  intro h
  have h1 := h (Fin 11) G11 (by decide) G11_connected
  rw [G11_tmin_val, G11_k4] at h1
  have := G11_dom_le; have := G11_i; omega

end Wowii425d

#print axioms Wowii425d.not_conjecture425d_set
#print axioms Wowii425d.not_conjecture425d_val
