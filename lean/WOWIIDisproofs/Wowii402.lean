import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Order.Lattice.Nat
import Mathlib.Data.Fintype.Powerset

/-!
# Written on the Wall II, Conjecture 402 is false

Live register entry (UHD, updated 2 Dec 2026; status `open`, no pending review), Jan. 2010:

> Let G be a connected graph on n > 2 vertices. Then
> γ₂ ≤ 2[isolates(G[A_δ]) + |{v : |N(v) ∩ A_Δ| = 1}| + γ_t],
> where A_δ is the set of vertices of minimum degree and A_Δ is the set of maximum degree vertices.

def 90 (2-domination), def 94 (total domination), def 115 (isolates), def 100 (induced subgraph).

Counterexample (computer search; none exists on ≤ 10 vertices): the 11-vertex graph below with
degrees (3,3,3,3,3,3,3,4,6,6,5).  A_δ = {0,…,6} induces no isolated vertex, no vertex has exactly
one neighbour of maximum degree (A_Δ = {8,9}), γ_t = 2 ({8,10}), so the bound is 2·(0+0+2) = 4,
but γ₂ = 5.
-/

open Finset SimpleGraph

namespace Wowii402

section Defs
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- def 90. -/
def IsTwoDominating (D : Finset V) : Prop :=
  ∀ v : V, v ∈ D ∨ 2 ≤ (D.filter (fun w => G.Adj v w)).card

instance (D : Finset V) : Decidable (IsTwoDominating G D) := by
  unfold IsTwoDominating; infer_instance

/-- def 94: every vertex (including those in `D`) has a neighbour in `D`. -/
def IsTotalDominating (D : Finset V) : Prop := ∀ v : V, ∃ w ∈ D, G.Adj v w

instance (D : Finset V) : Decidable (IsTotalDominating G D) := by
  unfold IsTotalDominating; infer_instance

noncomputable def twoDominationNumber : ℕ :=
  sInf {k : ℕ | ∃ D : Finset V, IsTwoDominating G D ∧ D.card = k}

noncomputable def totalDominationNumber : ℕ :=
  sInf {k : ℕ | ∃ D : Finset V, IsTotalDominating G D ∧ D.card = k}

/-- A_δ: the vertices of minimum degree. -/
def minDegSet : Finset V := univ.filter (fun v => ∀ w, G.degree v ≤ G.degree w)
/-- A_Δ: the vertices of maximum degree. -/
def maxDegSet : Finset V := univ.filter (fun v => ∀ w, G.degree w ≤ G.degree v)
/-- isolates(G[S]): vertices of `S` with no neighbour in `S`. -/
def isolatesIn (S : Finset V) : ℕ := (S.filter (fun v => ∀ w ∈ S, ¬ G.Adj v w)).card
/-- |{v : |N(v) ∩ S| = 1}|. -/
def exactlyOneNbr (S : Finset V) : ℕ := (univ.filter (fun v => (S.filter (fun w => G.Adj v w)).card = 1)).card

end Defs

def Conjecture402 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    2 < Fintype.card V → G.Connected →
      twoDominationNumber G ≤
        2 * (isolatesIn G (minDegSet G) + exactlyOneNbr G (maxDegSet G) + totalDominationNumber G)

/-! ## The counterexample (graph6 `J@HCE?^Fv@_`) -/

def edges : List (ℕ × ℕ) :=
  [(0, 6), (0, 7), (0, 10), (1, 5), (1, 7), (1, 10), (2, 3), (2, 4), (2, 10), (3, 8), (3, 9),
   (4, 8), (4, 9), (5, 8), (5, 9), (6, 8), (6, 9), (7, 8), (7, 9), (8, 10), (9, 10)]

def G11 : SimpleGraph (Fin 11) where
  Adj a b := (a.val, b.val) ∈ edges ∨ (b.val, a.val) ∈ edges
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨by decide⟩

instance : DecidableRel G11.Adj := fun a b =>
  inferInstanceAs (Decidable ((a.val, b.val) ∈ edges ∨ (b.val, a.val) ∈ edges))

lemma G11_connected : G11.Connected := by
  have key : ∀ v : Fin 11, v = 8 ∨ G11.Adj v 8 ∨ G11.Adj v 10 := by decide
  have h : G11.Adj 10 8 := by decide
  have hr : ∀ v : Fin 11, G11.Reachable v 8 := by
    intro v
    rcases key v with e | e | e
    · subst e; exact Reachable.refl _
    · exact e.reachable
    · exact e.reachable.trans h.reachable
  exact ⟨fun u v => (hr u).trans (hr v).symm⟩

lemma G11_iso : isolatesIn G11 (minDegSet G11) = 0 := by decide
lemma G11_one : exactlyOneNbr G11 (maxDegSet G11) = 0 := by decide

lemma G11_gt_le : totalDominationNumber G11 ≤ 2 := by
  unfold totalDominationNumber
  exact Nat.sInf_le ⟨{8, 10}, by decide, by decide⟩

set_option maxRecDepth 100000 in
/-- Every 2-dominating set has at least 5 vertices (all 2048 subsets of `Fin 11`). -/
lemma G11_twoDom_ge (D : Finset (Fin 11)) (hD : IsTwoDominating G11 D) : 5 ≤ D.card := by
  revert D; decide +kernel

lemma G11_g2_ge : 5 ≤ twoDominationNumber G11 := by
  unfold twoDominationNumber
  apply le_csInf
  · exact ⟨_, univ, by decide, rfl⟩
  · rintro k ⟨D, hD, rfl⟩; exact G11_twoDom_ge D hD

theorem not_conjecture402 : ¬ Conjecture402 := by
  intro h
  have h1 := h (Fin 11) G11 (by decide) G11_connected
  rw [G11_iso, G11_one] at h1
  have h2 := G11_gt_le
  have h3 := G11_g2_ge
  omega

end Wowii402

#print axioms Wowii402.not_conjecture402
