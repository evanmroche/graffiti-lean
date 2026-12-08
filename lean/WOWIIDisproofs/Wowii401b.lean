import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# Written on the Wall II, Conjecture 401b is false

Live register entry (UHD, updated 2 Dec 2026; status `open`, no pending review), Jan. 2010:

> Let G be a connected graph on n > 2 vertices. Then γ₂ ≤ FLOOR[3·Tdist_max / freq[T_max(v)]].

Definitions from the register (printDefinitions(90, 79, 51)):
* def 90: a set D is 2-dominating if every vertex is in D or is adjacent to (at least) 2 vertices of D;
  γ₂ is the size of a smallest 2-dominating set.
* def 79: Tdist(v) is the sum of the distances from v to all other vertices; Tdist_max is its maximum.
* def 51: T(v) is the number of triangles (K₃ subgraphs) containing v; T_max is the largest value and
  freq[T_max(v)] is the number of vertices v with T(v) = T_max.

Counterexample: the star K_{1,5} (centre 0).  γ₂ = 5, Tdist = (5,9,9,9,9,9), T ≡ 0, freq = 6,
so the right-hand side is ⌊27/6⌋ = 4 < 5.
-/

open Finset SimpleGraph

namespace Wowii401b

section Defs
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- def 90: `D` is 2-dominating if every vertex lies in `D` or has at least two neighbours in `D`. -/
def IsTwoDominating (D : Finset V) : Prop :=
  ∀ v : V, v ∈ D ∨ 2 ≤ (D.filter (fun w => G.Adj v w)).card

instance (D : Finset V) : Decidable (IsTwoDominating G D) := by
  unfold IsTwoDominating; infer_instance

/-- The 2-domination number γ₂(G): the least cardinality of a 2-dominating set. -/
noncomputable def twoDominationNumber : ℕ :=
  sInf {k : ℕ | ∃ D : Finset V, IsTwoDominating G D ∧ D.card = k}

/-- def 79: total distance of a vertex (Mathlib's graph distance `SimpleGraph.dist`). -/
noncomputable def tdist (v : V) : ℕ := ∑ w : V, G.dist v w

/-- `Tdist_max`. -/
noncomputable def tdistMax : ℕ := univ.sup (tdist G)

/-- def 51: number of triangles (3-cliques) containing `v`. -/
def triangles (v : V) : ℕ :=
  ((univ : Finset V).powersetCard 3 |>.filter
    (fun s => v ∈ s ∧ ∀ a ∈ s, ∀ b ∈ s, a ≠ b → G.Adj a b)).card

/-- `T_max`. -/
def tMax : ℕ := univ.sup (triangles G)

/-- `freq[T_max(v)]`: the number of vertices attaining `T_max`. -/
def freqTMax : ℕ := (univ.filter (fun v => triangles G v = tMax G)).card

end Defs

/-- WOWII 401b, stated faithfully for every finite connected graph on more than two vertices,
with the floor taken in `ℝ`. -/
def Conjecture401b : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    2 < Fintype.card V → G.Connected →
      ((twoDominationNumber G : ℕ) : ℤ) ≤ ⌊((3 * tdistMax G : ℕ) : ℝ) / (freqTMax G : ℝ)⌋

/-! ## The counterexample K_{1,5} -/

/-- The star K_{1,5} on `Fin 6` with centre `0`. -/
def K15 : SimpleGraph (Fin 6) where
  Adj a b := a ≠ b ∧ (a = 0 ∨ b = 0)
  symm := ⟨fun _ _ ⟨h, h'⟩ => ⟨h.symm, h'.symm⟩⟩
  loopless := ⟨fun _ ⟨h, _⟩ => h rfl⟩

instance : DecidableRel K15.Adj := fun a b =>
  inferInstanceAs (Decidable (a ≠ b ∧ (a = 0 ∨ b = 0)))

lemma K15_adj_zero {v : Fin 6} (hv : v ≠ 0) : K15.Adj v 0 := ⟨hv, Or.inr rfl⟩

lemma K15_connected : K15.Connected := by
  have h0 : ∀ v : Fin 6, K15.Reachable v 0 := by
    intro v
    by_cases hv : v = 0
    · subst hv; exact Reachable.refl _
    · exact (K15_adj_zero hv).reachable
  exact ⟨fun u v => (h0 u).trans (h0 v).symm⟩

/-- Closed form of the distance in K_{1,5}. -/
def d15 (v w : Fin 6) : ℕ := if v = w then 0 else if v = 0 ∨ w = 0 then 1 else 2

lemma K15_dist (v w : Fin 6) : K15.dist v w = d15 v w := by
  unfold d15
  by_cases hvw : v = w
  · subst hvw; simp
  · rw [if_neg hvw]
    by_cases h : v = 0 ∨ w = 0
    · rw [if_pos h, dist_eq_one_iff_adj]; exact ⟨hvw, h⟩
    · rw [if_neg h]
      push Not at h
      have hv0 : K15.Adj v 0 := K15_adj_zero h.1
      have h0w : K15.Adj 0 w := (K15_adj_zero h.2).symm
      have hle : K15.dist v w ≤ 2 := by
        simpa using dist_le ((Walk.nil : K15.Walk w w).cons h0w |>.cons hv0)
      have hne0 : K15.dist v w ≠ 0 := by
        rw [Ne, (K15_connected.preconnected v w).dist_eq_zero_iff]; exact hvw
      have hne1 : K15.dist v w ≠ 1 := by
        rw [Ne, dist_eq_one_iff_adj]
        rintro ⟨_, h' | h'⟩
        · exact h.1 h'
        · exact h.2 h'
      omega

lemma K15_tdistMax : tdistMax K15 = 9 := by
  have : tdist K15 = fun v => ∑ w : Fin 6, d15 v w := by
    funext v; unfold tdist; exact Finset.sum_congr rfl (fun w _ => K15_dist v w)
  unfold tdistMax; rw [this]; decide

lemma K15_freq : freqTMax K15 = 6 := by decide

/-- Every 2-dominating set of K_{1,5} has at least 5 vertices (checked over all 64 subsets). -/
lemma K15_twoDom_ge (D : Finset (Fin 6)) (hD : IsTwoDominating K15 D) : 5 ≤ D.card := by
  revert D; decide

lemma K15_twoDominationNumber_ge : 5 ≤ twoDominationNumber K15 := by
  unfold twoDominationNumber
  apply le_csInf
  · exact ⟨_, univ, by decide, rfl⟩
  · rintro k ⟨D, hD, rfl⟩; exact K15_twoDom_ge D hD

theorem not_conjecture401b : ¬ Conjecture401b := by
  intro h
  have h1 := h (Fin 6) K15 (by decide) K15_connected
  rw [K15_tdistMax, K15_freq] at h1
  have h2 : ⌊((3 * 9 : ℕ) : ℝ) / ((6 : ℕ) : ℝ)⌋ = 4 := by
    rw [Int.floor_eq_iff]; norm_num
  rw [h2] at h1
  have h3 := K15_twoDominationNumber_ge
  omega

end Wowii401b

#print axioms Wowii401b.not_conjecture401b
