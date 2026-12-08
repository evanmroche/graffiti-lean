import WOWII133.Sparse

/-!
# WOWII Conjecture 133: the proved part

The statement of `WrittenOnTheWallII.GraphConjecture133.conjecture133` (verbatim conclusion)
holds for every connected graph that contains a 4-cycle, and for every connected C4-free graph
whose average local independence `l G` is at most `max 3 (rad G - 1)`.
In particular it holds for every connected graph of maximum degree at most 3.
-/

namespace WOWII133

open SimpleGraph

variable {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]

/-- Conjecture 133 (verbatim conclusion) under the hypothesis `l G ≤ max 3 (rad - 1)`.
Graphs that contain a 4-cycle need no hypothesis (see `c4_case`). -/
theorem conjecture133_of_l_le (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (hl : l G ≤ 3 ∨ l G ≤ (G.radius.toNat : ℝ) - 1) :
    let rad := G.radius.toNat
    let hasC4 := ∃ a b c d : α, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a
    let cC4 : ℕ := if hasC4 then 0 else 1
    (rad : ℝ) + l G ^ cC4 ≤ (path G : ℝ) := by
  intro rad hasC4 cC4
  by_cases hc : hasC4
  · have e : cC4 = 0 := if_pos hc
    rw [e]
    exact c4_case h
  · have e : cC4 = 1 := if_neg hc
    rw [e, pow_one]
    exact rad_add_l_le_path_of_l_le_max h hc hl

/-- The part of Conjecture 133 that remains open: connected C4-free graphs whose average local
independence exceeds both `3` and `rad - 1`. -/
def DenseCase (α : Type*) [Fintype α] [DecidableEq α] : Prop :=
  ∀ (G : SimpleGraph α) [DecidableRel G.Adj], G.Connected → ¬ HasC4 G →
    3 < l G → (G.radius.toNat : ℝ) - 1 < l G → (G.radius.toNat : ℝ) + l G ≤ path G

/-- Conjecture 133 (verbatim statement) follows from its open dense case. -/
theorem conjecture133_of_denseCase (hD : DenseCase α) (G : SimpleGraph α) [DecidableRel G.Adj]
    (h : G.Connected) :
    let rad := G.radius.toNat
    let hasC4 := ∃ a b c d : α, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a
    let cC4 : ℕ := if hasC4 then 0 else 1
    (rad : ℝ) + l G ^ cC4 ≤ (path G : ℝ) := by
  refine conjecture133_of_c4free (fun G _ hG hC4 => ?_) G h
  by_cases hl : l G ≤ 3 ∨ l G ≤ (G.radius.toNat : ℝ) - 1
  · exact rad_add_l_le_path_of_l_le_max hG hC4 hl
  · push Not at hl
    exact hD G hG hC4 hl.1 hl.2

/-- The average local independence is at most the maximum degree bound. -/
theorem l_le_of_degree_le (G : SimpleGraph α) [DecidableRel G.Adj] {k : ℕ}
    (hk : ∀ v, G.degree v ≤ k) : l G ≤ k := by
  rw [l_eq]
  have hn : (0 : ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos
  rw [div_le_iff₀ hn]
  have : ∑ v, (indepNeighborsCard G v : ℝ) ≤ ∑ _v : α, (k : ℝ) :=
    Finset.sum_le_sum fun v _ => by
      exact_mod_cast (indepNeighborsCard_le_degree' (G := G) v).trans (hk v)
  simpa [Finset.sum_const, Finset.card_univ, mul_comm] using this

/-- Conjecture 133 (verbatim conclusion) holds for every connected graph of maximum degree
at most 3. -/
theorem conjecture133_of_degree_le_three (G : SimpleGraph α) [DecidableRel G.Adj]
    (h : G.Connected) (hdeg : ∀ v, G.degree v ≤ 3) :
    let rad := G.radius.toNat
    let hasC4 := ∃ a b c d : α, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a
    let cC4 : ℕ := if hasC4 then 0 else 1
    (rad : ℝ) + l G ^ cC4 ≤ (path G : ℝ) :=
  conjecture133_of_l_le G h (Or.inl (by exact_mod_cast l_le_of_degree_le G hdeg))

end WOWII133
