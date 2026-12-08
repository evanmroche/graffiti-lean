import Crystal.TheoremA
import Crystal.Parity
import FormalConjectures.Arxiv.«1601.03081».UniqueCrystalComponents

/-!
# Crystals: the partial results stated with formal-conjectures' definitions

`Arxiv.«1601.03081».IsCrystalWithComponents` is the definition from google-deepmind/formal-conjectures.

* `isCrystalWithComponents_of_dvd`: the hypothesis "`n` is odd" is redundant.
* `crystals_components_unique_of_isSquare`: the conjecture `crystals_components_unique` holds for
  any two decompositions whose parameters `w = (a + b) ^ 2 / ((a + 1) (b + 1))` multiply to a square.
-/

open Arxiv.«1601.03081»

namespace Crystal

/-- The parameter `w(a, b) = (a + b) ^ 2 / ((a + 1) * (b + 1))` of a crystal decomposition. -/
def wParam (a b : ℕ) : ℕ := (a + b) ^ 2 / ((a + 1) * (b + 1))

theorem wParam_comm (a b : ℕ) : wParam a b = wParam b a := by
  unfold wParam; rw [add_comm a b, mul_comm (a + 1)]

/-- The oddness condition in `IsCrystalWithComponents` is implied by the others. -/
theorem isCrystalWithComponents_of_dvd {n a b : ℕ} (ha : 1 < a) (hb : 1 < b) (hn : n = a * b)
    (h : (a + 1) * (b + 1) ∣ (a + b) ^ 2) : IsCrystalWithComponents n a b := by
  rw [isCrystalWithComponents_iff_sum_sq_dvd]
  exact ⟨hn ▸ odd_mul_of_dvd ha hb h, ha, hb, hn, h⟩

theorem isCrystalWithComponents_comm {n a b : ℕ} (h : IsCrystalWithComponents n a b) :
    IsCrystalWithComponents n b a := by
  rw [isCrystalWithComponents_iff_sum_sq_dvd] at h ⊢
  obtain ⟨hn, ha, hb, hab, hd⟩ := h
  exact ⟨hn, hb, ha, by rw [hab, mul_comm], by rwa [mul_comm (b + 1), add_comm b a]⟩

/-- A crystal decomposition `n = a * b` with `a ≤ b` has parameters `u` and `w = wParam a b`. -/
theorem exists_params {n a b : ℕ} (h : IsCrystalWithComponents n a b) (hab : a ≤ b) :
    ∃ u, Params a b u (wParam a b) := by
  rw [isCrystalWithComponents_iff_sum_sq_dvd] at h
  obtain ⟨hn, ha, hb, rfl, hd⟩ := h
  have hoa : Odd a := Nat.Odd.of_mul_left hn
  have hob : Odd b := Nat.Odd.of_mul_right hn
  obtain ⟨u, w, h1, h2⟩ := (dvd_iff_exists hoa hob).mp hd
  have hw : wParam a b = w := by
    unfold wParam
    have e : (a + 1) * (b + 1) = (u + 1) * (a + b) := by
      have : (a + 1) * (b + 1) = a * b + 1 + (a + b) := by ring
      rw [this, h1]; ring
    have hpos : 0 < (a + 1) * (b + 1) := by positivity
    apply Nat.div_eq_of_eq_mul_left hpos
    rw [e, sq]
    nth_rewrite 1 [h2]
    ring
  exact ⟨u, hw ▸ ⟨hab, ha, h1, h2⟩⟩

/-- **The crystal conjecture, square-class case** (Theorem A): two crystal decompositions of the
same `n` whose parameters `w` multiply to a perfect square have the same components. -/
theorem crystals_components_unique_of_isSquare (n a b c d : ℕ)
    (hab : IsCrystalWithComponents n a b) (hcd : IsCrystalWithComponents n c d)
    (hsq : IsSquare (wParam a b * wParam c d)) : ({a, b} : Finset ℕ) = {c, d} := by
  -- reduce to `a ≤ b` and `c ≤ d`
  wlog h1 : a ≤ b generalizing a b
  · have := this b a (isCrystalWithComponents_comm hab) (by rwa [wParam_comm]) (by omega)
    rwa [Finset.pair_comm]
  wlog h2 : c ≤ d generalizing c d
  · have := this d c (isCrystalWithComponents_comm hcd) (by rwa [wParam_comm d c]) (by omega)
    rwa [Finset.pair_comm d c] at this
  obtain ⟨u, hp⟩ := exists_params hab h1
  obtain ⟨u', hp'⟩ := exists_params hcd h2
  have hn : a * b = c * d := by
    rw [isCrystalWithComponents_iff_sum_sq_dvd] at hab hcd
    rw [← hab.2.2.2.1, ← hcd.2.2.2.1]
  obtain ⟨rfl, rfl⟩ := eq_of_isSquare_mul hp hp' hn hsq
  rfl

end Crystal
