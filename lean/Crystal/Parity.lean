import Mathlib

/-!
# Crystals: the components are automatically odd

If `1 ≤ a ≤ b` and `(a + b) ^ 2 = w * (a + 1) * (b + 1)`, then `a` and `b` are odd. The proof is
Vieta descent: the other root `b* = w (a + 1) - 2a - b` of `z ↦ (a + z) ^ 2 - w (a + 1) (z + 1)`
satisfies `1 ≤ b* < a` unless `a = 1`, and `(b*, a)` is again a solution.
So the hypothesis "`n` is odd" in the definition of a crystal is implied by the other conditions.
-/

namespace Crystal

theorem odd_of_eq_aux (s : ℕ) : ∀ a b w : ℤ, 1 ≤ a → a ≤ b → a + b ≤ s →
    (a + b) ^ 2 = w * (a + 1) * (b + 1) → Odd a ∧ Odd b := by
  induction s with
  | zero => intro a b w ha hab hs _; omega
  | succ s ih =>
    intro a b w ha hab hs h
    have hwpos : 0 < w := by
      by_contra hneg
      push Not at hneg
      have : w * (a + 1) * (b + 1) ≤ 0 := by
        have : 0 ≤ (a + 1) * (b + 1) := mul_nonneg (by omega) (by omega)
        nlinarith
      nlinarith
    rcases eq_or_lt_of_le ha with ha1 | ha1
    · -- `a = 1`: then `b + 1 = 2 w`
      subst ha1
      have hb : b + 1 = 2 * w := by
        have : (b + 1) * (b + 1) = (b + 1) * (2 * w) := by linear_combination h
        exact mul_left_cancel₀ (by omega) this
      exact ⟨odd_one, ⟨w - 1, by omega⟩⟩
    · set b' := w * (a + 1) - 2 * a - b with hb'def
      have hprod : b * b' = a ^ 2 - w * (a + 1) := by rw [hb'def]; linear_combination -h
      have hroot : (b' + a) ^ 2 = w * (b' + 1) * (a + 1) := by rw [hb'def]; linear_combination h
      have hlt : b' < a := by nlinarith
      have hpos : 1 ≤ b' := by
        by_contra hneg
        push Not at hneg
        rcases eq_or_lt_of_le (show b' ≤ 0 by omega) with h0 | h0
        · -- `b' = 0`: `a ^ 2 = w (a + 1)`, impossible for `a ≥ 2`
          rw [h0] at hprod
          have e : (a + 1) * (w - a + 1) = 1 := by linear_combination hprod
          rcases le_or_gt (w - a + 1) 0 with h1 | h1
          · nlinarith
          · nlinarith
        · -- `b' < 0`: then `(b' + a) ^ 2 ≤ 0`, forcing `a = 1`
          have : w * (b' + 1) * (a + 1) ≤ 0 := by
            have h3 : b' + 1 ≤ 0 := by omega
            have h4 : 0 ≤ w * (a + 1) := mul_nonneg hwpos.le (by omega)
            nlinarith
          nlinarith
      obtain ⟨hob', hoa⟩ := ih b' a w hpos hlt.le (by omega) hroot
      refine ⟨hoa, ?_⟩
      obtain ⟨r, hr⟩ := hoa
      obtain ⟨q, hq⟩ := hob'
      exact ⟨w * (r + 1) - 2 * r - q - 2, by rw [show b = w * (a + 1) - 2 * a - b' by omega, hr, hq]; ring⟩

/-- If `1 ≤ a ≤ b` and `(a + 1) * (b + 1) ∣ (a + b) ^ 2`, then `a` and `b` are odd. -/
theorem odd_of_dvd {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) (h : (a + 1) * (b + 1) ∣ (a + b) ^ 2) :
    Odd a ∧ Odd b := by
  obtain ⟨w, hw⟩ := h
  have hz : ((a : ℤ) + b) ^ 2 = (w : ℤ) * (a + 1) * (b + 1) := by
    have : (((a + b) ^ 2 : ℕ) : ℤ) = (((a + 1) * (b + 1) * w : ℕ) : ℤ) := by rw [hw]
    push_cast at this; linear_combination this
  obtain ⟨h1, h2⟩ := odd_of_eq_aux (a + b) a b w (by exact_mod_cast ha) (by exact_mod_cast hab)
    (by push_cast; rfl) hz
  exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩

/-- If `1 < a`, `1 < b` and `(a + 1) * (b + 1) ∣ (a + b) ^ 2`, then `a * b` is odd. -/
theorem odd_mul_of_dvd {a b : ℕ} (ha : 1 < a) (hb : 1 < b) (h : (a + 1) * (b + 1) ∣ (a + b) ^ 2) :
    Odd (a * b) := by
  rcases le_total a b with hab | hba
  · obtain ⟨h1, h2⟩ := odd_of_dvd ha.le hab h
    exact h1.mul h2
  · obtain ⟨h1, h2⟩ := odd_of_dvd hb.le hba (by rwa [mul_comm (a + 1), add_comm a b] at h)
    exact h2.mul h1

end Crystal
