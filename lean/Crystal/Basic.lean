import Mathlib

/-!
# Crystals: basic structure

A crystal with components `a, b` is an odd `n = a * b` with `1 < a, b` and
`(a + 1) * (b + 1) ∣ (a + b) ^ 2` (Abrate–Barbero–Cerruti–Murru, *The biharmonic mean*).

The key step is a Vieta-jumping lemma: if `(x + y - 1) ^ 2 = w * x * y` for positive `x, y`, then
`w ∣ x + y - 1`. With `x = (a + 1) / 2`, `y = (b + 1) / 2` it gives `(a + b) ∣ a * b + 1`.
-/

namespace Crystal

/-- Vieta descent, bounded form: if `(x + y - 1) ^ 2 = w * x * y` with `0 < x, y` and `x + y ≤ s`,
then `w ∣ x + y - 1`. -/
theorem vieta_dvd_aux (s : ℕ) : ∀ x y w : ℤ, 0 < x → 0 < y → x + y ≤ s →
    (x + y - 1) ^ 2 = w * x * y → w ∣ x + y - 1 := by
  induction s with
  | zero => intro x y w hx hy hs _; omega
  | succ s ih =>
    intro x y w hx hy hs h
    -- reduce to `y ≤ x` by symmetry
    wlog hyx : y ≤ x generalizing x y
    · have h' : (y + x - 1) ^ 2 = w * y * x := by linear_combination h
      have := this y x hy hx (by omega) h' (by omega)
      rwa [show y + x - 1 = x + y - 1 by ring] at this
    rcases eq_or_lt_of_le (show 1 ≤ y by omega) with hy1 | hy1
    · -- `y = 1`: then `x ^ 2 = w * x`, so `w = x`
      subst hy1
      have hx' : x * x = w * x := by linear_combination h
      have : x = w := mul_right_cancel₀ hx.ne' hx'
      exact ⟨1, by rw [this]; ring⟩
    · -- the other root `x' = w * y - 2 * y + 2 - x` satisfies `x * x' = (y - 1) ^ 2`
      set x' := w * y - 2 * y + 2 - x with hx'def
      have hprod : x * x' = (y - 1) ^ 2 := by rw [hx'def]; linear_combination -h
      have hx'pos : 0 < x' := by
        have : 0 < x * x' := by rw [hprod]; nlinarith
        exact pos_of_mul_pos_right this hx.le
      have hx'lt : x' < x := by nlinarith
      have h' : (x' + y - 1) ^ 2 = w * x' * y := by rw [hx'def]; linear_combination h
      have hd := ih x' y w hx'pos hy (by omega) h'
      have : x + y - 1 = w * y - (x' + y - 1) := by rw [hx'def]; ring
      rw [this]
      exact dvd_sub (dvd_mul_right w y) hd

/-- Vieta descent: if `(x + y - 1) ^ 2 = w * x * y` with `0 < x, y`, then `w ∣ x + y - 1`. -/
theorem vieta_dvd {x y w : ℤ} (hx : 0 < x) (hy : 0 < y) (h : (x + y - 1) ^ 2 = w * x * y) :
    w ∣ x + y - 1 :=
  vieta_dvd_aux (x + y).toNat x y w hx hy (by omega) h

/-- **Crystal criterion.** For odd `a, b`, `(a + 1) * (b + 1) ∣ (a + b) ^ 2` holds iff
`a * b + 1 = u * (a + b)` and `a + b = w * (u + 1)` for some `u, w`. -/
theorem dvd_iff_exists {a b : ℕ} (ha : Odd a) (hb : Odd b) :
    (a + 1) * (b + 1) ∣ (a + b) ^ 2 ↔
      ∃ u w : ℕ, a * b + 1 = u * (a + b) ∧ a + b = w * (u + 1) := by
  constructor
  · rintro ⟨w, hw⟩
    obtain ⟨x, rfl⟩ := ha
    obtain ⟨y, rfl⟩ := hb
    have hw' : ((2 * x + 1 + (2 * y + 1) : ℤ)) ^ 2 = (2 * x + 1 + 1) * (2 * y + 1 + 1) * w := by
      exact_mod_cast hw
    -- with `X = x + 1`, `Y = y + 1`: `(X + Y - 1) ^ 2 = w * X * Y`
    have key : ((x + 1 : ℤ) + (y + 1) - 1) ^ 2 = (w : ℤ) * (x + 1) * (y + 1) := by
      have h4 : (4 : ℤ) * (((x + 1 : ℤ) + (y + 1) - 1) ^ 2) = 4 * ((w : ℤ) * (x + 1) * (y + 1)) := by
        linear_combination hw'
      exact mul_left_cancel₀ (by norm_num) h4
    obtain ⟨k, hk⟩ := vieta_dvd (by positivity) (by positivity) key
    have hxpos : (0 : ℤ) ≤ x := by positivity
    have hypos : (0 : ℤ) ≤ y := by positivity
    have hwpos : (0 : ℤ) < w := by
      rcases Nat.eq_zero_or_pos w with h0 | h0
      · subst h0; push_cast at key; nlinarith
      · exact_mod_cast h0
    have hkpos : 0 < k := by
      by_contra hneg
      push Not at hneg
      nlinarith
    obtain ⟨K, rfl⟩ := Int.eq_ofNat_of_zero_le hkpos.le
    have hK : 1 ≤ K := by exact_mod_cast hkpos
    have hk' : (x : ℤ) + y + 1 = w * K := by linear_combination hk
    have hxy : ((x + 1) * (y + 1) : ℤ) = w * K ^ 2 := by
      have : (w : ℤ) * (w * K ^ 2) = w * ((x + 1) * (y + 1)) := by
        linear_combination key - (w * K + (x + y + 1)) * hk'
      exact (mul_left_cancel₀ hwpos.ne' this).symm
    refine ⟨2 * K - 1, w, ?_, ?_⟩
    · zify [show 1 ≤ 2 * K by omega]
      linear_combination 4 * hxy - 4 * (K : ℤ) * hk'
    · zify [show 1 ≤ 2 * K by omega]
      linear_combination 2 * hk'
  · rintro ⟨u, w, h1, h2⟩
    refine ⟨w, ?_⟩
    have e : (a + 1) * (b + 1) = (u + 1) * (a + b) := by
      have : (a + 1) * (b + 1) = a * b + 1 + (a + b) := by ring
      rw [this, h1]; ring
    rw [e, sq]
    nth_rewrite 2 [h2]
    ring

/-- For a crystal, `n + 1 = w * u * (u + 1)`. -/
theorem succ_eq {a b u w : ℕ} (h1 : a * b + 1 = u * (a + b)) (h2 : a + b = w * (u + 1)) :
    a * b + 1 = w * u * (u + 1) := by
  rw [h1, h2]; ring

end Crystal
