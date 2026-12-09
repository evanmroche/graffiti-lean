import Mathlib

/-!
# Every box of volume 3232819590 has half-surface at least 6644911

`3232819590 = 2 · 3 · 5 · 7³ · 11 · 13⁴`. We show `6644911 ≤ ab + bc + ca` whenever
`a ≤ b ≤ c` and `abc = 3232819590`. Both `(1183, 1617, 1690)` and `(1274, 1365, 1859)` attain it.

The proof: `a ≤ 1478` since `1479³ > 3232819590`; the non-divisors are ruled out by `omega`;
for most divisors `a` the bound `4bc ≤ (b + c)²` suffices (`le_of_sum`); for the four
remaining divisors only the `b` close to `√(bc)` need to be checked one by one.
-/

namespace Box

/-- If `b c = m`, `V ≤ a s + m` and `(s - 1)² < 4 m`, then `V ≤ ab + bc + ac`:
otherwise `b + c ≤ s - 1` and `4 m = 4 b c ≤ (b + c)² ≤ (s - 1)²`. -/
theorem le_of_sum {a b c m V s : ℕ} (hbc : b * c = m) (h1 : V ≤ a * s + m)
    (h2 : (s - 1) ^ 2 < 4 * m) : V ≤ a * b + b * c + a * c := by
  have hs : s ≤ b + c := by
    by_contra hlt
    push Not at hlt
    have h3 : (b + c) ^ 2 ≤ (s - 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have h4 : (4 : ℤ) * (b * c) ≤ (b + c) ^ 2 := by nlinarith [sq_nonneg ((b : ℤ) - c)]
    have h5 : 4 * (b * c) ≤ (b + c) ^ 2 := by exact_mod_cast h4
    omega
  have : a * s ≤ a * (b + c) := Nat.mul_le_mul_left a hs
  nlinarith

/-- The generic case, with `s = ⌈(V - m) / a⌉` and `m = 3232819590 / a`. -/
theorem le_of_div {a b c m : ℕ} (hbc : b * c = m) (hN : a * m = 3232819590) (ha : 0 < a)
    (h1 : 6644911 ≤ a * ((6644911 - 3232819590 / a + a - 1) / a) + 3232819590 / a)
    (h2 : ((6644911 - 3232819590 / a + a - 1) / a - 1) ^ 2 < 4 * (3232819590 / a)) :
    6644911 ≤ a * b + b * c + a * c := by
  have hm : m = 3232819590 / a := by
    rw [← hN, Nat.mul_div_cancel_left m ha]
  subst hm
  exact le_of_sum hbc h1 h2

theorem case_1274 {b c m : ℕ} (hbc : b * c = m) (hN : 1274 * m = 3232819590) (hab : 1274 ≤ b)
    (hle : b ≤ c) : 6644911 ≤ 1274 * b + b * c + 1274 * c := by
  have hm : m = 2537535 := by omega
  subst hm
  have hb : b ≤ 1592 := by nlinarith
  rcases Nat.lt_or_ge 1367 b with h | h
  · interval_cases b <;> omega
  · have hs : 3224 ≤ b + c := by
      by_contra hlt
      push Not at hlt
      have : (b : ℤ) * c ≤ 1367 * (3223 - 1367) := by
        have h3 : (c : ℤ) ≤ 3223 - b := by omega
        have h4 : (b : ℤ) ≤ 1367 := by exact_mod_cast h
        nlinarith
      have : (b : ℤ) * c = 2537535 := by exact_mod_cast hbc
      omega
    nlinarith

theorem case_1365 {b c m : ℕ} (hbc : b * c = m) (hN : 1365 * m = 3232819590) (hab : 1365 ≤ b)
    (hle : b ≤ c) : 6644911 ≤ 1365 * b + b * c + 1365 * c := by
  have hm : m = 2368366 := by omega
  subst hm
  have hb : b ≤ 1538 := by nlinarith
  rcases Nat.lt_or_ge 1276 b with h | h
  · interval_cases b <;> omega
  · have hs : 3133 ≤ b + c := by
      by_contra hlt
      push Not at hlt
      have : (b : ℤ) * c ≤ 1276 * (3132 - 1276) := by
        have h3 : (c : ℤ) ≤ 3132 - b := by omega
        have h4 : (b : ℤ) ≤ 1276 := by exact_mod_cast h
        nlinarith
      have : (b : ℤ) * c = 2368366 := by exact_mod_cast hbc
      omega
    nlinarith

theorem case_1430 {b c m : ℕ} (hbc : b * c = m) (hN : 1430 * m = 3232819590) (hab : 1430 ≤ b)
    (hle : b ≤ c) : 6644911 ≤ 1430 * b + b * c + 1430 * c := by
  have hm : m = 2260713 := by omega
  subst hm
  have hb : b ≤ 1503 := by nlinarith
  rcases Nat.lt_or_ge 1236 b with h | h
  · interval_cases b <;> omega
  · have hs : 3066 ≤ b + c := by
      by_contra hlt
      push Not at hlt
      have : (b : ℤ) * c ≤ 1236 * (3065 - 1236) := by
        have h3 : (c : ℤ) ≤ 3065 - b := by omega
        have h4 : (b : ℤ) ≤ 1236 := by exact_mod_cast h
        nlinarith
      have : (b : ℤ) * c = 2260713 := by exact_mod_cast hbc
      omega
    nlinarith

theorem case_1470 {b c m : ℕ} (hbc : b * c = m) (hN : 1470 * m = 3232819590) (hab : 1470 ≤ b)
    (hle : b ≤ c) : 6644911 ≤ 1470 * b + b * c + 1470 * c := by
  have hm : m = 2199197 := by omega
  subst hm
  have hb : b ≤ 1482 := by nlinarith
  rcases Nat.lt_or_ge 1217 b with h | h
  · interval_cases b <;> omega
  · have hs : 3025 ≤ b + c := by
      by_contra hlt
      push Not at hlt
      have : (b : ℤ) * c ≤ 1217 * (3024 - 1217) := by
        have h3 : (c : ℤ) ≤ 3024 - b := by omega
        have h4 : (b : ℤ) ≤ 1217 := by exact_mod_cast h
        nlinarith
      have : (b : ℤ) * c = 2199197 := by exact_mod_cast hbc
      omega
    nlinarith


/-- **Lower bound.** Every box of volume `3232819590` has half-surface at least `6644911`. -/
theorem lower_bound {a b c : ℕ} (ha : 0 < a) (hab : a ≤ b) (hle : b ≤ c)
    (h : a * b * c = 3232819590) : 6644911 ≤ a * b + b * c + a * c := by
  obtain ⟨m, hm⟩ : ∃ m, b * c = m := ⟨_, rfl⟩
  have hN : a * m = 3232819590 := by rw [← hm, ← mul_assoc]; exact h
  have ha2 : a ≤ 1478 := by
    by_contra hlt
    push Not at hlt
    have h1 : 1479 * 1479 ≤ a * b := Nat.mul_le_mul hlt (by omega)
    have h2 : 1479 * 1479 * 1479 ≤ a * b * c := Nat.mul_le_mul h1 (by omega)
    omega
  interval_cases a
  all_goals first
    | omega
    | exact case_1274 hm hN hab hle
    | exact case_1365 hm hN hab hle
    | exact case_1430 hm hN hab hle
    | exact case_1470 hm hN hab hle
    | (refine le_of_div hm hN ?_ ?_ ?_ <;> norm_num)

end Box
