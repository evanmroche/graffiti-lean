import Crystal.Basic

/-!
# Crystals: no two decompositions with `w * w'` a perfect square

Write a crystal decomposition `n = a * b` (with `a ≤ b`) through its parameters `u, w`:
`a * b + 1 = u * (a + b)` and `a + b = w * (u + 1)` (see `Crystal.dvd_iff_exists`).
Then `n + 1 = w * u * (u + 1)` and `4 (n + 1) + w = w (2u + 1) ^ 2`.

**Theorem A.** If `n` has two crystal decompositions whose parameters satisfy
`IsSquare (w * w')`, the decompositions coincide.
-/

namespace Crystal

/-- The parameters `u, w` of a decomposition `a * b` with `a ≤ b`. -/
structure Params (a b u w : ℕ) : Prop where
  le : a ≤ b
  one_lt : 1 < a
  eq_u : a * b + 1 = u * (a + b)
  eq_w : a + b = w * (u + 1)

namespace Params

variable {a b u w : ℕ} (h : Params a b u w)
include h

theorem u_lt : u < a := by
  have h1 := h.eq_u
  have ha := h.one_lt
  by_contra hle
  push Not at hle
  have : a * (a + b) ≤ u * (a + b) := Nat.mul_le_mul_right _ hle
  nlinarith

theorem lt_two_mul : a < 2 * (u + 1) := by
  have h1 := h.eq_u
  have hab := h.le
  by_contra hle
  push Not at hle
  have : 2 * (u + 1) * (a + b) ≤ a * (a + b) := Nat.mul_le_mul_right _ hle
  nlinarith

theorem u_pos : 0 < u := by
  rcases Nat.eq_zero_or_pos u with h0 | h0
  · have := h.eq_u; rw [h0] at this; omega
  · exact h0

theorem w_pos : 0 < w := by
  rcases Nat.eq_zero_or_pos w with h0 | h0
  · have := h.eq_w; have := h.one_lt; rw [h0] at *; omega
  · exact h0

/-- `(a - u) * (a + b) = a ^ 2 - 1`, written with `x := a - u`. -/
theorem sub_mul_eq : (a - u) * (a + b) + 1 = a * a := by
  have hu := h.u_lt
  have h1 := h.eq_u
  zify [hu.le] at h1 ⊢
  linear_combination h1

/-- Every crystal parameter satisfies `w < 4 (u + 1)`. -/
theorem w_lt : w < 4 * (u + 1) := by
  have hx : 1 ≤ a - u := by have := h.u_lt; omega
  have e := h.sub_mul_eq
  rw [h.eq_w] at e
  have ha := h.lt_two_mul
  have hwpos := h.w_pos
  have h2 : w * (u + 1) ≤ (a - u) * (w * (u + 1)) := Nat.le_mul_of_pos_left _ hx
  have h3 : a * a < (2 * (u + 1)) * (2 * (u + 1)) := Nat.mul_lt_mul'' ha ha
  by_contra hle
  push Not at hle
  have : 4 * (u + 1) * (u + 1) ≤ w * (u + 1) := Nat.mul_le_mul_right _ hle
  nlinarith

/-- `n + 1 = w * u * (u + 1)`. -/
theorem succ_eq' : a * b + 1 = w * u * (u + 1) := succ_eq h.eq_u h.eq_w

/-- `4 (n + 1) + w = w * (2u + 1) ^ 2`. -/
theorem four_mul_add : 4 * (a * b + 1) + w = w * (2 * u + 1) ^ 2 := by
  rw [h.succ_eq']; ring

end Params

/-- If `w * w'` is a square (with `w, w' > 0`) then `w = κ s ^ 2` and `w' = κ t ^ 2`. -/
theorem exists_sq_of_isSquare_mul {w w' : ℕ} (hw : 0 < w) (hw' : 0 < w')
    (h : IsSquare (w * w')) : ∃ κ s t : ℕ, w = κ * s ^ 2 ∧ w' = κ * t ^ 2 := by
  obtain ⟨k, hk⟩ := h
  have hgpos : 0 < Nat.gcd w w' := Nat.gcd_pos_of_pos_left _ hw
  have hcop := Nat.coprime_div_gcd_div_gcd hgpos
  have hα := (Nat.mul_div_cancel' (Nat.gcd_dvd_left w w')).symm
  have hβ := (Nat.mul_div_cancel' (Nat.gcd_dvd_right w w')).symm
  generalize Nat.gcd w w' = g at hgpos hcop hα hβ
  generalize w / g = α at hcop hα
  generalize w' / g = β at hcop hβ
  subst hα hβ
  -- `g ^ 2 ∣ k ^ 2`, hence `g ∣ k`
  have hgk : g ∣ k := by
    have : g ^ 2 ∣ k ^ 2 := ⟨α * β, by rw [sq, sq, ← hk]; ring⟩
    exact (Nat.pow_dvd_pow_iff (by norm_num)).mp this
  obtain ⟨t, rfl⟩ := hgk
  have hab : α * β = t ^ 2 := by
    have e : g * g * (α * β) = g * g * t ^ 2 := by rw [sq]; linear_combination hk
    exact Nat.eq_of_mul_eq_mul_left (by positivity) e
  have hunit : IsUnit (gcd α β) := by
    rw [show gcd α β = Nat.gcd α β from rfl, hcop]; exact isUnit_one
  obtain ⟨s, hs⟩ := exists_eq_pow_of_mul_eq_pow hunit hab
  have hunit' : IsUnit (gcd β α) := by
    rw [show gcd β α = Nat.gcd β α from rfl, Nat.Coprime.symm hcop]; exact isUnit_one
  obtain ⟨s', hs'⟩ := exists_eq_pow_of_mul_eq_pow hunit' (by rw [mul_comm]; exact hab)
  exact ⟨g, s, s', by rw [hs], by rw [hs']⟩

/-- Two decompositions with the same `a + b` and `a * b` (and `a ≤ b`, `c ≤ d`) coincide. -/
theorem eq_of_add_eq_of_mul_eq {a b c d : ℕ} (hab : a ≤ b) (hcd : c ≤ d) (hs : a + b = c + d)
    (hp : a * b = c * d) : a = c ∧ b = d := by
  have key : ((a : ℤ) - c) * ((a : ℤ) - d) = 0 := by
    have hs' : (a : ℤ) + b = c + d := by exact_mod_cast hs
    have hp' : (a : ℤ) * b = c * d := by exact_mod_cast hp
    linear_combination (a : ℤ) * hs' - hp'
  rcases mul_eq_zero.mp key with h | h
  · constructor <;> omega
  · constructor <;> omega

/-- **Theorem A.** Two crystal decompositions of the same `n` whose parameters `w, w'` have
`w * w'` a perfect square are equal. -/
theorem eq_of_isSquare_mul {a b c d u w u' w' : ℕ} (h : Params a b u w) (h' : Params c d u' w')
    (hn : a * b = c * d) (hsq : IsSquare (w * w')) : a = c ∧ b = d := by
  -- reduce to `w' ≤ w`
  wlog hle : w' ≤ w generalizing a b c d u w u' w'
  · have := this h' h hn.symm (by rwa [mul_comm]) (by omega)
    exact ⟨this.1.symm, this.2.symm⟩
  have hm : w * u * (u + 1) = w' * u' * (u' + 1) := by rw [← h.succ_eq', ← h'.succ_eq', hn]
  rcases eq_or_lt_of_le hle with heq | hlt
  · -- `w = w'`: then `u = u'`, so `a + b = c + d`
    subst heq
    have huu : u * (u + 1) = u' * (u' + 1) := by
      have : w' * (u * (u + 1)) = w' * (u' * (u' + 1)) := by linarith [hm]
      exact Nat.eq_of_mul_eq_mul_left h.w_pos this
    have hu : u = u' := by
      rcases lt_trichotomy u u' with hl | he | hg
      · have : u * (u + 1) < u' * (u' + 1) := Nat.mul_lt_mul'' hl (by omega)
        omega
      · exact he
      · have : u' * (u' + 1) < u * (u + 1) := Nat.mul_lt_mul'' hg (by omega)
        omega
    subst hu
    exact eq_of_add_eq_of_mul_eq h.le h'.le (by rw [h.eq_w, h'.eq_w]) hn
  · -- `w' < w`: contradiction
    exfalso
    have hwp := h.w_pos
    have hwp' := h'.w_pos
    obtain ⟨κ, s, t, hws, hwt⟩ := exists_sq_of_isSquare_mul hwp hwp' hsq
    have hκ : 0 < κ := by
      rcases Nat.eq_zero_or_pos κ with h0 | h0
      · rw [h0] at hws; omega
      · exact h0
    -- `u < u'`, since `u (u + 1) < u' (u' + 1)`
    have huu' : u < u' := by
      by_contra hge
      push Not at hge
      have h1 : u' * (u' + 1) ≤ u * (u + 1) := Nat.mul_le_mul hge (by omega)
      have h2 : w' * (u' * (u' + 1)) < w * (u * (u + 1)) := by
        calc w' * (u' * (u' + 1)) < w * (u' * (u' + 1)) :=
              Nat.mul_lt_mul_of_pos_right hlt (Nat.mul_pos h'.u_pos (Nat.succ_pos _))
          _ ≤ w * (u * (u + 1)) := Nat.mul_le_mul_left _ h1
      nlinarith [hm]
    -- `t < s`
    have hts : t < s := by
      by_contra hge
      push Not at hge
      have : κ * s ^ 2 ≤ κ * t ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hge 2)
      omega
    have ht1 : 1 ≤ t := by
      rcases Nat.eq_zero_or_pos t with h0 | h0
      · rw [h0] at hwt; omega
      · exact h0
    -- `A ^ 2 - A' ^ 2 = s ^ 2 - t ^ 2` with `A = s (2u + 1)`, `A' = t (2u' + 1)`
    have e1 := h.four_mul_add
    have e2 := h'.four_mul_add
    rw [hn] at e1
    have hA : (s * (2 * u + 1)) ^ 2 + t ^ 2 = (t * (2 * u' + 1)) ^ 2 + s ^ 2 := by
      have : κ * ((s * (2 * u + 1)) ^ 2 + t ^ 2) = κ * ((t * (2 * u' + 1)) ^ 2 + s ^ 2) := by
        rw [hws] at e1; rw [hwt] at e2
        nlinarith [e1, e2]
      exact Nat.eq_of_mul_eq_mul_left hκ this
    -- hence `A' < A`, so `A ≥ A' + 1` and `s ^ 2 - t ^ 2 ≥ 2 A' + 1`
    have hAA : t * (2 * u' + 1) < s * (2 * u + 1) := by
      by_contra hge
      push Not at hge
      have : (s * (2 * u + 1)) ^ 2 ≤ (t * (2 * u' + 1)) ^ 2 := Nat.pow_le_pow_left hge 2
      have : t ^ 2 < s ^ 2 := Nat.pow_lt_pow_left hts (by norm_num)
      omega
    have hsq' : (t * (2 * u' + 1) + 1) ^ 2 ≤ (s * (2 * u + 1)) ^ 2 := Nat.pow_le_pow_left hAA 2
    -- so `s ^ 2 ≥ 4 (u' + 1)`, hence `w ≥ 4 (u' + 1) > 4 (u + 1) > w`
    have hs2 : 4 * (u' + 1) ≤ s ^ 2 := by nlinarith
    have hw4 := h.w_lt
    have : s ^ 2 ≤ w := by rw [hws]; exact Nat.le_mul_of_pos_left _ hκ
    omega

end Crystal
