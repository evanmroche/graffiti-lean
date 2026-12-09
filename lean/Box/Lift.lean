import Mathlib

/-!
# Appending a large prime edge preserves minimal boxes

For `f : Fin k → ℕ` let `hs f = ∑ i, ∏ j ≠ i, f j` (half the surface of the box `f`).
If `q` is prime and `q > M`, the minimal sorted boxes of volume `M * q` in dimension `k + 1`
include `Fin.snoc f q` for every minimal sorted box `f` of volume `M` in dimension `k`.
-/

namespace Box

open Finset

/-- Half the surface of the box with edges `f`. -/
def hs {k : ℕ} (f : Fin k → ℕ) : ℕ := ∑ i, ∏ j ∈ univ.erase i, f j

/-- `f` is a sorted box of volume `M` with positive edges. -/
def Adm (M : ℕ) {k : ℕ} (f : Fin k → ℕ) : Prop := (∀ i, 0 < f i) ∧ Monotone f ∧ ∏ i, f i = M

/-- `f` is a sorted box of volume `M` of least surface. -/
def IsMin (M : ℕ) {k : ℕ} (f : Fin k → ℕ) : Prop := Adm M f ∧ ∀ g : Fin k → ℕ, Adm M g → hs f ≤ hs g

theorem prod_erase_eq {k : ℕ} (f : Fin k → ℕ) (i : Fin k) :
    ∏ j ∈ univ.erase i, f j = ∏ j, Function.update f i 1 j := by
  rw [Finset.prod_update_of_mem (mem_univ i), one_mul, Finset.sdiff_singleton_eq_erase]

theorem prod_snoc {k : ℕ} (f : Fin k → ℕ) (x : ℕ) : ∏ j, (Fin.snoc f x : Fin (k + 1) → ℕ) j = (∏ j, f j) * x := by
  rw [Fin.prod_univ_castSucc]; simp

/-- `hs (snoc f x) = ∏ f + x * hs f`. -/
theorem hs_snoc {k : ℕ} (f : Fin k → ℕ) (x : ℕ) : hs (Fin.snoc f x : Fin (k + 1) → ℕ) = (∏ j, f j) + x * hs f := by
  unfold hs
  simp_rw [prod_erase_eq]
  rw [Fin.sum_univ_castSucc, Finset.mul_sum]
  have h1 : ∀ i : Fin k, ∏ j, Function.update (Fin.snoc f x : Fin (k + 1) → ℕ) (Fin.castSucc i) 1 j =
      x * ∏ j, Function.update f i 1 j := by
    intro i
    rw [← Fin.snoc_update, prod_snoc, mul_comm]
  have h2 : ∏ j, Function.update (Fin.snoc f x : Fin (k + 1) → ℕ) (Fin.last k) 1 j = ∏ j, f j := by
    rw [Fin.update_snoc_last, prod_snoc, mul_one]
  simp_rw [h1, h2]
  ring

theorem le_prod_of_pos {k : ℕ} {f : Fin k → ℕ} (hpos : ∀ i, 0 < f i) (i : Fin k) : f i ≤ ∏ j, f j :=
  Finset.single_le_prod' (fun j _ => hpos j) (mem_univ i)

/-- Two different edges multiply to at most the volume. -/
theorem mul_le_prod_of_pos {k : ℕ} {f : Fin k → ℕ} (hpos : ∀ i, 0 < f i) {i j : Fin k} (hij : i ≠ j) :
    f i * f j ≤ ∏ l, f l := by
  rw [← Finset.prod_pair hij]
  exact Finset.prod_le_prod_of_subset_of_one_le' (subset_univ _) (fun l _ _ => hpos l)

theorem monotone_snoc {k : ℕ} {f : Fin k → ℕ} {x : ℕ} (hf : Monotone f) (hx : ∀ i, f i ≤ x) :
    Monotone (Fin.snoc f x : Fin (k + 1) → ℕ) := by
  intro i j hij
  induction j using Fin.lastCases with
  | last => induction i using Fin.lastCases with
    | last => simp
    | cast i => simpa using hx i
  | cast j =>
    induction i using Fin.lastCases with
    | last => exact absurd hij (by simp [Fin.le_def])
    | cast i => simpa using hf (by simpa using hij)

theorem monotone_init {k : ℕ} {g : Fin (k + 1) → ℕ} (hg : Monotone g) : Monotone (Fin.init g) :=
  fun _ _ h => hg (Fin.castSucc_le_castSucc_iff.mpr h)

theorem init_le_last {k : ℕ} {g : Fin (k + 1) → ℕ} (hg : Monotone g) (i : Fin k) : Fin.init g i ≤ g (Fin.last k) :=
  hg (Fin.le_last _)

/-- Multiplying the largest edge of a sorted box by `s ≥ 1` multiplies its half-surface by at
most `s`, with a loss of at least `s - 1`. -/
theorem hs_scale_last {k : ℕ} {h : Fin (k + 1) → ℕ} (hpos : ∀ i, 0 < h i) {s : ℕ} (hs1 : 1 ≤ s) :
    hs (Fin.snoc (Fin.init h) (h (Fin.last k) * s) : Fin (k + 1) → ℕ) + (s - 1) ≤ s * hs h := by
  conv_rhs => rw [← Fin.snoc_init_self h]
  rw [hs_snoc, hs_snoc]
  have hp : 1 ≤ ∏ j, Fin.init h j := Finset.one_le_prod' (fun j _ => hpos _)
  obtain ⟨t, rfl⟩ : ∃ t, s = t + 1 := ⟨s - 1, by omega⟩
  have : t * 1 ≤ t * ∏ j, Fin.init h j := Nat.mul_le_mul_left _ hp
  have e : (t + 1) * ((∏ j, Fin.init h j) + h (Fin.last k) * hs (Fin.init h)) =
      (∏ j, Fin.init h j) + h (Fin.last k) * (t + 1) * hs (Fin.init h) + t * ∏ j, Fin.init h j := by
    ring
  simp only [Nat.add_sub_cancel]
  omega

/-- **Lifting.** If `q` is a prime with `M < q`, then appending the edge `q` to a minimal box of
volume `M` gives a minimal box of volume `M * q`. -/
theorem isMin_snoc {M k : ℕ} {q : ℕ} (hq : q.Prime) (hMq : M < q) {f : Fin (k + 1) → ℕ}
    (hf : IsMin M f) : IsMin (M * q) (Fin.snoc f q : Fin (k + 2) → ℕ) := by
  obtain ⟨⟨fpos, fmono, fprod⟩, fmin⟩ := hf
  have fle : ∀ i, f i ≤ q := fun i => (fprod ▸ le_prod_of_pos fpos i).trans hMq.le
  refine ⟨⟨?_, monotone_snoc fmono fle, by rw [prod_snoc, fprod]⟩, ?_⟩
  · intro i
    induction i using Fin.lastCases with
    | last => simpa using hq.pos
    | cast i => simpa using fpos i
  intro g ⟨gpos, gmono, gprod⟩
  have hM : 1 ≤ M := fprod ▸ Finset.one_le_prod' (fun i _ => fpos i)
  -- write `g = snoc h t`
  obtain ⟨h, t, rfl⟩ : ∃ h t, g = Fin.snoc h t :=
    ⟨Fin.init g, g (Fin.last _), (Fin.snoc_init_self g).symm⟩
  have hpos : ∀ i, 0 < h i := fun i => by simpa using gpos (Fin.castSucc i)
  have hmono : Monotone h := by simpa using monotone_init gmono
  have hlast : ∀ i, h i ≤ t := fun i => by simpa using init_le_last gmono i
  have hprod : (∏ j, h j) * t = M * q := by rw [← prod_snoc, gprod]
  rw [hs_snoc, hs_snoc, fprod]
  -- `q` divides the last edge
  have hqt : q ∣ t := by
    rcases (Nat.Prime.dvd_mul hq).mp (hprod ▸ dvd_mul_left q M) with hd | hd
    · exfalso
      obtain ⟨i, -, hi⟩ := (Prime.dvd_finsetProd_iff hq.prime _).mp hd
      have hqi : q ≤ h i := Nat.le_of_dvd (hpos i) hi
      have h2 := mul_le_prod_of_pos gpos (Fin.castSucc_ne_last i)
      rw [gprod] at h2
      simp only [Fin.snoc_castSucc, Fin.snoc_last] at h2
      have : q * q ≤ h i * t := Nat.mul_le_mul hqi (hqi.trans (hlast i))
      have : M * q < q * q := Nat.mul_lt_mul_of_pos_right hMq hq.pos
      omega
    · exact hd
  obtain ⟨s, rfl⟩ := hqt
  have hs0 : 0 < s := by
    rcases Nat.eq_zero_or_pos s with rfl | h0
    · simp at hprod; rcases hprod with h0 | h0 <;> [omega; exact absurd h0 hq.ne_zero]
    · exact h0
  have hprod' : (∏ j, h j) * s = M := by
    have : ((∏ j, h j) * s) * q = M * q := by rw [← hprod]; ring
    exact Nat.eq_of_mul_eq_mul_right hq.pos this
  rcases Nat.lt_or_ge 1 s with hs1 | hs1
  · -- `s ≥ 2`: scaling the largest edge of `h` by `s` gives a box of volume `M`
    set h' : Fin (k + 1) → ℕ := Fin.snoc (Fin.init h) (h (Fin.last k) * s) with hh'
    have h'adm : Adm M h' := by
      refine ⟨?_, ?_, ?_⟩
      · intro i
        induction i using Fin.lastCases with
        | last => simpa [hh'] using Nat.mul_pos (hpos _) hs0
        | cast i => simp only [hh', Fin.snoc_castSucc]; exact hpos _
      · refine monotone_snoc (monotone_init hmono) (fun i => ?_)
        exact (init_le_last hmono i).trans (Nat.le_mul_of_pos_right _ hs0)
      · rw [hh', prod_snoc, ← hprod']
        conv_rhs => rw [← Fin.snoc_init_self h, prod_snoc]
        ring
    have key : hs h' + (s - 1) ≤ s * hs h := hs_scale_last hpos hs0
    have hfh' := fmin h' h'adm
    have : q * (hs f + 1) ≤ q * s * hs h := by
      rw [mul_assoc]; exact Nat.mul_le_mul_left q (by omega)
    nlinarith
  · -- `s = 1`: then `h` itself is a box of volume `M`
    have hs1' : s = 1 := by omega
    subst hs1'
    have hadm : Adm M h := ⟨hpos, hmono, by simpa using hprod'⟩
    have := fmin h hadm
    simp only [mul_one] at hprod' ⊢
    rw [hprod']
    exact Nat.add_le_add_left (Nat.mul_le_mul_left q this) M

end Box
