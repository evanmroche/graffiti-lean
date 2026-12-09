import Mathlib

/-!
# Weak central groupoids: basic theory and degree uniformity

A weak central groupoid is a magma satisfying `x = (y * x) * (x * (z * y))` (ETP equation 1485).

* `dual`: the dual law `x = ((y * z) * x) * (x * y)` (equation 2162).
* `out_iff_in`: `y ∈ x * G ↔ x ∈ G * y`.
* `rotation`, `rotation'`: `(y * v) * b = v ↔ v * (b * y) = b` and its mirror image.
* `common_right`, `common_left`: the common-neighbour lemma and its mirror image.
* `degree_uniform`: for finite `G` and every `m`, `|m * G| = |G * m|`, and every fibre of
  `t ↦ m * t` over a point of `m * G` has `|G| / |m * G|` elements.
-/

namespace WCG

open Finset

class Law (G : Type*) [Mul G] : Prop where
  law : ∀ x y z : G, x = (y * x) * (x * (z * y))

section Algebra

variable {G : Type*} [Mul G] [Law G]

theorem law (x y z : G) : x = (y * x) * (x * (z * y)) := Law.law x y z

/-- Every element is a product. -/
theorem exists_mul (z : G) : ∃ a b : G, a * b = z := ⟨z * z, z * (z * z), (law z z z).symm⟩

/-- The dual law (equation 2162). -/
theorem dual (x y z : G) : x = ((y * z) * x) * (x * y) := by
  obtain ⟨Z, Y, hz⟩ := exists_mul z
  have h1 : y = (Y * y) * (y * z) := by
    have := law y Y Z
    rwa [hz] at this
  have h2 := law x (y * z) (Y * y)
  rwa [← h1] at h2

/-- `y` is a right multiple of `x` iff `x` is a left multiple of `y`. -/
theorem out_iff_in (x y : G) : (∃ t, x * t = y) ↔ (∃ s, s * y = x) := by
  constructor
  · rintro ⟨t, rfl⟩
    obtain ⟨z₁, z₂, hz⟩ := exists_mul t
    refine ⟨z₂ * x, ?_⟩
    have := law x z₂ z₁
    rw [hz] at this
    exact this.symm
  · rintro ⟨s, rfl⟩
    obtain ⟨a, b, hab⟩ := exists_mul s
    refine ⟨y * a, ?_⟩
    have := dual y a b
    rw [hab] at this
    exact this.symm

/-- Rotation identity. -/
theorem rotation (y v b : G) : (y * v) * b = v ↔ v * (b * y) = b := by
  constructor
  · intro h
    obtain ⟨Z, hZ⟩ : ∃ Z, Z * (y * v) = y := (out_iff_in y (y * v)).1 ⟨v, rfl⟩
    have := law b (y * v) Z
    rw [h, hZ] at this
    exact this.symm
  · intro h
    obtain ⟨Z, hZ⟩ : ∃ Z, (b * y) * Z = y := (out_iff_in (b * y) y).2 ⟨b, rfl⟩
    have := dual v (b * y) Z
    rw [hZ, h] at this
    exact this.symm

/-- Mirror image of the rotation identity. -/
theorem rotation' (s a b : G) : s * (a * b) = a ↔ (b * s) * a = s := by
  constructor
  · intro h
    obtain ⟨Z, hZ⟩ : ∃ Z, (a * b) * Z = b := (out_iff_in (a * b) b).2 ⟨a, rfl⟩
    have := dual s (a * b) Z
    rw [hZ, h] at this
    exact this.symm
  · intro h
    obtain ⟨Z, hZ⟩ : ∃ Z, Z * (b * s) = b := (out_iff_in b (b * s)).1 ⟨s, rfl⟩
    have := law a (b * s) Z
    rw [hZ, h] at this
    exact this.symm

/-- Common-neighbour lemma: two in-neighbours of `m` have a common partner. -/
theorem common_right {m a a' : G} (ha : ∃ y, y * m = a) (ha' : ∃ x₀, a' * x₀ = m) :
    ∃ b, a * b = m ∧ a' * b = m := by
  obtain ⟨y, rfl⟩ := ha
  obtain ⟨x₀, hx₀⟩ := ha'
  refine ⟨m * (x₀ * y), (law m y x₀).symm, ?_⟩
  have h1 : (x₀ * y) * a' * m = a' := by
    have := dual a' x₀ y
    rw [hx₀] at this
    exact this.symm
  have h2 := dual m (x₀ * y) a'
  rw [h1] at h2
  exact h2.symm

/-- Mirror image of the common-neighbour lemma. -/
theorem common_left {m b b' : G} (hb : ∃ y, m * y = b) (hb' : ∃ x₀, x₀ * b' = m) :
    ∃ a, a * b = m ∧ a * b' = m := by
  obtain ⟨y, rfl⟩ := hb
  obtain ⟨x₀, hx₀⟩ := hb'
  refine ⟨(y * x₀) * m, (dual m y x₀).symm, ?_⟩
  have h1 : m * (b' * (y * x₀)) = b' := by
    have := law b' x₀ y
    rw [hx₀] at this
    exact this.symm
  have h2 := law m (y * x₀) b'
  rw [h1] at h2
  exact h2.symm

end Algebra

section Counting

set_option linter.unusedSectionVars false

variable {G : Type*} [Mul G] [Law G] [Fintype G] [DecidableEq G]

/-- `m * G`. -/
def outN (m : G) : Finset G := univ.image (fun t => m * t)
/-- `G * m`. -/
def inN (m : G) : Finset G := univ.image (fun t => t * m)
/-- The fibre of `t ↦ m * t` over `v`. -/
def lfib (m v : G) : Finset G := univ.filter (fun t => m * t = v)
/-- The fibre of `t ↦ t * m` over `a`. -/
def rfib (m a : G) : Finset G := univ.filter (fun t => t * m = a)

theorem mem_outN {m v : G} : v ∈ outN m ↔ ∃ t, m * t = v := by simp [outN]
theorem mem_inN {m a : G} : a ∈ inN m ↔ ∃ t, t * m = a := by simp [inN]

/-- Bhavik Mehta's observation: if `a * b = m` then the fibre of `L_m` over `b` and the fibre of
`R_m` over `a` have the same size. -/
theorem card_lfib_eq_card_rfib {a b : G} : (lfib (a * b) b).card = (rfib (a * b) a).card := by
  refine Finset.card_nbij' (fun t => t * a) (fun s => b * s) ?_ ?_ ?_ ?_
  · intro t ht
    simp only [lfib, rfib, coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at ht ⊢
    have h1 : b * (t * a) = t := (rotation a b t).1 ht
    exact (rotation' (t * a) a b).2 (by rw [h1])
  · intro s hs
    simp only [lfib, rfib, coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hs ⊢
    have h1 : (b * s) * a = s := (rotation' s a b).1 hs
    exact (rotation a b (b * s)).2 (by rw [h1])
  · intro t ht
    simp only [lfib, coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at ht
    exact (rotation a b t).1 ht
  · intro s hs
    simp only [rfib, coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hs
    exact (rotation' s a b).1 hs

theorem in_of_mul {a b m : G} (h : a * b = m) : a ∈ inN m :=
  mem_inN.2 ((out_iff_in a m).1 ⟨b, h⟩)

theorem out_of_mul {a b m : G} (h : a * b = m) : b ∈ outN m :=
  mem_outN.2 ((out_iff_in m b).2 ⟨a, h⟩)

/-- Fibres of `R_m` over `G * m` all have the same size. -/
theorem rfib_const {m a a' : G} (ha : a ∈ inN m) (ha' : a' ∈ inN m) :
    (rfib m a).card = (rfib m a').card := by
  obtain ⟨x₀, hx₀⟩ := (out_iff_in a' m).2 (mem_inN.1 ha')
  obtain ⟨b, hab, ha'b⟩ := common_right (mem_inN.1 ha) ⟨x₀, hx₀⟩
  have e1 : (rfib m a).card = (lfib m b).card := by
    rw [← hab]; exact card_lfib_eq_card_rfib.symm
  have e2 : (lfib m b).card = (rfib m a').card := by
    conv_lhs => rw [← ha'b]
    rw [card_lfib_eq_card_rfib, ha'b]
  exact e1.trans e2

/-- Fibres of `L_m` over `m * G` have the same size as fibres of `R_m` over `G * m`. -/
theorem lfib_eq_rfib {m b : G} (hb : b ∈ outN m) : ∃ a ∈ inN m, (lfib m b).card = (rfib m a).card := by
  obtain ⟨x₀, hx₀⟩ := (out_iff_in m b).1 (mem_outN.1 hb)
  obtain ⟨a, hab, -⟩ := common_left (mem_outN.1 hb) ⟨x₀, hx₀⟩
  refine ⟨a, in_of_mul hab, ?_⟩
  conv_lhs => rw [← hab]
  rw [card_lfib_eq_card_rfib, hab]

theorem card_eq_out_mul (m : G) (c : ℕ) (hc : ∀ b ∈ outN m, (lfib m b).card = c) :
    Fintype.card G = (outN m).card * c := by
  have := Finset.card_eq_sum_card_fiberwise (s := (univ : Finset G)) (t := outN m)
    (f := fun t => m * t) (by intro x _; exact mem_outN.2 ⟨x, rfl⟩)
  rw [Finset.card_univ] at this
  rw [this, Finset.sum_congr rfl (fun b hb => by
    show (univ.filter (fun t => m * t = b)).card = c
    exact hc b hb), Finset.sum_const, smul_eq_mul]

theorem card_eq_in_mul (m : G) (c : ℕ) (hc : ∀ a ∈ inN m, (rfib m a).card = c) :
    Fintype.card G = (inN m).card * c := by
  have := Finset.card_eq_sum_card_fiberwise (s := (univ : Finset G)) (t := inN m)
    (f := fun t => t * m) (by intro x _; exact mem_inN.2 ⟨x, rfl⟩)
  rw [Finset.card_univ] at this
  rw [this, Finset.sum_congr rfl (fun a ha => by
    show (univ.filter (fun t => t * m = a)).card = c
    exact hc a ha), Finset.sum_const, smul_eq_mul]

/-- **Degree uniformity.** For every `m`, `|m * G| = |G * m|`, and every fibre of `t ↦ m * t`
over `m * G` has size `c` with `|m * G| * c = |G|`. -/
theorem degree_uniform (m : G) : ∃ c : ℕ, 0 < c ∧
    (∀ b ∈ outN m, (lfib m b).card = c) ∧ (∀ a ∈ inN m, (rfib m a).card = c) ∧
    Fintype.card G = (outN m).card * c ∧ (outN m).card = (inN m).card := by
  have hm : m * m ∈ inN m := mem_inN.2 ⟨m, rfl⟩
  set c := (rfib m (m * m)).card with hcdef
  have hR : ∀ a ∈ inN m, (rfib m a).card = c := fun a ha => rfib_const ha hm
  have hL : ∀ b ∈ outN m, (lfib m b).card = c := by
    intro b hb
    obtain ⟨a, ha, e⟩ := lfib_eq_rfib hb
    rw [e, hR a ha]
  have hpos : 0 < c := by
    rw [hcdef]
    exact Finset.card_pos.2 ⟨m, by simp [rfib]⟩
  have h1 := card_eq_out_mul m c hL
  have h2 := card_eq_in_mul m c hR
  refine ⟨c, hpos, hL, hR, h1, ?_⟩
  have : (outN m).card * c = (inN m).card * c := h1.symm.trans h2
  exact Nat.eq_of_mul_eq_mul_right hpos this

end Counting

end WCG
