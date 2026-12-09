import Wcg.Basic
import Wcg.K1Eq
import Wcg.Count

/-!
# Finite weak central groupoids with an element of out-degree one have order `2^m`

Main result: `WCG.card_eq_two_pow_of_outdeg_one`.
-/

namespace WCG

open Finset

variable {G : Type*} [Mul G] [Law G] [Fintype G] [DecidableEq G]

theorem k1_left {u : G} (hu : (outN u).card = 1) (x : G) : u * x = u * u :=
  Finset.card_le_one.1 hu.le _ (mem_outN.2 ⟨x, rfl⟩) _ (mem_outN.2 ⟨u, rfl⟩)

theorem k1_right {u : G} (hu : (outN u).card = 1) (x : G) : x * u = u * u := by
  obtain ⟨c, -, -, -, -, hio⟩ := degree_uniform u
  have hin : (inN u).card = 1 := hio ▸ hu
  exact Finset.card_le_one.1 hin.le _ (mem_inN.2 ⟨x, rfl⟩) _ (mem_inN.2 ⟨u, rfl⟩)

/-- The structure used by the machine-generated equational lemmas. -/
def thOf (u : G) (hu : (outN u).card = 1) : KBProof.Th G where
  mul := (· * ·)
  c_u := u
  c_h := u * u
  ax0 := fun x0 x1 x2 => (law x0 x1 x2).symm
  ax1 := fun x0 => k1_left hu x0
  ax2 := fun x0 => k1_right hu x0

/-- If `y * t = v` then `t` is a right multiple of `v`. -/
theorem out_of_lmul {y t v : G} (h : y * t = v) : ∃ s, v * s = t := by
  obtain ⟨Y, hY⟩ := (out_iff_in y v).1 ⟨t, h⟩
  refine ⟨t * Y, ?_⟩
  rw [← hY] at h
  exact (rotation Y v t).1 h

section Main

variable (u : G) (hu : (outN u).card = 1)

include hu in
theorem hl (x : G) : (u * u) * (x * (u * u)) = x := by
  have := law x u u
  rw [k1_left hu x] at this
  exact this.symm

include hu in
theorem hr (x : G) : ((u * u) * x) * (u * u) = x := by
  have := dual x u u
  rw [k1_right hu x] at this
  exact this.symm

include hu in
/-- `y → y * h` is a tight edge. -/
theorem tight (y S : G) : y * ((y * (u * u)) * S) = y * (u * u) := by
  have := law (y * (u * u)) (u * u) ((u * u) * S)
  rw [hl u hu y, hr u hu S] at this
  exact this.symm

include hu in
theorem deg_prod (y : G) :
    (outN y).card * (outN (y * (u * u))).card = Fintype.card G := by
  obtain ⟨c, -, hL, -, hcard, -⟩ := degree_uniform y
  have hyh : y * (u * u) ∈ outN y := mem_outN.2 ⟨u * u, rfl⟩
  have e : lfib y (y * (u * u)) = outN (y * (u * u)) := by
    ext t
    simp only [lfib, Finset.mem_filter, Finset.mem_univ, true_and, mem_outN]
    constructor
    · intro ht; exact out_of_lmul ht
    · rintro ⟨S, rfl⟩; exact tight u hu y S
  rw [hcard, ← hL _ hyh, e]

include hu in
theorem deg_sigma2 (x : G) :
    (outN (((x * (u * u)) * (u * u)))).card = (outN x).card := by
  have h1 := deg_prod u hu x
  have h2 := deg_prod u hu (x * (u * u))
  have hpos : 0 < (outN (x * (u * u))).card := Finset.card_pos.2 ⟨_, mem_outN.2 ⟨x, rfl⟩⟩
  have : (outN (x * (u * u))).card * (outN ((x * (u * u)) * (u * u))).card =
      (outN (x * (u * u))).card * (outN x).card := by
    rw [h2, mul_comm, h1]
  exact Nat.eq_of_mul_eq_mul_left hpos this

include hu in
/-- `x * G = G * σ²(x)`. -/
theorem out_eq_in (x : G) : outN x = inN ((x * (u * u)) * (u * u)) := by
  letI := thOf u hu
  have hsub : outN x ⊆ inN ((x * (u * u)) * (u * u)) := by
    intro w hw
    obtain ⟨s, rfl⟩ := mem_outN.1 hw
    have := @KBProof.T6 G (thOf u hu) x s
    exact mem_inN.2 ((out_iff_in (x * s) _).1 ⟨_, this⟩)
  refine Finset.eq_of_subset_of_card_le hsub ?_
  obtain ⟨c, -, -, -, -, hio⟩ := degree_uniform ((x * (u * u)) * (u * u))
  rw [← hio, deg_sigma2 u hu x]

include hu in
/-- Twisted commutativity: `x * σ²(y) = y * σ²(x)`. -/
theorem twisted_comm (x y : G) :
    x * ((y * (u * u)) * (u * u)) = y * ((x * (u * u)) * (u * u)) := by
  set h := u * u with hh
  -- symmetric core: `(h * m') * (m * h) = m'` where `m = x σ²y`, `m' = y σ²x`
  have core : ∀ x y : G, (h * (y * ((x * h) * h))) * ((x * ((y * h) * h)) * h) =
      y * ((x * h) * h) := by
    intro x y
    obtain ⟨s, hs⟩ : ∃ s, x * s = y * ((x * h) * h) := by
      have : y * ((x * h) * h) ∈ outN x := by
        rw [out_eq_in u hu x]; exact mem_inN.2 ⟨y, rfl⟩
      exact mem_outN.1 this
    have h6 : (y * ((x * h) * h)) * (((y * h) * h) * h) = (y * h) * h :=
      @KBProof.T6 G (thOf u hu) y ((x * h) * h)
    have h4 : (h * (x * ((x * s) * (((y * h) * h) * h)))) * s = x * s :=
      @KBProof.T4 G (thOf u hu) x s (((y * h) * h) * h)
    rw [hs, h6, ← hs] at h4
    -- now `h4 : (h * (x * σ²y)) * s = x * s`
    have j1 : (h * ((h * (x * ((y * h) * h))) * ((h * s) * h))) * ((x * ((y * h) * h)) * h) =
        (h * (x * ((y * h) * h))) * ((h * s) * h) :=
      @KBProof.J1 G (thOf u hu) (x * ((y * h) * h)) (h * s)
    rw [hr u hu s, h4, hs] at j1
    exact j1
  have c1 : (h * (y * ((x * h) * h))) * ((x * ((y * h) * h)) * h) = y * ((x * h) * h) := core x y
  have c2 : (h * (x * ((y * h) * h))) * ((y * ((x * h) * h)) * h) = x * ((y * h) * h) := core y x
  have j2 : (h * (x * ((y * h) * h))) *
      (((h * (y * ((x * h) * h))) * ((x * ((y * h) * h)) * h)) * h) =
      (h * (y * ((x * h) * h))) * ((x * ((y * h) * h)) * h) :=
    @KBProof.J2 G (thOf u hu) (x * ((y * h) * h)) (y * ((x * h) * h))
  rw [c1, c2] at j2
  exact j2

/-- The join `a ∨ b = (h * a) * (b * h)`. -/
def join (a b : G) : G := ((u * u) * a) * (b * (u * u))

include hu in
theorem join_comm (a b : G) : join u a b = join u b a := by
  have := twisted_comm u hu ((u * u) * a) ((u * u) * b)
  simp only [join]
  rw [hr u hu b, hr u hu a] at this
  exact this

include hu in
theorem join_idem (a : G) : join u a a = a := by
  have := law a (u * u) u
  rw [k1_left hu (u * u)] at this
  exact this.symm

include hu in
theorem join_bot (y : G) : join u u y = y := by
  simp only [join]
  rw [k1_right hu (u * u)]
  exact hl u hu y

include hu in
theorem join_assoc (a b c : G) : join u (join u a b) c = join u a (join u b c) := by
  letI := thOf u hu
  have hTC : ∀ x0 x1 : G, x0 * ((x1 * (u * u)) * (u * u)) = x1 * ((x0 * (u * u)) * (u * u)) :=
    fun x0 x1 => twisted_comm u hu x0 x1
  exact @KBProof.ASSOC G (thOf u hu) hTC a b c

include hu in
theorem join_fibres (c t₁ t₂ : G) (h₁ : ∃ y, join u c y = t₁) (h₂ : ∃ y, join u c y = t₂) :
    (univ.filter (fun y => join u c y = t₁)).card =
      (univ.filter (fun y => join u c y = t₂)).card := by
  -- `join c y = L_{hc}(σ y)` and `σ` is a bijection
  have hcard : ∀ t, (univ.filter (fun y => join u c y = t)).card = (lfib ((u * u) * c) t).card := by
    intro t
    refine Finset.card_nbij' (fun y => y * (u * u)) (fun z => (u * u) * z) ?_ ?_ ?_ ?_
    · intro y hy
      simp only [lfib, coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hy ⊢
      simpa [join] using hy
    · intro z hz
      simp only [lfib, coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hz ⊢
      simp only [join]; rw [hr u hu z]; exact hz
    · intro y _; exact hl u hu y
    · intro z _; exact hr u hu z
  obtain ⟨cc, -, hL, -, -, -⟩ := degree_uniform ((u * u) * c)
  obtain ⟨y₁, hy₁⟩ := h₁
  obtain ⟨y₂, hy₂⟩ := h₂
  rw [hcard, hcard, hL t₁ (mem_outN.2 ⟨_, hy₁⟩), hL t₂ (mem_outN.2 ⟨_, hy₂⟩)]

end Main

/-- **Theorem.** A finite weak central groupoid containing an element `u` with `|u * G| = 1` has
order a power of two. -/
theorem card_eq_two_pow_of_outdeg_one (u : G) (hu : (outN u).card = 1) :
    ∃ m, Fintype.card G = 2 ^ m := by
  have := card_two_pow (join u) (join_comm u hu) (join_assoc u hu) (join_idem u hu)
    (Fintype.card G) univ (by simp) u (mem_univ u) (fun y _ => join_bot u hu y)
    (fun _ _ _ _ => mem_univ _)
    (fun c _ t₁ t₂ h₁ h₂ => by
      obtain ⟨y₁, -, hy₁⟩ := h₁
      obtain ⟨y₂, -, hy₂⟩ := h₂
      exact join_fibres u hu c t₁ t₂ ⟨y₁, hy₁⟩ ⟨y₂, hy₂⟩)
  simpa using this

end WCG
