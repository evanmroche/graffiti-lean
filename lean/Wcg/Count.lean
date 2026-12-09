import Mathlib

/-!
# A counting lemma for finite join-semilattices

Let `j` be a commutative, associative, idempotent operation on a finite set `A` with a bottom
element `b` (`j b y = y`). If for every `c ∈ A` all nonempty fibres of `y ↦ j c y` on `A` have the
same size, then `|A|` is a power of two.

Proof: pick an atom `a`. The fibre of `j a` over `a` is `{b, a}`, so every fibre of `j a` has two
elements and `|A| = 2 |↑a|`, where `↑a = {t | j a t = t}`. The set `↑a` again satisfies the
hypotheses, with bottom `a`.
-/

namespace WCG

open Finset

variable {S : Type*} [DecidableEq S] (j : S → S → S)

theorem card_two_pow (hc : ∀ x y, j x y = j y x) (ha : ∀ x y z, j (j x y) z = j x (j y z))
    (hi : ∀ x, j x x = x) :
    ∀ (n : ℕ) (A : Finset S), A.card = n → ∀ b ∈ A, (∀ y ∈ A, j b y = y) →
    (∀ x ∈ A, ∀ y ∈ A, j x y ∈ A) →
    (∀ c ∈ A, ∀ t₁ t₂, (∃ y ∈ A, j c y = t₁) → (∃ y ∈ A, j c y = t₂) →
        (A.filter (fun y => j c y = t₁)).card = (A.filter (fun y => j c y = t₂)).card) →
    ∃ m, A.card = 2 ^ m := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro A hA b hb hbot hclos hunif
  by_cases hsingle : A.erase b = ∅
  · refine ⟨0, ?_⟩
    have : A = {b} := by
      ext x; constructor
      · intro hx
        by_contra hxb
        have : x ∈ A.erase b := Finset.mem_erase.2 ⟨by simpa using hxb, hx⟩
        rw [hsingle] at this; simp at this
      · intro hx; rw [Finset.mem_singleton] at hx; rw [hx]; exact hb
    rw [this]; simp
  -- choose an atom `a`: an element of `A.erase b` with the fewest elements below it
  have hne : (A.erase b).Nonempty := Finset.nonempty_iff_ne_empty.2 hsingle
  obtain ⟨a, haA, hamin⟩ := Finset.exists_min_image (A.erase b)
    (fun x => (A.filter (fun y => j y x = x)).card) hne
  have haA' : a ∈ A := Finset.mem_of_mem_erase haA
  have hab : a ≠ b := Finset.ne_of_mem_erase haA
  -- the elements below `a` are exactly `b` and `a`
  have hdown : A.filter (fun y => j a y = a) = {b, a} := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hyA, hy⟩
      by_contra hcon
      push Not at hcon
      obtain ⟨hyb, hya⟩ := hcon
      have hyE : y ∈ A.erase b := Finset.mem_erase.2 ⟨hyb, hyA⟩
      have hle := hamin y hyE
      -- everything below `y` is below `a`, and `a` is not below `y`
      have hsub : A.filter (fun z => j z y = y) ⊂ A.filter (fun z => j z a = a) := by
        rw [Finset.ssubset_iff_of_subset]
        · refine ⟨a, ?_, ?_⟩
          · simp only [Finset.mem_filter]; exact ⟨haA', hi a⟩
          · simp only [Finset.mem_filter, not_and]
            intro _ hay
            exact hya (hay.symm.trans hy)
        · intro z hz
          simp only [Finset.mem_filter] at hz ⊢
          refine ⟨hz.1, ?_⟩
          have hy' : j y a = a := by rw [hc]; exact hy
          calc j z a = j z (j y a) := by rw [hy']
            _ = j (j z y) a := by rw [ha]
            _ = a := by rw [hz.2, hy']
      exact absurd (Finset.card_lt_card hsub) (not_lt.2 hle)
    · rintro (rfl | rfl)
      · exact ⟨hb, by rw [hc]; exact hbot a haA'⟩
      · exact ⟨haA', hi y⟩
  -- the up-set of `a`
  set A' := A.filter (fun t => j a t = t) with hA'
  have hA'sub : A' ⊆ A := Finset.filter_subset _ _
  have himg : ∀ y ∈ A, j a y ∈ A' := by
    intro y hy
    simp only [hA', Finset.mem_filter]
    exact ⟨hclos a haA' y hy, by rw [← ha, hi]⟩
  -- every fibre of `j a` on `A` has two elements
  have hfib2 : ∀ t ∈ A', (A.filter (fun y => j a y = t)).card = 2 := by
    intro t ht
    have ht' : j a t = t := (Finset.mem_filter.1 ht).2
    have e := hunif a haA' t a ⟨t, hA'sub ht, ht'⟩ ⟨a, haA', hi a⟩
    rw [e, hdown, Finset.card_pair hab.symm]
  have hcardA : A.card = 2 * A'.card := by
    have := Finset.card_eq_sum_card_fiberwise (s := A) (t := A') (f := fun y => j a y) himg
    rw [this, Finset.sum_congr rfl hfib2, Finset.sum_const, smul_eq_mul, mul_comm]
  have hbA' : b ∉ A' := by
    simp only [hA', Finset.mem_filter, not_and]
    intro _ h
    apply hab
    rw [← hbot a haA', hc, h]
  have hlt : A'.card < n := by
    rw [← hA]; exact Finset.card_lt_card ⟨hA'sub, fun h => hbA' (h hb)⟩
  have haA'm : a ∈ A' := by
    simp only [hA', Finset.mem_filter]; exact ⟨haA', hi a⟩
  obtain ⟨m, hm⟩ := ih A'.card hlt A' rfl a haA'm
    (fun y hy => (Finset.mem_filter.1 hy).2)
    (fun x hx y hy => by
      simp only [hA', Finset.mem_filter] at hx hy ⊢
      exact ⟨hclos x hx.1 y hy.1, by rw [← ha, hx.2]⟩)
    (by
      intro c hcA' t₁ t₂ h₁ h₂
      have hcA : c ∈ A := hA'sub hcA'
      have hca : j c a = c := by rw [hc]; exact (Finset.mem_filter.1 hcA').2
      -- fibres over `A` are twice the fibres over `A'`
      have key : ∀ t, (∃ y ∈ A', j c y = t) →
          (A.filter (fun y => j c y = t)).card = 2 * (A'.filter (fun y => j c y = t)).card := by
        intro t _
        have hmaps : ∀ y ∈ A.filter (fun y => j c y = t),
            j a y ∈ A'.filter (fun y => j c y = t) := by
          intro y hy
          simp only [Finset.mem_filter] at hy ⊢
          refine ⟨himg y hy.1, ?_⟩
          rw [← ha, hca]; exact hy.2
        have := Finset.card_eq_sum_card_fiberwise (f := fun y => j a y) hmaps
        rw [this, Finset.sum_congr rfl (g := fun _ => 2), Finset.sum_const, smul_eq_mul, mul_comm]
        intro y' hy'
        have hy'A' : y' ∈ A' := Finset.mem_of_mem_filter _ hy'
        have hy't : j c y' = t := (Finset.mem_filter.1 hy').2
        rw [← hfib2 y' hy'A']
        congr 1
        ext y
        simp only [Finset.mem_filter]
        constructor
        · rintro ⟨⟨hyA, _⟩, hy⟩; exact ⟨hyA, hy⟩
        · rintro ⟨hyA, hy⟩
          refine ⟨⟨hyA, ?_⟩, hy⟩
          rw [← hy't, ← hy, ← ha, hca]
      have e1 := key t₁ h₁
      have e2 := key t₂ h₂
      obtain ⟨y₁, hy₁, hy₁t⟩ := h₁
      obtain ⟨y₂, hy₂, hy₂t⟩ := h₂
      have eA := hunif c hcA t₁ t₂ ⟨y₁, hA'sub hy₁, hy₁t⟩ ⟨y₂, hA'sub hy₂, hy₂t⟩
      rw [e1, e2] at eA
      omega)
  exact ⟨m + 1, by rw [hcardA, hm, pow_succ, mul_comm]⟩

end WCG
