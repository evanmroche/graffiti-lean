import FormalConjectures.Arxiv.«2602.02349».IntegralBoxUniqueness
import Box.LowerBound
import Box.Lift

/-!
# Minimal-surface boxes are not unique in any dimension `k ≥ 3`

Starting from the two minimal boxes `1183 × 1617 × 1690` and `1274 × 1365 × 1859` of volume
`3232819590`, appending a prime edge larger than the volume (`Box.isMin_snoc`) produces two
minimal boxes in the next dimension. So for every `k ≥ 3` some volume has at least two sorted
minimal-surface boxes, stated here with the definitions of google-deepmind/formal-conjectures.
-/

open Arxiv.«2602.02349» Finset

namespace Box

theorem hs_three (g : Fin 3 → ℕ) : hs g = g 1 * g 2 + g 0 * g 2 + g 0 * g 1 := by
  have e0 : (univ : Finset (Fin 3)).erase 0 = {1, 2} := by decide
  have e1 : (univ : Finset (Fin 3)).erase 1 = {0, 2} := by decide
  have e2 : (univ : Finset (Fin 3)).erase 2 = {0, 1} := by decide
  simp [hs, Fin.sum_univ_three, e0, e1, e2]

theorem isMin_of_value {f : Fin 3 → ℕ} (hf : Adm 3232819590 f) (hv : hs f = 6644911) :
    IsMin 3232819590 f := by
  refine ⟨hf, fun g ⟨gpos, gmono, gprod⟩ => ?_⟩
  rw [Fin.prod_univ_three] at gprod
  have := lower_bound (gpos 0) (gmono (by decide : (0 : Fin 3) ≤ 1))
    (gmono (by decide : (1 : Fin 3) ≤ 2)) gprod
  rw [hv, hs_three]
  linarith

theorem adm_of_three {a b c : ℕ} (ha : 0 < a) (hab : a ≤ b) (hbc : b ≤ c) :
    Adm (a * b * c) ![a, b, c] := by
  refine ⟨fun i => by fin_cases i <;> (simp; omega), fun i j hij => ?_, by simp [Fin.prod_univ_three]⟩
  fin_cases i <;> fin_cases j <;> (simp_all [Fin.le_def]; try omega)

theorem isMin_one : IsMin 3232819590 ![1183, 1617, 1690] :=
  isMin_of_value (adm_of_three (a := 1183) (by norm_num) (by norm_num) (by norm_num))
    (by rw [hs_three]; rfl)

theorem isMin_two : IsMin 3232819590 ![1274, 1365, 1859] :=
  isMin_of_value (adm_of_three (a := 1274) (by norm_num) (by norm_num) (by norm_num))
    (by rw [hs_three]; rfl)

/-- In every dimension `k + 3` some volume has two different minimal boxes. -/
theorem exists_two_isMin (k : ℕ) :
    ∃ M : ℕ, ∃ f₁ f₂ : Fin (k + 3) → ℕ, f₁ ≠ f₂ ∧ IsMin M f₁ ∧ IsMin M f₂ := by
  induction k with
  | zero =>
    refine ⟨3232819590, ![1183, 1617, 1690], ![1274, 1365, 1859], ?_, isMin_one, isMin_two⟩
    intro h; have := congrFun h 0; simp at this
  | succ k ih =>
    obtain ⟨M, f₁, f₂, hne, h₁, h₂⟩ := ih
    obtain ⟨q, hqM, hq⟩ := Nat.exists_infinite_primes (M + 1)
    refine ⟨M * q, Fin.snoc f₁ q, Fin.snoc f₂ q, ?_, isMin_snoc hq hqM h₁, isMin_snoc hq hqM h₂⟩
    intro h
    apply hne
    have := congrArg Fin.init h
    simpa using this

-- Transfer to the definitions of formal-conjectures.

theorem isMinimizer_of_isMin {M k : ℕ} {f : Fin k → ℕ} (hf : IsMin M f) :
    ∃ hle : ∀ i, f i < M + 1, IsMinimizer (fun i => (⟨f i, hle i⟩ : Fin (M + 1))) := by
  obtain ⟨⟨fpos, fmono, fprod⟩, fmin⟩ := hf
  have hle : ∀ i, f i < M + 1 := fun i => Nat.lt_succ_of_le (fprod ▸ le_prod_of_pos fpos i)
  refine ⟨hle, ⟨fpos, fun i j hij => fmono hij, fprod⟩, fun e ⟨epos, emono, eprod⟩ => ?_⟩
  exact fmin (fun i => (e i : ℕ)) ⟨epos, fun i j hij => emono hij, eprod⟩

/-- **Minimal-surface boxes are not unique in any dimension `k ≥ 3`.** -/
theorem not_unique_of_three_le {k : ℕ} (hk : 3 ≤ k) :
    ∃ n : ℕ, 1 ≤ n ∧ ¬ ∃! d : SideTuple n k, IsMinimizer d := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 3 := ⟨k - 3, by omega⟩
  obtain ⟨M, f₁, f₂, hne, h₁, h₂⟩ := exists_two_isMin j
  have hM : 1 ≤ M := h₁.1.2.2 ▸ Finset.one_le_prod' (fun i _ => h₁.1.1 i)
  obtain ⟨hle₁, hd₁⟩ := isMinimizer_of_isMin h₁
  obtain ⟨hle₂, hd₂⟩ := isMinimizer_of_isMin h₂
  refine ⟨M, hM, fun ⟨d, _, huniq⟩ => hne ?_⟩
  have := (huniq _ hd₁).trans (huniq _ hd₂).symm
  funext i
  exact congrArg Fin.val (congrFun this i)

end Box
