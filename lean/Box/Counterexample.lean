import FormalConjectures.Arxiv.«2602.02349».IntegralBoxUniqueness
import Box.LowerBound

/-!
# The minimum-surface box of volume 3232819590 is not unique

Rotgé and Tenenbaum (*On integral boxes of minimal surface*, J. Number Theory 289 (2026),
arXiv:2602.02349) ask whether the sorted edge lengths of an integral box of volume `n` and minimal
surface are unique; they prove it for `k = 2` and report numerical evidence for `k ∈ {3, 4, 5}`,
`n ≤ 10⁸`. In dimension `k = 3` the answer is no: the boxes `1183 × 1617 × 1690` and
`1274 × 1365 × 1859` both have volume `3232819590 = 2 · 3 · 5 · 7³ · 11 · 13⁴` and the least
possible half-surface `6644911`.

`not_minimum_surface_box_unique` is the negation of `minimum_surface_box_unique` from
google-deepmind/formal-conjectures, stated with that file's definitions.
-/

open Arxiv.«2602.02349»

namespace Box

/-- Half the surface of a three-dimensional box. -/
theorem halfSurfaceArea_three {n : ℕ} (d : SideTuple n 3) :
    halfSurfaceArea d = (d 1 : ℕ) * d 2 + (d 0 : ℕ) * d 2 + (d 0 : ℕ) * d 1 := by
  have e0 : (Finset.univ : Finset (Fin 3)).erase 0 = {1, 2} := by decide
  have e1 : (Finset.univ : Finset (Fin 3)).erase 1 = {0, 2} := by decide
  have e2 : (Finset.univ : Finset (Fin 3)).erase 2 = {0, 1} := by decide
  simp [halfSurfaceArea, Fin.sum_univ_three, e0, e1, e2]

/-- An admissible box of volume `3232819590` has half-surface at least `6644911`. -/
theorem le_halfSurfaceArea {e : SideTuple 3232819590 3} (he : IsAdmissible e) :
    6644911 ≤ halfSurfaceArea e := by
  obtain ⟨hpos, hmono, hprod⟩ := he
  rw [Fin.prod_univ_three] at hprod
  have h01 : (e 0 : ℕ) ≤ e 1 := hmono (by decide : (0 : Fin 3) ≤ 1)
  have h12 : (e 1 : ℕ) ≤ e 2 := hmono (by decide : (1 : Fin 3) ≤ 2)
  have := lower_bound (hpos 0) h01 h12 hprod
  rw [halfSurfaceArea_three]
  linarith

/-- The box `1183 × 1617 × 1690`. -/
def box₁ : SideTuple 3232819590 3 := ![⟨1183, by norm_num⟩, ⟨1617, by norm_num⟩, ⟨1690, by norm_num⟩]

/-- The box `1274 × 1365 × 1859`. -/
def box₂ : SideTuple 3232819590 3 := ![⟨1274, by norm_num⟩, ⟨1365, by norm_num⟩, ⟨1859, by norm_num⟩]

theorem isAdmissible_box₁ : IsAdmissible box₁ := by
  refine ⟨fun i => by fin_cases i <;> simp [box₁], ?_, by simp [box₁, Fin.prod_univ_three]⟩
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [box₁, Fin.le_def]

theorem isAdmissible_box₂ : IsAdmissible box₂ := by
  refine ⟨fun i => by fin_cases i <;> simp [box₂], ?_, by simp [box₂, Fin.prod_univ_three]⟩
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [box₂, Fin.le_def]

theorem halfSurfaceArea_box₁ : halfSurfaceArea box₁ = 6644911 := by
  simp [halfSurfaceArea_three, box₁]

theorem halfSurfaceArea_box₂ : halfSurfaceArea box₂ = 6644911 := by
  simp [halfSurfaceArea_three, box₂]

theorem isMinimizer_box₁ : IsMinimizer box₁ :=
  ⟨isAdmissible_box₁, fun _ he => halfSurfaceArea_box₁ ▸ le_halfSurfaceArea he⟩

theorem isMinimizer_box₂ : IsMinimizer box₂ :=
  ⟨isAdmissible_box₂, fun _ he => halfSurfaceArea_box₂ ▸ le_halfSurfaceArea he⟩

theorem box₁_ne_box₂ : box₁ ≠ box₂ := by
  intro h
  have := congrArg (fun d : SideTuple 3232819590 3 => (d 0 : ℕ)) h
  simp [box₁, box₂] at this

/-- **The minimum-surface box is not unique** (answering Rotgé–Tenenbaum in the negative): the
statement `minimum_surface_box_unique` of formal-conjectures is false. -/
theorem not_minimum_surface_box_unique :
    ¬ ∀ n : ℕ, 1 ≤ n → ∀ k : ℕ, 2 ≤ k → ∃! d : SideTuple n k, IsMinimizer d := by
  intro h
  obtain ⟨d, -, huniq⟩ := h 3232819590 (by norm_num) 3 (by norm_num)
  exact box₁_ne_box₂ ((huniq _ isMinimizer_box₁).trans (huniq _ isMinimizer_box₂).symm)

end Box
