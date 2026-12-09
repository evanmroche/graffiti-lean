import Mathlib

namespace KBProof

class Th (G : Type*) extends Mul G where
  c_u : G
  c_h : G
  ax0 : ∀ x0 x1 x2 : G, ((x1 * x0) * (x0 * (x2 * x1))) = x0
  ax1 : ∀ x0 : G, (c_u * x0) = c_h
  ax2 : ∀ x0 : G, (x0 * c_u) = c_h

variable {G : Type*} [Th G]

set_option maxHeartbeats 2000000

theorem KS_E3 (x0 : G) : ((Th.c_u : G) * x0) = (Th.c_h : G) := by
  have i0 := Th.ax1 x0
  grind

theorem KS_E4 (x0 : G) : (x0 * (Th.c_u : G)) = (Th.c_h : G) := by
  have i0 := Th.ax2 x0
  grind

theorem KS_E5 (x0 x1 x2 : G) : ((x0 * x1) * (x1 * (x2 * x0))) = x1 := by
  have i0 := Th.ax0 x1 x0 x2
  grind

theorem KS_E6 : ((Th.c_h : G) * (Th.c_h : G)) = (Th.c_u : G) := by
  have i0 := KS_E5 (G := G) (Th.c_u : G) (Th.c_u : G) (Th.c_u : G)
  have i1 := KS_E3 (G := G) ((Th.c_u : G) * (Th.c_u : G))
  have i2 := KS_E4 (G := G) (Th.c_u : G)
  grind

theorem KS_E7 (x0 : G) : ((Th.c_h : G) * (x0 * (Th.c_h : G))) = x0 := by
  have i0 := KS_E5 (G := G) (Th.c_u : G) x0 (Th.c_u : G)
  have i1 := KS_E3 (G := G) x0
  have i2 := KS_E4 (G := G) (Th.c_u : G)
  grind

theorem KS_E9 (x0 : G) : (((Th.c_h : G) * x0) * (Th.c_h : G)) = x0 := by
  have i0 := KS_E5 (G := G) (Th.c_h : G) x0 (Th.c_h : G)
  have i1 := KS_E6 (G := G)
  have i2 := KS_E4 (G := G) x0
  grind

theorem KS_E10 (x0 x1 : G) : (((Th.c_h : G) * x0) * (x0 * x1)) = x0 := by
  have i0 := KS_E5 (G := G) (Th.c_h : G) x0 ((Th.c_h : G) * x1)
  have i1 := KS_E9 (G := G) x1
  grind

theorem KS_E14 (x0 x1 : G) : (x0 * ((Th.c_h : G) * (x1 * ((Th.c_h : G) * x0)))) = (Th.c_h : G) := by
  have i0 := KS_E5 (G := G) ((Th.c_h : G) * x0) (Th.c_h : G) x1
  have i1 := KS_E9 (G := G) x0
  grind

theorem KS_E16 (x0 x1 x2 : G) : (((x0 * x1) * x2) * (x2 * x0)) = x2 := by
  have i0 := KS_E5 (G := G) (x0 * x1) x2 ((Th.c_h : G) * x0)
  have i1 := KS_E10 (G := G) x0 x1
  grind

theorem KS_E20 (x0 x1 : G) : ((((x0 * (Th.c_h : G)) * x1) * (Th.c_h : G)) * x0) = (Th.c_h : G) := by
  have i0 := KS_E16 (G := G) (x0 * (Th.c_h : G)) x1 (Th.c_h : G)
  have i1 := KS_E7 (G := G) x0
  grind

theorem KS_E29 (x0 x1 x2 : G) : (((((Th.c_h : G) * (x0 * ((Th.c_h : G) * x1))) * x2) * x1) * (Th.c_h : G)) = x1 := by
  have i0 := KS_E16 (G := G) ((Th.c_h : G) * (x0 * ((Th.c_h : G) * x1))) x2 x1
  have i1 := KS_E14 (G := G) x1 x0
  grind

theorem KS_E32 (x0 x1 x2 : G) : ((Th.c_h : G) * (x0 * (x1 * (((x0 * (Th.c_h : G)) * x2) * (Th.c_h : G))))) = x0 := by
  have i0 := KS_E5 (G := G) (((x0 * (Th.c_h : G)) * x2) * (Th.c_h : G)) x0 x1
  have i1 := KS_E20 (G := G) x0 x2
  grind

theorem KS_E34 (x0 x1 x2 : G) : (x0 * ((Th.c_h : G) * (((Th.c_h : G) * (x1 * ((Th.c_h : G) * x0))) * x2))) = (Th.c_h : G) := by
  have i0 := KS_E16 (G := G) (((Th.c_h : G) * (x1 * ((Th.c_h : G) * x0))) * x2) x0 (Th.c_h : G)
  have i1 := KS_E29 (G := G) x1 x0 x2
  grind

theorem KS_E40 (x0 x1 x2 : G) : ((((x0 * (Th.c_h : G)) * x1) * (Th.c_h : G)) * ((Th.c_h : G) * (x0 * x2))) = (Th.c_h : G) := by
  have i0 := KS_E34 (G := G) (((x0 * (Th.c_h : G)) * x1) * (Th.c_h : G)) x0 x2
  have i1 := KS_E32 (G := G) x0 (Th.c_h : G) x1
  grind

theorem KS_E45 (x0 x1 x2 : G) : (((((x0 * x1) * (Th.c_h : G)) * x2) * (Th.c_h : G)) * ((Th.c_h : G) * x1)) = (Th.c_h : G) := by
  have i0 := KS_E40 (G := G) (x0 * x1) x2 (x1 * ((Th.c_u : G) * x0))
  have i1 := KS_E5 (G := G) x0 x1 (Th.c_u : G)
  grind

theorem KS_E48 (x0 x1 x2 : G) : (((((x0 * (x1 * (Th.c_h : G))) * (Th.c_h : G)) * x2) * (Th.c_h : G)) * x1) = (Th.c_h : G) := by
  have i0 := KS_E45 (G := G) x0 (x1 * (Th.c_h : G)) x2
  have i1 := KS_E7 (G := G) x1
  grind

theorem KS_E51 (x0 x1 x2 : G) : ((Th.c_h : G) * (x0 * (((x1 * (x0 * (Th.c_h : G))) * (Th.c_h : G)) * x2))) = x0 := by
  have i0 := KS_E16 (G := G) (((x1 * (x0 * (Th.c_h : G))) * (Th.c_h : G)) * x2) (Th.c_h : G) x0
  have i1 := KS_E48 (G := G) x1 x0 x2
  grind

theorem KS_E54 (x0 x1 x2 : G) : (x0 * (((x1 * (x0 * (Th.c_h : G))) * (Th.c_h : G)) * x2)) = (x0 * (Th.c_h : G)) := by
  have i0 := KS_E9 (G := G) (x0 * (((x1 * (x0 * (Th.c_h : G))) * (Th.c_h : G)) * x2))
  have i1 := KS_E51 (G := G) x0 x1 x2
  grind

theorem KS_E109 (x0 x1 x2 : G) : (((Th.c_h : G) * x0) * (((x1 * x0) * (Th.c_h : G)) * x2)) = x0 := by
  have i0 := KS_E54 (G := G) ((Th.c_h : G) * x0) x1 x2
  have i1 := KS_E9 (G := G) x0
  have i2 := KS_E9 (G := G) x0
  grind

theorem KS_E110 (x0 x1 x2 : G) : (((Th.c_h : G) * (x0 * x1)) * ((x0 * (Th.c_h : G)) * x2)) = (x0 * x1) := by
  have i0 := KS_E109 (G := G) (x0 * x1) ((Th.c_h : G) * x0) x2
  have i1 := KS_E10 (G := G) x0 x1
  grind

theorem KS (a : G) (b : G) (c : G) : (((Th.c_h : G) * (a * b)) * ((a * (Th.c_h : G)) * c)) = (a * b) := by
  have g0 := KS_E110 (G := G) a b c
  grind


theorem T1_E3 (x0 : G) : ((Th.c_u : G) * x0) = (Th.c_h : G) := by
  have i0 := Th.ax1 x0
  grind

theorem T1_E4 (x0 : G) : (x0 * (Th.c_u : G)) = (Th.c_h : G) := by
  have i0 := Th.ax2 x0
  grind

theorem T1_E5 (x0 x1 x2 : G) : ((x0 * x1) * (x1 * (x2 * x0))) = x1 := by
  have i0 := Th.ax0 x1 x0 x2
  grind

theorem T1_E6 : ((Th.c_h : G) * (Th.c_h : G)) = (Th.c_u : G) := by
  have i0 := T1_E5 (G := G) (Th.c_u : G) (Th.c_u : G) (Th.c_u : G)
  have i1 := T1_E3 (G := G) ((Th.c_u : G) * (Th.c_u : G))
  have i2 := T1_E4 (G := G) (Th.c_u : G)
  grind

theorem T1_E7 (x0 : G) : ((Th.c_h : G) * (x0 * (Th.c_h : G))) = x0 := by
  have i0 := T1_E5 (G := G) (Th.c_u : G) x0 (Th.c_u : G)
  have i1 := T1_E3 (G := G) x0
  have i2 := T1_E4 (G := G) (Th.c_u : G)
  grind

theorem T1_E8 (x0 x1 : G) : ((x0 * x1) * (x1 * (Th.c_h : G))) = x1 := by
  have i0 := T1_E5 (G := G) x0 x1 (Th.c_u : G)
  have i1 := T1_E3 (G := G) x0
  grind

theorem T1_E9 (x0 : G) : (((Th.c_h : G) * x0) * (Th.c_h : G)) = x0 := by
  have i0 := T1_E5 (G := G) (Th.c_h : G) x0 (Th.c_h : G)
  have i1 := T1_E6 (G := G)
  have i2 := T1_E4 (G := G) x0
  grind

theorem T1_E10 (x0 x1 : G) : (((Th.c_h : G) * x0) * (x0 * x1)) = x0 := by
  have i0 := T1_E5 (G := G) (Th.c_h : G) x0 ((Th.c_h : G) * x1)
  have i1 := T1_E9 (G := G) x1
  grind

theorem T1_E14 (x0 x1 : G) : (x0 * ((Th.c_h : G) * (x1 * ((Th.c_h : G) * x0)))) = (Th.c_h : G) := by
  have i0 := T1_E5 (G := G) ((Th.c_h : G) * x0) (Th.c_h : G) x1
  have i1 := T1_E9 (G := G) x0
  grind

theorem T1_E15 (x0 x1 : G) : ((x0 * ((Th.c_h : G) * x1)) * x1) = ((Th.c_h : G) * x1) := by
  have i0 := T1_E8 (G := G) x0 ((Th.c_h : G) * x1)
  have i1 := T1_E9 (G := G) x1
  grind

theorem T1_E16 (x0 x1 x2 : G) : (((x0 * x1) * x2) * (x2 * x0)) = x2 := by
  have i0 := T1_E5 (G := G) (x0 * x1) x2 ((Th.c_h : G) * x0)
  have i1 := T1_E10 (G := G) x0 x1
  grind

theorem T1_E20 (x0 x1 : G) : ((((x0 * (Th.c_h : G)) * x1) * (Th.c_h : G)) * x0) = (Th.c_h : G) := by
  have i0 := T1_E16 (G := G) (x0 * (Th.c_h : G)) x1 (Th.c_h : G)
  have i1 := T1_E7 (G := G) x0
  grind

theorem T1_E22 (x0 x1 x2 : G) : (x0 * ((x0 * x1) * (x1 * x2))) = (x0 * x1) := by
  have i0 := T1_E16 (G := G) (x1 * x2) x0 (x0 * x1)
  have i1 := T1_E16 (G := G) x1 x2 x0
  grind

theorem T1_E29 (x0 x1 x2 : G) : (((((Th.c_h : G) * (x0 * ((Th.c_h : G) * x1))) * x2) * x1) * (Th.c_h : G)) = x1 := by
  have i0 := T1_E16 (G := G) ((Th.c_h : G) * (x0 * ((Th.c_h : G) * x1))) x2 x1
  have i1 := T1_E14 (G := G) x1 x0
  grind

theorem T1_E32 (x0 x1 x2 : G) : ((Th.c_h : G) * (x0 * (x1 * (((x0 * (Th.c_h : G)) * x2) * (Th.c_h : G))))) = x0 := by
  have i0 := T1_E5 (G := G) (((x0 * (Th.c_h : G)) * x2) * (Th.c_h : G)) x0 x1
  have i1 := T1_E20 (G := G) x0 x2
  grind

theorem T1_E33 (x0 x1 x2 : G) : ((((Th.c_h : G) * (x1 * ((Th.c_h : G) * x0))) * x2) * x0) = ((Th.c_h : G) * x0) := by
  have i0 := T1_E7 (G := G) ((((Th.c_h : G) * (x1 * ((Th.c_h : G) * x0))) * x2) * x0)
  have i1 := T1_E29 (G := G) x1 x0 x2
  grind

theorem T1_E34 (x0 x1 x2 : G) : (x0 * ((Th.c_h : G) * (((Th.c_h : G) * (x1 * ((Th.c_h : G) * x0))) * x2))) = (Th.c_h : G) := by
  have i0 := T1_E16 (G := G) (((Th.c_h : G) * (x1 * ((Th.c_h : G) * x0))) * x2) x0 (Th.c_h : G)
  have i1 := T1_E29 (G := G) x1 x0 x2
  grind

theorem T1_E40 (x0 x1 x2 : G) : ((((x0 * (Th.c_h : G)) * x1) * (Th.c_h : G)) * ((Th.c_h : G) * (x0 * x2))) = (Th.c_h : G) := by
  have i0 := T1_E34 (G := G) (((x0 * (Th.c_h : G)) * x1) * (Th.c_h : G)) x0 x2
  have i1 := T1_E32 (G := G) x0 (Th.c_h : G) x1
  grind

theorem T1_E45 (x0 x1 x2 : G) : (((((x0 * x1) * (Th.c_h : G)) * x2) * (Th.c_h : G)) * ((Th.c_h : G) * x1)) = (Th.c_h : G) := by
  have i0 := T1_E40 (G := G) (x0 * x1) x2 (x1 * ((Th.c_u : G) * x0))
  have i1 := T1_E5 (G := G) x0 x1 (Th.c_u : G)
  grind

theorem T1_E48 (x0 x1 x2 : G) : (((((x0 * (x1 * (Th.c_h : G))) * (Th.c_h : G)) * x2) * (Th.c_h : G)) * x1) = (Th.c_h : G) := by
  have i0 := T1_E45 (G := G) x0 (x1 * (Th.c_h : G)) x2
  have i1 := T1_E7 (G := G) x1
  grind

theorem T1_E51 (x0 x1 x2 : G) : ((Th.c_h : G) * (x0 * (((x1 * (x0 * (Th.c_h : G))) * (Th.c_h : G)) * x2))) = x0 := by
  have i0 := T1_E16 (G := G) (((x1 * (x0 * (Th.c_h : G))) * (Th.c_h : G)) * x2) (Th.c_h : G) x0
  have i1 := T1_E48 (G := G) x1 x0 x2
  grind

theorem T1_E54 (x0 x1 x2 : G) : (x0 * (((x1 * (x0 * (Th.c_h : G))) * (Th.c_h : G)) * x2)) = (x0 * (Th.c_h : G)) := by
  have i0 := T1_E9 (G := G) (x0 * (((x1 * (x0 * (Th.c_h : G))) * (Th.c_h : G)) * x2))
  have i1 := T1_E51 (G := G) x0 x1 x2
  grind

theorem T1_E74 (x0 x1 x2 : G) : ((((Th.c_h : G) * (x0 * x1)) * x2) * (x1 * (Th.c_h : G))) = x1 := by
  have i0 := T1_E33 (G := G) (x1 * (Th.c_h : G)) x0 x2
  have i1 := T1_E7 (G := G) x1
  have i2 := T1_E7 (G := G) x1
  grind

theorem T1_E76 (x0 x1 x2 : G) : ((((Th.c_h : G) * x0) * x1) * ((x0 * x2) * (Th.c_h : G))) = (x0 * x2) := by
  have i0 := T1_E74 (G := G) ((Th.c_h : G) * x0) (x0 * x2) x1
  have i1 := T1_E10 (G := G) x0 x2
  grind

theorem T1_E109 (x0 x1 x2 : G) : (((Th.c_h : G) * x0) * (((x1 * x0) * (Th.c_h : G)) * x2)) = x0 := by
  have i0 := T1_E54 (G := G) ((Th.c_h : G) * x0) x1 x2
  have i1 := T1_E9 (G := G) x0
  have i2 := T1_E9 (G := G) x0
  grind

theorem T1_E164 (x0 x1 x2 : G) : (((x0 * x1) * (x2 * ((Th.c_h : G) * x0))) * ((Th.c_h : G) * x0)) = (x2 * ((Th.c_h : G) * x0)) := by
  have i0 := T1_E16 (G := G) x0 x1 (x2 * ((Th.c_h : G) * x0))
  have i1 := T1_E15 (G := G) x2 x0
  grind

theorem T1_E165 (x0 x1 x2 x3 : G) : ((((x0 * x1) * x2) * ((x1 * x3) * x0)) * x0) = ((x1 * x3) * x0) := by
  have i0 := T1_E16 (G := G) (x0 * x1) x2 ((x1 * x3) * x0)
  have i1 := T1_E16 (G := G) x1 x3 x0
  grind

theorem T1_E327 (x0 x1 x2 : G) : (x0 * ((((x1 * x0) * (Th.c_h : G)) * x2) * (Th.c_h : G))) = (((x1 * x0) * (Th.c_h : G)) * x2) := by
  have i0 := T1_E8 (G := G) ((Th.c_h : G) * x0) (((x1 * x0) * (Th.c_h : G)) * x2)
  have i1 := T1_E109 (G := G) x0 x1 x2
  grind

theorem T1_E328 (x0 x1 x2 x3 : G) : ((((x0 * ((Th.c_h : G) * (x1 * x2))) * (Th.c_h : G)) * x3) * (x2 * (Th.c_h : G))) = x2 := by
  have i0 := T1_E74 (G := G) x1 x2 ((((x0 * ((Th.c_h : G) * (x1 * x2))) * (Th.c_h : G)) * x3) * (Th.c_h : G))
  have i1 := T1_E327 (G := G) ((Th.c_h : G) * (x1 * x2)) x0 x3
  grind

theorem T1_E331 (x0 x1 x2 : G) : (((x0 * x1) * (Th.c_h : G)) * ((x1 * (Th.c_h : G)) * x2)) = (((x0 * x1) * (Th.c_h : G)) * (Th.c_h : G)) := by
  have i0 := T1_E54 (G := G) ((x0 * x1) * (Th.c_h : G)) ((Th.c_h : G) * x1) x2
  have i1 := T1_E109 (G := G) x1 x0 (Th.c_h : G)
  grind

theorem T1_E332 (x0 x1 : G) : ((((x0 * x1) * (Th.c_h : G)) * (Th.c_h : G)) * x0) = ((x1 * (Th.c_h : G)) * x0) := by
  have i0 := T1_E165 (G := G) x0 x1 (Th.c_h : G) (Th.c_h : G)
  have i1 := T1_E331 (G := G) x0 x1 x0
  grind

theorem T1_E649 (x0 x1 x2 x3 : G) : (x0 * ((x0 * (((Th.c_h : G) * x1) * x2)) * (x1 * x3))) = (x0 * (((Th.c_h : G) * x1) * x2)) := by
  have i0 := T1_E22 (G := G) x0 (((Th.c_h : G) * x1) * x2) ((x1 * x3) * (Th.c_h : G))
  have i1 := T1_E76 (G := G) x1 x2 x3
  grind

theorem T1_E811 (x0 x1 x2 : G) : (((x0 * ((Th.c_h : G) * x1)) * (Th.c_h : G)) * (x1 * x2)) = (((x0 * ((Th.c_h : G) * x1)) * (Th.c_h : G)) * (Th.c_h : G)) := by
  have i0 := T1_E331 (G := G) x0 ((Th.c_h : G) * x1) x2
  have i1 := T1_E9 (G := G) x1
  grind

theorem T1_E812 (x0 x1 x2 : G) : (((x0 * (x2 * x1)) * (Th.c_h : G)) * (x1 * x0)) = (((x0 * (Th.c_h : G)) * (Th.c_h : G)) * (x1 * x0)) := by
  have i0 := T1_E332 (G := G) (x1 * x0) (x0 * (x2 * x1))
  have i1 := T1_E5 (G := G) x1 x0 x2
  grind

theorem T1_E813 (x0 x1 x2 : G) : ((((x0 * (Th.c_h : G)) * (Th.c_h : G)) * ((x1 * x2) * x0)) * (x2 * (Th.c_h : G))) = x2 := by
  have i0 := T1_E328 (G := G) x0 x1 x2 ((x1 * x2) * x0)
  have i1 := T1_E812 (G := G) x0 (x1 * x2) (Th.c_h : G)
  grind

theorem T1_E815 (x0 x1 x2 : G) : (((x0 * (Th.c_h : G)) * ((x1 * x2) * ((Th.c_h : G) * x0))) * (x2 * (Th.c_h : G))) = x2 := by
  have i0 := T1_E813 (G := G) ((Th.c_h : G) * x0) x1 x2
  have i1 := T1_E9 (G := G) x0
  grind

theorem T1_E820 (x0 x1 : G) : ((x0 * (Th.c_h : G)) * (((Th.c_h : G) * x1) * ((Th.c_h : G) * x0))) = ((x0 * (Th.c_h : G)) * x1) := by
  have i0 := T1_E649 (G := G) (x0 * (Th.c_h : G)) x1 ((Th.c_h : G) * x0) (Th.c_h : G)
  have i1 := T1_E815 (G := G) x0 (Th.c_h : G) x1
  grind

theorem T1_E822 (x0 x1 : G) : (((x0 * (Th.c_h : G)) * x1) * ((Th.c_h : G) * x0)) = (((Th.c_h : G) * x1) * ((Th.c_h : G) * x0)) := by
  have i0 := T1_E164 (G := G) x0 (Th.c_h : G) ((Th.c_h : G) * x1)
  have i1 := T1_E820 (G := G) x0 x1
  grind

theorem T1_E838 (x0 x1 : G) : (((x0 * ((Th.c_h : G) * x1)) * (Th.c_h : G)) * (Th.c_h : G)) = (((x0 * (Th.c_h : G)) * (Th.c_h : G)) * (x1 * x0)) := by
  have i0 := T1_E812 (G := G) x0 x1 (Th.c_h : G)
  have i1 := T1_E811 (G := G) x0 x1 x0
  grind

theorem T1_E840 (x0 x1 : G) : (((x0 * (Th.c_h : G)) * (Th.c_h : G)) * (((Th.c_h : G) * x1) * x0)) = (((x0 * (Th.c_h : G)) * (Th.c_h : G)) * x1) := by
  have i0 := T1_E649 (G := G) ((x0 * (Th.c_h : G)) * (Th.c_h : G)) x1 x0 (Th.c_h : G)
  have i1 := T1_E813 (G := G) x0 (Th.c_h : G) x1
  grind

theorem T1_E845 (x0 x1 : G) : ((x0 * x1) * ((Th.c_h : G) * ((Th.c_h : G) * x0))) = (((Th.c_h : G) * x1) * ((Th.c_h : G) * ((Th.c_h : G) * x0))) := by
  have i0 := T1_E822 (G := G) ((Th.c_h : G) * x0) x1
  have i1 := T1_E9 (G := G) x0
  grind

theorem T1_E855 (x0 x1 : G) : ((Th.c_h : G) * (((x0 * (Th.c_h : G)) * (Th.c_h : G)) * (x1 * x0))) = ((x0 * ((Th.c_h : G) * x1)) * (Th.c_h : G)) := by
  have i0 := T1_E7 (G := G) ((x0 * ((Th.c_h : G) * x1)) * (Th.c_h : G))
  have i1 := T1_E838 (G := G) x0 x1
  grind

theorem T1_E922 (x0 x1 : G) : ((x0 * ((Th.c_h : G) * ((Th.c_h : G) * x1))) * (Th.c_h : G)) = ((Th.c_h : G) * (((x0 * (Th.c_h : G)) * (Th.c_h : G)) * x1)) := by
  have i0 := T1_E855 (G := G) x0 ((Th.c_h : G) * x1)
  have i1 := T1_E840 (G := G) x0 x1
  grind

theorem T1_E999 (x0 x1 : G) : ((Th.c_h : G) * ((Th.c_h : G) * (((x0 * (Th.c_h : G)) * (Th.c_h : G)) * x1))) = (x0 * ((Th.c_h : G) * ((Th.c_h : G) * x1))) := by
  have i0 := T1_E7 (G := G) (x0 * ((Th.c_h : G) * ((Th.c_h : G) * x1)))
  have i1 := T1_E922 (G := G) x0 x1
  grind

theorem T1_E1189 (x0 x1 : G) : ((x1 * x0) * ((Th.c_h : G) * ((Th.c_h : G) * x1))) = ((Th.c_h : G) * ((Th.c_h : G) * ((x0 * (Th.c_h : G)) * x1))) := by
  have i0 := T1_E999 (G := G) (x1 * x0) x1
  have i1 := T1_E332 (G := G) x1 x0
  grind

theorem T1 (a : G) (b : G) : ((Th.c_h : G) * ((Th.c_h : G) * (a * b))) = (((Th.c_h : G) * ((Th.c_h : G) * a)) * ((Th.c_h : G) * ((Th.c_h : G) * b))) := by
  have g0 := T1_E845 (G := G) b ((Th.c_h : G) * a)
  have g1 := T1_E1189 (G := G) ((Th.c_h : G) * a) b
  have g2 := T1_E9 (G := G) a
  grind


theorem T5_E3 (x0 : G) : ((Th.c_u : G) * x0) = (Th.c_h : G) := by
  have i0 := Th.ax1 x0
  grind

theorem T5_E4 (x0 : G) : (x0 * (Th.c_u : G)) = (Th.c_h : G) := by
  have i0 := Th.ax2 x0
  grind

theorem T5_E5 (x0 x1 x2 : G) : ((x0 * x1) * (x1 * (x2 * x0))) = x1 := by
  have i0 := Th.ax0 x1 x0 x2
  grind

theorem T5_E6 : ((Th.c_h : G) * (Th.c_h : G)) = (Th.c_u : G) := by
  have i0 := T5_E5 (G := G) (Th.c_u : G) (Th.c_u : G) (Th.c_u : G)
  have i1 := T5_E3 (G := G) ((Th.c_u : G) * (Th.c_u : G))
  have i2 := T5_E4 (G := G) (Th.c_u : G)
  grind

theorem T5_E7 (x0 : G) : ((Th.c_h : G) * (x0 * (Th.c_h : G))) = x0 := by
  have i0 := T5_E5 (G := G) (Th.c_u : G) x0 (Th.c_u : G)
  have i1 := T5_E3 (G := G) x0
  have i2 := T5_E4 (G := G) (Th.c_u : G)
  grind

theorem T5_E9 (x0 : G) : (((Th.c_h : G) * x0) * (Th.c_h : G)) = x0 := by
  have i0 := T5_E5 (G := G) (Th.c_h : G) x0 (Th.c_h : G)
  have i1 := T5_E6 (G := G)
  have i2 := T5_E4 (G := G) x0
  grind

theorem T5_E10 (x0 x1 : G) : (((Th.c_h : G) * x0) * (x0 * x1)) = x0 := by
  have i0 := T5_E5 (G := G) (Th.c_h : G) x0 ((Th.c_h : G) * x1)
  have i1 := T5_E9 (G := G) x1
  grind

theorem T5_E14 (x0 x1 : G) : (x0 * ((Th.c_h : G) * (x1 * ((Th.c_h : G) * x0)))) = (Th.c_h : G) := by
  have i0 := T5_E5 (G := G) ((Th.c_h : G) * x0) (Th.c_h : G) x1
  have i1 := T5_E9 (G := G) x0
  grind

theorem T5_E16 (x0 x1 x2 : G) : (((x0 * x1) * x2) * (x2 * x0)) = x2 := by
  have i0 := T5_E5 (G := G) (x0 * x1) x2 ((Th.c_h : G) * x0)
  have i1 := T5_E10 (G := G) x0 x1
  grind

theorem T5_E29 (x0 x1 x2 : G) : (((((Th.c_h : G) * (x0 * ((Th.c_h : G) * x1))) * x2) * x1) * (Th.c_h : G)) = x1 := by
  have i0 := T5_E16 (G := G) ((Th.c_h : G) * (x0 * ((Th.c_h : G) * x1))) x2 x1
  have i1 := T5_E14 (G := G) x1 x0
  grind

theorem T5_E33 (x0 x1 x2 : G) : ((((Th.c_h : G) * (x1 * ((Th.c_h : G) * x0))) * x2) * x0) = ((Th.c_h : G) * x0) := by
  have i0 := T5_E7 (G := G) ((((Th.c_h : G) * (x1 * ((Th.c_h : G) * x0))) * x2) * x0)
  have i1 := T5_E29 (G := G) x1 x0 x2
  grind

theorem T5_E74 (x0 x1 x2 : G) : ((((Th.c_h : G) * (x0 * x1)) * x2) * (x1 * (Th.c_h : G))) = x1 := by
  have i0 := T5_E33 (G := G) (x1 * (Th.c_h : G)) x0 x2
  have i1 := T5_E7 (G := G) x1
  have i2 := T5_E7 (G := G) x1
  grind

theorem T5 (a : G) (b : G) (c : G) : ((((Th.c_h : G) * (a * b)) * c) * (b * (Th.c_h : G))) = b := by
  have g0 := T5_E74 (G := G) a b c
  grind


theorem T6_E3 (x0 : G) : ((Th.c_u : G) * x0) = (Th.c_h : G) := by
  have i0 := Th.ax1 x0
  grind

theorem T6_E4 (x0 : G) : (x0 * (Th.c_u : G)) = (Th.c_h : G) := by
  have i0 := Th.ax2 x0
  grind

theorem T6_E5 (x0 x1 x2 : G) : ((x0 * x1) * (x1 * (x2 * x0))) = x1 := by
  have i0 := Th.ax0 x1 x0 x2
  grind

theorem T6_E6 : ((Th.c_h : G) * (Th.c_h : G)) = (Th.c_u : G) := by
  have i0 := T6_E5 (G := G) (Th.c_u : G) (Th.c_u : G) (Th.c_u : G)
  have i1 := T6_E3 (G := G) ((Th.c_u : G) * (Th.c_u : G))
  have i2 := T6_E4 (G := G) (Th.c_u : G)
  grind

theorem T6_E7 (x0 : G) : ((Th.c_h : G) * (x0 * (Th.c_h : G))) = x0 := by
  have i0 := T6_E5 (G := G) (Th.c_u : G) x0 (Th.c_u : G)
  have i1 := T6_E3 (G := G) x0
  have i2 := T6_E4 (G := G) (Th.c_u : G)
  grind

theorem T6_E9 (x0 : G) : (((Th.c_h : G) * x0) * (Th.c_h : G)) = x0 := by
  have i0 := T6_E5 (G := G) (Th.c_h : G) x0 (Th.c_h : G)
  have i1 := T6_E6 (G := G)
  have i2 := T6_E4 (G := G) x0
  grind

theorem T6_E10 (x0 x1 : G) : (((Th.c_h : G) * x0) * (x0 * x1)) = x0 := by
  have i0 := T6_E5 (G := G) (Th.c_h : G) x0 ((Th.c_h : G) * x1)
  have i1 := T6_E9 (G := G) x1
  grind

theorem T6_E14 (x0 x1 : G) : (x0 * ((Th.c_h : G) * (x1 * ((Th.c_h : G) * x0)))) = (Th.c_h : G) := by
  have i0 := T6_E5 (G := G) ((Th.c_h : G) * x0) (Th.c_h : G) x1
  have i1 := T6_E9 (G := G) x0
  grind

theorem T6_E16 (x0 x1 x2 : G) : (((x0 * x1) * x2) * (x2 * x0)) = x2 := by
  have i0 := T6_E5 (G := G) (x0 * x1) x2 ((Th.c_h : G) * x0)
  have i1 := T6_E10 (G := G) x0 x1
  grind

theorem T6_E29 (x0 x1 x2 : G) : (((((Th.c_h : G) * (x0 * ((Th.c_h : G) * x1))) * x2) * x1) * (Th.c_h : G)) = x1 := by
  have i0 := T6_E16 (G := G) ((Th.c_h : G) * (x0 * ((Th.c_h : G) * x1))) x2 x1
  have i1 := T6_E14 (G := G) x1 x0
  grind

theorem T6_E33 (x0 x1 x2 : G) : ((((Th.c_h : G) * (x1 * ((Th.c_h : G) * x0))) * x2) * x0) = ((Th.c_h : G) * x0) := by
  have i0 := T6_E7 (G := G) ((((Th.c_h : G) * (x1 * ((Th.c_h : G) * x0))) * x2) * x0)
  have i1 := T6_E29 (G := G) x1 x0 x2
  grind

theorem T6_E74 (x0 x1 x2 : G) : ((((Th.c_h : G) * (x0 * x1)) * x2) * (x1 * (Th.c_h : G))) = x1 := by
  have i0 := T6_E33 (G := G) (x1 * (Th.c_h : G)) x0 x2
  have i1 := T6_E7 (G := G) x1
  have i2 := T6_E7 (G := G) x1
  grind

theorem T6_E75 (x0 x1 : G) : ((((Th.c_h : G) * x0) * x1) * ((x0 * (Th.c_h : G)) * (Th.c_h : G))) = (x0 * (Th.c_h : G)) := by
  have i0 := T6_E74 (G := G) (Th.c_h : G) (x0 * (Th.c_h : G)) x1
  have i1 := T6_E7 (G := G) x0
  grind

theorem T6_E138 (x0 x1 : G) : ((x0 * x1) * (((x0 * (Th.c_h : G)) * (Th.c_h : G)) * (Th.c_h : G))) = ((x0 * (Th.c_h : G)) * (Th.c_h : G)) := by
  have i0 := T6_E75 (G := G) (x0 * (Th.c_h : G)) x1
  have i1 := T6_E7 (G := G) x0
  grind

theorem T6 (a : G) (b : G) : ((a * b) * (((a * (Th.c_h : G)) * (Th.c_h : G)) * (Th.c_h : G))) = ((a * (Th.c_h : G)) * (Th.c_h : G)) := by
  have g0 := T6_E138 (G := G) a b
  grind


theorem T4_E7 (x0 : G) : ((Th.c_u : G) * x0) = (Th.c_h : G) := by
  have i0 := Th.ax1 x0
  grind

theorem T4_E8 (x0 : G) : (x0 * (Th.c_u : G)) = (Th.c_h : G) := by
  have i0 := Th.ax2 x0
  grind

theorem T4_E9 (x0 x1 x2 : G) : ((x0 * x1) * (x1 * (x2 * x0))) = x1 := by
  have i0 := Th.ax0 x1 x0 x2
  grind

theorem T4_E10 : ((Th.c_h : G) * (Th.c_h : G)) = (Th.c_u : G) := by
  have i0 := T4_E9 (G := G) (Th.c_u : G) (Th.c_u : G) (Th.c_u : G)
  have i1 := T4_E7 (G := G) ((Th.c_u : G) * (Th.c_u : G))
  have i2 := T4_E8 (G := G) (Th.c_u : G)
  grind

theorem T4_E11 (x0 : G) : ((Th.c_h : G) * (x0 * (Th.c_h : G))) = x0 := by
  have i0 := T4_E9 (G := G) (Th.c_u : G) x0 (Th.c_u : G)
  have i1 := T4_E7 (G := G) x0
  have i2 := T4_E8 (G := G) (Th.c_u : G)
  grind

theorem T4_E13 (x0 : G) : (((Th.c_h : G) * x0) * (Th.c_h : G)) = x0 := by
  have i0 := T4_E9 (G := G) (Th.c_h : G) x0 (Th.c_h : G)
  have i1 := T4_E10 (G := G)
  have i2 := T4_E8 (G := G) x0
  grind

theorem T4_E14 (x0 x1 : G) : (((Th.c_h : G) * x0) * (x0 * x1)) = x0 := by
  have i0 := T4_E9 (G := G) (Th.c_h : G) x0 ((Th.c_h : G) * x1)
  have i1 := T4_E13 (G := G) x1
  grind

theorem T4_E15 (x0 x1 : G) : (((x0 * (Th.c_h : G)) * x1) * (x1 * x0)) = x1 := by
  have i0 := T4_E9 (G := G) (x0 * (Th.c_h : G)) x1 (Th.c_h : G)
  have i1 := T4_E11 (G := G) x0
  grind

theorem T4_E20 (x0 x1 x2 : G) : (((x0 * x1) * x2) * (x2 * x0)) = x2 := by
  have i0 := T4_E9 (G := G) (x0 * x1) x2 ((Th.c_h : G) * x0)
  have i1 := T4_E14 (G := G) x0 x1
  grind

theorem T4_E24 (x0 x1 : G) : ((((x0 * (Th.c_h : G)) * x1) * (Th.c_h : G)) * x0) = (Th.c_h : G) := by
  have i0 := T4_E20 (G := G) (x0 * (Th.c_h : G)) x1 (Th.c_h : G)
  have i1 := T4_E11 (G := G) x0
  grind

theorem T4_E25 (x0 x1 x2 : G) : ((((Th.c_h : G) * (x0 * x1)) * x2) * (x1 * (Th.c_h : G))) = x1 := by
  have i0 := T5 (G := G) x0 x1 x2
  grind

theorem T4_E28 (x0 x1 x2 : G) : (((Th.c_h : G) * (x0 * x1)) * ((x0 * (Th.c_h : G)) * x2)) = (x0 * x1) := by
  have i0 := KS (G := G) x0 x1 x2
  grind

theorem T4_E38 (x0 x1 x2 : G) : ((Th.c_h : G) * (x0 * (x1 * (((x0 * (Th.c_h : G)) * x2) * (Th.c_h : G))))) = x0 := by
  have i0 := T4_E9 (G := G) (((x0 * (Th.c_h : G)) * x2) * (Th.c_h : G)) x0 x1
  have i1 := T4_E24 (G := G) x0 x2
  grind

theorem T4_E43 (x0 x1 x2 x3 : G) : ((((x0 * (Th.c_h : G)) * x1) * x2) * (x2 * (x0 * x3))) = x2 := by
  have i0 := T4_E9 (G := G) ((x0 * (Th.c_h : G)) * x1) x2 ((Th.c_h : G) * (x0 * x3))
  have i1 := T4_E28 (G := G) x0 x3 x1
  grind

theorem T4_E47 (x0 x1 x2 : G) : (((x0 * (((x1 * (Th.c_h : G)) * x2) * (Th.c_h : G))) * (Th.c_h : G)) * x1) = (Th.c_h : G) := by
  have i0 := T4_E9 (G := G) (x0 * (((x1 * (Th.c_h : G)) * x2) * (Th.c_h : G))) (Th.c_h : G) x1
  have i1 := T4_E38 (G := G) x1 x0 x2
  grind

theorem T4_E48 (x0 x1 x2 : G) : (x0 * (x1 * (((x0 * (Th.c_h : G)) * x2) * (Th.c_h : G)))) = (x0 * (Th.c_h : G)) := by
  have i0 := T4_E13 (G := G) (x0 * (x1 * (((x0 * (Th.c_h : G)) * x2) * (Th.c_h : G))))
  have i1 := T4_E38 (G := G) x0 x1 x2
  grind

theorem T4_E51 (x0 x1 x2 x3 : G) : (((((x0 * x1) * (Th.c_h : G)) * x2) * x3) * (x3 * x1)) = x3 := by
  have i0 := T4_E43 (G := G) (x0 * x1) x2 x3 (x1 * ((Th.c_u : G) * x0))
  have i1 := T4_E9 (G := G) x0 x1 (Th.c_u : G)
  grind

theorem T4_E54 (x0 x1 x2 : G) : (((x0 * (x1 * (Th.c_h : G))) * (Th.c_h : G)) * ((Th.c_h : G) * (x2 * x1))) = (Th.c_h : G) := by
  have i0 := T4_E47 (G := G) x0 ((Th.c_h : G) * (x2 * x1)) (x1 * (Th.c_h : G))
  have i1 := T4_E25 (G := G) x2 x1 (Th.c_h : G)
  grind

theorem T4_E56 (x0 x1 x2 : G) : (((((x0 * (x1 * (Th.c_h : G))) * (Th.c_h : G)) * x2) * (Th.c_h : G)) * x1) = (Th.c_h : G) := by
  have i0 := T4_E51 (G := G) x0 (x1 * (Th.c_h : G)) x2 (Th.c_h : G)
  have i1 := T4_E11 (G := G) x1
  grind

theorem T4_E57 (x0 x1 x2 : G) : (((x0 * x1) * (Th.c_h : G)) * ((Th.c_h : G) * (x2 * ((Th.c_h : G) * x1)))) = (Th.c_h : G) := by
  have i0 := T4_E54 (G := G) x0 ((Th.c_h : G) * x1) x2
  have i1 := T4_E13 (G := G) x1
  grind

theorem T4_E58 (x0 x1 x2 : G) : (((x0 * x1) * (Th.c_h : G)) * ((Th.c_h : G) * (x2 * (x0 * (Th.c_h : G))))) = (Th.c_h : G) := by
  have i0 := T4_E54 (G := G) ((Th.c_h : G) * (x0 * x1)) (x0 * (Th.c_h : G)) x2
  have i1 := T4_E28 (G := G) x0 x1 (Th.c_h : G)
  grind

theorem T4_E62 (x0 x1 x2 : G) : (((((x0 * x1) * (Th.c_h : G)) * x2) * (Th.c_h : G)) * (x0 * (Th.c_h : G))) = (Th.c_h : G) := by
  have i0 := T4_E56 (G := G) ((Th.c_h : G) * (x0 * x1)) (x0 * (Th.c_h : G)) x2
  have i1 := T4_E28 (G := G) x0 x1 (Th.c_h : G)
  grind

theorem T4_E63 (x0 x1 x2 : G) : ((x0 * (Th.c_h : G)) * ((Th.c_h : G) * (x1 * ((Th.c_h : G) * (x0 * x2))))) = (Th.c_h : G) := by
  have i0 := T4_E57 (G := G) ((Th.c_h : G) * x0) (x0 * x2) x1
  have i1 := T4_E14 (G := G) x0 x2
  grind

theorem T4_E64 (x0 x1 x2 : G) : ((x0 * (Th.c_h : G)) * ((Th.c_h : G) * (x1 * ((x2 * x0) * (Th.c_h : G))))) = (Th.c_h : G) := by
  have i0 := T4_E58 (G := G) (x2 * x0) (x0 * ((Th.c_u : G) * x2)) x1
  have i1 := T4_E9 (G := G) x2 x0 (Th.c_u : G)
  grind

theorem T4_E69 (x0 x1 x2 : G) : (((((((Th.c_h : G) * x0) * x1) * (Th.c_h : G)) * x2) * (Th.c_h : G)) * x0) = (Th.c_h : G) := by
  have i0 := T4_E62 (G := G) ((Th.c_h : G) * x0) x1 x2
  have i1 := T4_E13 (G := G) x0
  grind

theorem T4_E70 (x0 x1 x2 : G) : (x0 * ((Th.c_h : G) * (x1 * ((Th.c_h : G) * (((Th.c_h : G) * x0) * x2))))) = (Th.c_h : G) := by
  have i0 := T4_E63 (G := G) ((Th.c_h : G) * x0) x1 x2
  have i1 := T4_E13 (G := G) x0
  grind

theorem T4_E74 (x0 x1 x2 : G) : ((Th.c_h : G) * (x0 * (((((Th.c_h : G) * x0) * x1) * (Th.c_h : G)) * x2))) = x0 := by
  have i0 := T4_E20 (G := G) (((((Th.c_h : G) * x0) * x1) * (Th.c_h : G)) * x2) (Th.c_h : G) x0
  have i1 := T4_E69 (G := G) x0 x1 x2
  grind

theorem T4_E75 (x0 x1 x2 : G) : (((x0 * ((Th.c_h : G) * (((Th.c_h : G) * x1) * x2))) * x1) * (Th.c_h : G)) = x1 := by
  have i0 := T4_E9 (G := G) (x0 * ((Th.c_h : G) * (((Th.c_h : G) * x1) * x2))) x1 (Th.c_h : G)
  have i1 := T4_E70 (G := G) x1 x0 x2
  grind

theorem T4_E78 (x0 x1 x2 : G) : (x0 * (((((Th.c_h : G) * x0) * x1) * (Th.c_h : G)) * x2)) = (x0 * (Th.c_h : G)) := by
  have i0 := T4_E13 (G := G) (x0 * (((((Th.c_h : G) * x0) * x1) * (Th.c_h : G)) * x2))
  have i1 := T4_E74 (G := G) x0 x1 x2
  grind

theorem T4_E79 (x0 x1 x2 : G) : ((x1 * ((Th.c_h : G) * (((Th.c_h : G) * x0) * x2))) * x0) = ((Th.c_h : G) * x0) := by
  have i0 := T4_E11 (G := G) ((x1 * ((Th.c_h : G) * (((Th.c_h : G) * x0) * x2))) * x0)
  have i1 := T4_E75 (G := G) x1 x0 x2
  grind

theorem T4_E82 (x0 x1 x2 : G) : ((((x0 * (x1 * x2)) * (Th.c_h : G)) * (x2 * x0)) * x0) = (x2 * x0) := by
  have i0 := T4_E15 (G := G) (x0 * (x1 * x2)) (x2 * x0)
  have i1 := T4_E9 (G := G) x2 x0 x1
  grind

theorem T4_E83 (x0 x1 x2 x3 : G) : ((x0 * x1) * (x1 * ((x1 * (x2 * x0)) * x3))) = x1 := by
  have i0 := T4_E43 (G := G) (x1 * (x2 * x0)) (x0 * x1) x1 x3
  have i1 := T4_E82 (G := G) x1 x2 x0
  grind

theorem T4_E85 (x0 x1 x2 x3 : G) : (((x0 * x1) * x2) * (x2 * ((x2 * x0) * x3))) = x2 := by
  have i0 := T4_E83 (G := G) (x0 * x1) x2 ((Th.c_h : G) * x0) x3
  have i1 := T4_E14 (G := G) x0 x1
  grind

theorem T4_E90 (x0 x1 x2 x3 : G) : (x0 * ((x0 * x1) * (x2 * ((x1 * x3) * x0)))) = (x0 * x1) := by
  have i0 := T4_E9 (G := G) ((x1 * x3) * x0) (x0 * x1) x2
  have i1 := T4_E20 (G := G) x1 x3 x0
  grind

theorem T4_E91 (x0 x1 x2 x3 : G) : (((x0 * ((x1 * x2) * x3)) * x3) * (x3 * x1)) = x3 := by
  have i0 := T4_E9 (G := G) (x0 * ((x1 * x2) * x3)) x3 (x3 * x1)
  have i1 := T4_E90 (G := G) x3 x1 x0 x2
  grind

theorem T4_E92 (x0 x1 x2 x3 : G) : (((x0 * (x1 * x2)) * x2) * (x2 * (x3 * x1))) = x2 := by
  have i0 := T4_E91 (G := G) x0 (x3 * x1) (x1 * ((Th.c_u : G) * x3)) x2
  have i1 := T4_E9 (G := G) x3 x1 (Th.c_u : G)
  grind

theorem T4_E100 (x0 x1 x2 : G) : (((Th.c_h : G) * (((Th.c_h : G) * x0) * x1)) * (x0 * x2)) = (((Th.c_h : G) * x0) * x1) := by
  have i0 := T4_E28 (G := G) ((Th.c_h : G) * x0) x1 x2
  have i1 := T4_E13 (G := G) x0
  grind

theorem T4_E108 (x0 x1 x2 : G) : (((Th.c_h : G) * x0) * (x1 * ((x0 * x2) * (Th.c_h : G)))) = x0 := by
  have i0 := T4_E48 (G := G) ((Th.c_h : G) * x0) x1 x2
  have i1 := T4_E13 (G := G) x0
  have i2 := T4_E13 (G := G) x0
  grind

theorem T4_E109 (x0 x1 x2 : G) : (((Th.c_h : G) * x0) * (((Th.c_h : G) * (x0 * x1)) * x2)) = x0 := by
  have i0 := T4_E108 (G := G) x0 ((Th.c_h : G) * (((Th.c_h : G) * (x0 * x1)) * x2)) x1
  have i1 := T4_E100 (G := G) (x0 * x1) x2 (Th.c_h : G)
  grind

theorem T4_E112 (x0 x1 x2 : G) : (((Th.c_h : G) * (x0 * x1)) * (((Th.c_h : G) * x1) * x2)) = (x0 * x1) := by
  have i0 := T4_E109 (G := G) (x0 * x1) (x1 * ((Th.c_u : G) * x0)) x2
  have i1 := T4_E9 (G := G) x0 x1 (Th.c_u : G)
  grind

theorem T4_E115 (x0 x1 x2 x3 : G) : (((x0 * x1) * x2) * (x2 * (x3 * ((Th.c_h : G) * x1)))) = x2 := by
  have i0 := T4_E92 (G := G) ((Th.c_h : G) * (x0 * x1)) ((Th.c_h : G) * x1) x2 x3
  have i1 := T4_E112 (G := G) x0 x1 x2
  grind

theorem T4_E120 (x0 x1 x2 : G) : (((x0 * ((x1 * x2) * (Th.c_h : G))) * (x2 * (Th.c_h : G))) * (Th.c_h : G)) = (x2 * (Th.c_h : G)) := by
  have i0 := T4_E9 (G := G) (x0 * ((x1 * x2) * (Th.c_h : G))) (x2 * (Th.c_h : G)) (Th.c_h : G)
  have i1 := T4_E64 (G := G) x2 x0 x1
  grind

theorem T4_E123 (x0 x1 x2 : G) : ((x0 * ((Th.c_h : G) * (x1 * x2))) * (x1 * (Th.c_h : G))) = x1 := by
  have i0 := T4_E79 (G := G) (x1 * (Th.c_h : G)) x0 x2
  have i1 := T4_E11 (G := G) x1
  have i2 := T4_E11 (G := G) x1
  grind

theorem T4_E146 (x0 x1 : G) : (((Th.c_h : G) * ((Th.c_h : G) * x0)) * ((Th.c_h : G) * ((Th.c_h : G) * x1))) = ((Th.c_h : G) * ((Th.c_h : G) * (x0 * x1))) := by
  have i0 := T1 (G := G) x0 x1
  grind

theorem T4_E147 (x0 x1 x2 x3 : G) : (x0 * ((x0 * (x1 * x2)) * (x3 * (x2 * x0)))) = (x0 * (x1 * x2)) := by
  have i0 := T4_E9 (G := G) (x2 * x0) (x0 * (x1 * x2)) x3
  have i1 := T4_E9 (G := G) x2 x0 x1
  grind

theorem T4_E151 (x0 x1 x2 x3 : G) : ((((x0 * x1) * x2) * ((x1 * x3) * x0)) * x0) = ((x1 * x3) * x0) := by
  have i0 := T4_E20 (G := G) (x0 * x1) x2 ((x1 * x3) * x0)
  have i1 := T4_E20 (G := G) x1 x3 x0
  grind

theorem T4_E367 (x0 x1 x2 x3 : G) : (((x0 * ((Th.c_h : G) * x1)) * ((x2 * x1) * x3)) * x3) = ((x2 * x1) * x3) := by
  have i0 := T4_E9 (G := G) (x0 * ((Th.c_h : G) * x1)) ((x2 * x1) * x3) x3
  have i1 := T4_E115 (G := G) x2 x1 x3 x0
  grind

theorem T4_E389 (x0 x1 x2 : G) : (((x0 * x1) * (Th.c_h : G)) * ((x1 * (Th.c_h : G)) * x2)) = (((x0 * x1) * (Th.c_h : G)) * (Th.c_h : G)) := by
  have i0 := T4_E78 (G := G) ((x0 * x1) * (Th.c_h : G)) (x1 * (Th.c_h : G)) x2
  have i1 := T4_E120 (G := G) (Th.c_h : G) x0 x1
  grind

theorem T4_E390 (x0 x1 : G) : ((((x0 * x1) * (Th.c_h : G)) * (Th.c_h : G)) * x0) = ((x1 * (Th.c_h : G)) * x0) := by
  have i0 := T4_E151 (G := G) x0 x1 (Th.c_h : G) (Th.c_h : G)
  have i1 := T4_E389 (G := G) x0 x1 x0
  grind

theorem T4_E398 (x0 x1 x2 : G) : ((x0 * ((Th.c_h : G) * x1)) * ((Th.c_h : G) * (x1 * x2))) = ((Th.c_h : G) * ((Th.c_h : G) * (x1 * x2))) := by
  have i0 := T4_E79 (G := G) ((Th.c_h : G) * (x1 * x2)) x0 (x1 * (Th.c_h : G))
  have i1 := T4_E123 (G := G) (Th.c_h : G) x1 x2
  grind

theorem T4_E399 (x0 x1 : G) : (x0 * ((Th.c_h : G) * ((Th.c_h : G) * (x1 * x0)))) = (x0 * ((Th.c_h : G) * x1)) := by
  have i0 := T4_E147 (G := G) x0 (Th.c_h : G) x1 (Th.c_h : G)
  have i1 := T4_E398 (G := G) x0 x1 x0
  grind

theorem T4_E466 (x0 x1 : G) : (((Th.c_h : G) * x0) * ((Th.c_h : G) * ((Th.c_h : G) * x1))) = ((Th.c_h : G) * ((Th.c_h : G) * ((x0 * (Th.c_h : G)) * x1))) := by
  have i0 := T4_E146 (G := G) (x0 * (Th.c_h : G)) x1
  have i1 := T4_E11 (G := G) x0
  grind

theorem T4_E467 (x0 x1 : G) : (((Th.c_h : G) * ((Th.c_h : G) * x0)) * ((Th.c_h : G) * x1)) = ((Th.c_h : G) * ((Th.c_h : G) * (x0 * (x1 * (Th.c_h : G))))) := by
  have i0 := T4_E146 (G := G) x0 (x1 * (Th.c_h : G))
  have i1 := T4_E11 (G := G) x1
  grind

theorem T4_E606 (x0 x1 : G) : ((Th.c_h : G) * ((Th.c_h : G) * (((x0 * (Th.c_h : G)) * (Th.c_h : G)) * x1))) = (x0 * ((Th.c_h : G) * ((Th.c_h : G) * x1))) := by
  have i0 := T4_E466 (G := G) (x0 * (Th.c_h : G)) x1
  have i1 := T4_E11 (G := G) x0
  grind

theorem T4_E608 (x0 x1 : G) : ((Th.c_h : G) * ((Th.c_h : G) * (x0 * ((x1 * (Th.c_h : G)) * (Th.c_h : G))))) = (((Th.c_h : G) * ((Th.c_h : G) * x0)) * x1) := by
  have i0 := T4_E467 (G := G) x0 (x1 * (Th.c_h : G))
  have i1 := T4_E11 (G := G) x1
  grind

theorem T4_E616 (x0 x1 : G) : (x0 * (x1 * ((Th.c_h : G) * ((Th.c_h : G) * x0)))) = (x0 * (x1 * (Th.c_h : G))) := by
  have i0 := T4_E399 (G := G) x0 ((x1 * (Th.c_h : G)) * (Th.c_h : G))
  have i1 := T4_E606 (G := G) x1 x0
  have i2 := T4_E11 (G := G) (x1 * (Th.c_h : G))
  grind

theorem T4_E617 (x0 x1 : G) : ((x0 * (Th.c_h : G)) * (x1 * ((Th.c_h : G) * x0))) = ((x0 * (Th.c_h : G)) * (x1 * (Th.c_h : G))) := by
  have i0 := T4_E616 (G := G) (x0 * (Th.c_h : G)) x1
  have i1 := T4_E11 (G := G) x0
  grind

theorem T4_E633 (x0 x1 : G) : (((x0 * (Th.c_h : G)) * (Th.c_h : G)) * (x1 * x0)) = (((x0 * (Th.c_h : G)) * (Th.c_h : G)) * (x1 * (Th.c_h : G))) := by
  have i0 := T4_E617 (G := G) (x0 * (Th.c_h : G)) x1
  have i1 := T4_E11 (G := G) x0
  grind

theorem T4_E650 (x0 x1 x2 : G) : (((((x0 * (Th.c_h : G)) * (Th.c_h : G)) * (((x1 * (Th.c_h : G)) * x2) * x0)) * (Th.c_h : G)) * x1) = (Th.c_h : G) := by
  have i0 := T4_E47 (G := G) ((x0 * (Th.c_h : G)) * (Th.c_h : G)) x1 x2
  have i1 := T4_E633 (G := G) x0 ((x1 * (Th.c_h : G)) * x2)
  grind

theorem T4_E669 (x0 x1 x2 : G) : ((((((x0 * x1) * x2) * (Th.c_h : G)) * x0) * (Th.c_h : G)) * x1) = (Th.c_h : G) := by
  have i0 := T4_E650 (G := G) (x0 * ((x0 * x1) * x2)) x1 x0
  have i1 := T4_E85 (G := G) x1 (Th.c_h : G) x0 x2
  have i2 := T4_E390 (G := G) x0 ((x0 * x1) * x2)
  grind

theorem T4_E670 (x0 x1 x2 : G) : ((Th.c_h : G) * (x0 * ((((x1 * x0) * x2) * (Th.c_h : G)) * x1))) = x0 := by
  have i0 := T4_E20 (G := G) ((((x1 * x0) * x2) * (Th.c_h : G)) * x1) (Th.c_h : G) x0
  have i1 := T4_E669 (G := G) x1 x0 x2
  grind

theorem T4_E697 (x0 x1 x2 : G) : ((Th.c_h : G) * (x0 * ((((((x1 * (Th.c_h : G)) * x2) * x0) * x1) * (Th.c_h : G)) * (Th.c_h : G)))) = x0 := by
  have i0 := T4_E670 (G := G) x0 ((x1 * (Th.c_h : G)) * x2) x1
  have i1 := T4_E389 (G := G) (((x1 * (Th.c_h : G)) * x2) * x0) x1 x2
  grind

theorem T4_E750 (x0 x1 x2 : G) : (((Th.c_h : G) * ((Th.c_h : G) * x0)) * ((((x1 * (Th.c_h : G)) * x2) * x0) * x1)) = ((Th.c_h : G) * x0) := by
  have i0 := T4_E608 (G := G) x0 ((((x1 * (Th.c_h : G)) * x2) * x0) * x1)
  have i1 := T4_E697 (G := G) x0 x1 x2
  grind

theorem T4_E751 (x0 x1 x2 : G) : ((((x1 * (Th.c_h : G)) * x2) * x0) * x1) = (((Th.c_h : G) * x0) * x1) := by
  have i0 := T4_E367 (G := G) (Th.c_h : G) x0 ((x1 * (Th.c_h : G)) * x2) x1
  have i1 := T4_E750 (G := G) x0 x1 x2
  grind

theorem T4_E754 (x0 x1 x2 : G) : (((Th.c_h : G) * (x0 * ((x0 * x1) * x2))) * x1) = (x0 * x1) := by
  have i0 := T4_E751 (G := G) (x0 * ((x0 * x1) * x2)) x1 x0
  have i1 := T4_E85 (G := G) x1 (Th.c_h : G) x0 x2
  grind

theorem T4 (a : G) (b : G) (c : G) : (((Th.c_h : G) * (a * ((a * b) * c))) * b) = (a * b) := by
  have g0 := T4_E754 (G := G) a b c
  grind


theorem J1_E8 (x0 : G) : ((Th.c_u : G) * x0) = (Th.c_h : G) := by
  have i0 := Th.ax1 x0
  grind

theorem J1_E9 (x0 : G) : (x0 * (Th.c_u : G)) = (Th.c_h : G) := by
  have i0 := Th.ax2 x0
  grind

theorem J1_E10 (x0 x1 x2 : G) : ((x0 * x1) * (x1 * (x2 * x0))) = x1 := by
  have i0 := Th.ax0 x1 x0 x2
  grind

theorem J1_E11 : ((Th.c_h : G) * (Th.c_h : G)) = (Th.c_u : G) := by
  have i0 := J1_E10 (G := G) (Th.c_u : G) (Th.c_u : G) (Th.c_u : G)
  have i1 := J1_E8 (G := G) ((Th.c_u : G) * (Th.c_u : G))
  have i2 := J1_E9 (G := G) (Th.c_u : G)
  grind

theorem J1_E14 (x0 : G) : (((Th.c_h : G) * x0) * (Th.c_h : G)) = x0 := by
  have i0 := J1_E10 (G := G) (Th.c_h : G) x0 (Th.c_h : G)
  have i1 := J1_E11 (G := G)
  have i2 := J1_E9 (G := G) x0
  grind

theorem J1_E29 (x0 x1 x2 : G) : (((Th.c_h : G) * (x0 * x1)) * ((x0 * (Th.c_h : G)) * x2)) = (x0 * x1) := by
  have i0 := KS (G := G) x0 x1 x2
  grind

theorem J1_E102 (x0 x1 x2 : G) : (((Th.c_h : G) * (((Th.c_h : G) * x0) * x1)) * (x0 * x2)) = (((Th.c_h : G) * x0) * x1) := by
  have i0 := J1_E29 (G := G) ((Th.c_h : G) * x0) x1 x2
  have i1 := J1_E14 (G := G) x0
  grind

theorem J1 (a : G) (c : G) : (((Th.c_h : G) * (((Th.c_h : G) * a) * (c * (Th.c_h : G)))) * (a * (Th.c_h : G))) = (((Th.c_h : G) * a) * (c * (Th.c_h : G))) := by
  have g0 := J1_E102 (G := G) a (c * (Th.c_h : G)) (Th.c_h : G)
  grind


theorem J2_E8 (x0 : G) : ((Th.c_u : G) * x0) = (Th.c_h : G) := by
  have i0 := Th.ax1 x0
  grind

theorem J2_E9 (x0 : G) : (x0 * (Th.c_u : G)) = (Th.c_h : G) := by
  have i0 := Th.ax2 x0
  grind

theorem J2_E10 (x0 x1 x2 : G) : ((x0 * x1) * (x1 * (x2 * x0))) = x1 := by
  have i0 := Th.ax0 x1 x0 x2
  grind

theorem J2_E12 (x0 : G) : ((Th.c_h : G) * (x0 * (Th.c_h : G))) = x0 := by
  have i0 := J2_E10 (G := G) (Th.c_u : G) x0 (Th.c_u : G)
  have i1 := J2_E8 (G := G) x0
  have i2 := J2_E9 (G := G) (Th.c_u : G)
  grind

theorem J2_E30 (x0 x1 x2 : G) : (((Th.c_h : G) * (x0 * ((x0 * x1) * x2))) * x1) = (x0 * x1) := by
  have i0 := T4 (G := G) x0 x1 x2
  grind

theorem J2_E103 (x0 x1 : G) : (((Th.c_h : G) * ((Th.c_h : G) * (x0 * x1))) * (x0 * (Th.c_h : G))) = x0 := by
  have i0 := J2_E30 (G := G) (Th.c_h : G) (x0 * (Th.c_h : G)) x1
  have i1 := J2_E12 (G := G) x0
  have i2 := J2_E12 (G := G) x0
  grind

theorem J2_E104 (x0 x1 : G) : (((Th.c_h : G) * ((Th.c_h : G) * x0)) * ((x1 * x0) * (Th.c_h : G))) = (x1 * x0) := by
  have i0 := J2_E103 (G := G) (x1 * x0) (x0 * ((Th.c_u : G) * x1))
  have i1 := J2_E10 (G := G) x1 x0 (Th.c_u : G)
  grind

theorem J2_E142 (x0 x1 : G) : (((Th.c_h : G) * x0) * ((x1 * (x0 * (Th.c_h : G))) * (Th.c_h : G))) = (x1 * (x0 * (Th.c_h : G))) := by
  have i0 := J2_E104 (G := G) (x0 * (Th.c_h : G)) x1
  have i1 := J2_E12 (G := G) x0
  grind

theorem J2 (a : G) (c : G) : (((Th.c_h : G) * a) * ((((Th.c_h : G) * c) * (a * (Th.c_h : G))) * (Th.c_h : G))) = (((Th.c_h : G) * c) * (a * (Th.c_h : G))) := by
  have g0 := J2_E142 (G := G) a ((Th.c_h : G) * c)
  grind


section
variable (hTC : ∀ x0 x1 : G, (x0 * ((x1 * (Th.c_h : G)) * (Th.c_h : G))) = (x1 * ((x0 * (Th.c_h : G)) * (Th.c_h : G))))
include hTC
theorem ASSOC_E11 (x0 : G) : ((Th.c_u : G) * x0) = (Th.c_h : G) := by
  have i0 := Th.ax1 x0
  grind

theorem ASSOC_E12 (x0 : G) : (x0 * (Th.c_u : G)) = (Th.c_h : G) := by
  have i0 := Th.ax2 x0
  grind

theorem ASSOC_E13 (x0 x1 x2 : G) : ((x0 * x1) * (x1 * (x2 * x0))) = x1 := by
  have i0 := Th.ax0 x1 x0 x2
  grind

theorem ASSOC_E14 : ((Th.c_h : G) * (Th.c_h : G)) = (Th.c_u : G) := by
  have i0 := ASSOC_E13 (G := G) hTC (Th.c_u : G) (Th.c_u : G) (Th.c_u : G)
  have i1 := ASSOC_E11 (G := G) hTC ((Th.c_u : G) * (Th.c_u : G))
  have i2 := ASSOC_E12 (G := G) hTC (Th.c_u : G)
  grind

theorem ASSOC_E17 (x0 : G) : (((Th.c_h : G) * x0) * (Th.c_h : G)) = x0 := by
  have i0 := ASSOC_E13 (G := G) hTC (Th.c_h : G) x0 (Th.c_h : G)
  have i1 := ASSOC_E14 (G := G) hTC
  have i2 := ASSOC_E12 (G := G) hTC x0
  grind

theorem ASSOC_E18 (x0 x1 : G) : (((Th.c_h : G) * x0) * (x0 * x1)) = x0 := by
  have i0 := ASSOC_E13 (G := G) hTC (Th.c_h : G) x0 ((Th.c_h : G) * x1)
  have i1 := ASSOC_E17 (G := G) hTC x1
  grind

theorem ASSOC_E29 (x0 x1 x2 : G) : ((((Th.c_h : G) * (x0 * x1)) * x2) * (x1 * (Th.c_h : G))) = x1 := by
  have i0 := T5 (G := G) x0 x1 x2
  grind

theorem ASSOC_E33 (x0 x1 x2 : G) : (((Th.c_h : G) * (x0 * ((x0 * x1) * x2))) * x1) = (x0 * x1) := by
  have i0 := T4 (G := G) x0 x1 x2
  grind

theorem ASSOC_E34 (x0 x1 : G) : (x0 * ((x1 * (Th.c_h : G)) * (Th.c_h : G))) = (x1 * ((x0 * (Th.c_h : G)) * (Th.c_h : G))) := by
  have i0 := hTC x0 x1
  grind

theorem ASSOC_E48 (x0 x1 x2 : G) : ((((Th.c_h : G) * x0) * x1) * ((x0 * x2) * (Th.c_h : G))) = (x0 * x2) := by
  have i0 := ASSOC_E29 (G := G) hTC ((Th.c_h : G) * x0) (x0 * x2) x1
  have i1 := ASSOC_E18 (G := G) hTC x0 x2
  grind

theorem ASSOC_E52 (x0 x1 : G) : (((Th.c_h : G) * x1) * ((x0 * (Th.c_h : G)) * (Th.c_h : G))) = (x0 * (x1 * (Th.c_h : G))) := by
  have i0 := ASSOC_E34 (G := G) hTC x0 ((Th.c_h : G) * x1)
  have i1 := ASSOC_E17 (G := G) hTC x1
  grind

theorem ASSOC_E53 (x0 x1 x2 : G) : ((x0 * ((x1 * x2) * (Th.c_h : G))) * (x2 * (Th.c_h : G))) = x2 := by
  have i0 := ASSOC_E29 (G := G) hTC x1 x2 ((x0 * (Th.c_h : G)) * (Th.c_h : G))
  have i1 := ASSOC_E52 (G := G) hTC x0 (x1 * x2)
  grind

theorem ASSOC_E64 (x0 x1 : G) : (((Th.c_h : G) * x0) * (x1 * (Th.c_h : G))) = (((Th.c_h : G) * x1) * (x0 * (Th.c_h : G))) := by
  have i0 := ASSOC_E52 (G := G) hTC ((Th.c_h : G) * x1) x0
  have i1 := ASSOC_E17 (G := G) hTC x1
  grind

theorem ASSOC_E68 (x0 x1 x2 : G) : ((x0 * (x1 * (Th.c_h : G))) * ((x1 * x2) * (Th.c_h : G))) = (x1 * x2) := by
  have i0 := ASSOC_E48 (G := G) hTC x1 ((x0 * (Th.c_h : G)) * (Th.c_h : G)) x2
  have i1 := ASSOC_E52 (G := G) hTC x0 x1
  grind

theorem ASSOC_E153 (x0 x1 x2 : G) : (((Th.c_h : G) * x0) * ((x1 * (x0 * x2)) * (Th.c_h : G))) = (x1 * (x0 * (Th.c_h : G))) := by
  have i0 := ASSOC_E33 (G := G) hTC x1 (x0 * (Th.c_h : G)) ((x0 * x2) * (Th.c_h : G))
  have i1 := ASSOC_E68 (G := G) hTC x1 x0 x2
  have i2 := ASSOC_E64 (G := G) hTC (x1 * (x0 * x2)) x0
  grind

theorem ASSOC_E238 (x0 x1 x2 : G) : (((Th.c_h : G) * (x0 * x1)) * ((x2 * x1) * (Th.c_h : G))) = (x0 * ((x2 * x1) * (Th.c_h : G))) := by
  have i0 := ASSOC_E33 (G := G) hTC x0 ((x2 * x1) * (Th.c_h : G)) (x1 * (Th.c_h : G))
  have i1 := ASSOC_E53 (G := G) hTC x0 x2 x1
  grind

theorem ASSOC_E610 (x0 x1 x2 : G) : (x0 * ((x1 * x2) * (Th.c_h : G))) = (x1 * ((x0 * x2) * (Th.c_h : G))) := by
  have i0 := ASSOC_E153 (G := G) hTC (x0 * x2) x1 (x2 * ((Th.c_u : G) * x0))
  have i1 := ASSOC_E13 (G := G) hTC x0 x2 (Th.c_u : G)
  have i2 := ASSOC_E238 (G := G) hTC x0 x2 x1
  grind

theorem ASSOC (a : G) (b : G) (c : G) : (((Th.c_h : G) * (((Th.c_h : G) * a) * (b * (Th.c_h : G)))) * (c * (Th.c_h : G))) = (((Th.c_h : G) * a) * ((((Th.c_h : G) * b) * (c * (Th.c_h : G))) * (Th.c_h : G))) := by
  have g0 := ASSOC_E64 (G := G) hTC a b
  have g1 := ASSOC_E64 (G := G) hTC (((Th.c_h : G) * b) * (a * (Th.c_h : G))) c
  have g2 := ASSOC_E64 (G := G) hTC b c
  have g3 := ASSOC_E610 (G := G) hTC ((Th.c_h : G) * a) ((Th.c_h : G) * c) (b * (Th.c_h : G))
  have g4 := ASSOC_E64 (G := G) hTC a b
  grind


end

end KBProof
