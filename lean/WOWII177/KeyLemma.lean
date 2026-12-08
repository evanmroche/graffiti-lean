import WOWII177.Connect

/-!
# WOWII Conjecture 177: `k − 1` vertices of `B` can be left out (Lemma 7 of `proof_177.md`)

Setting: `G` connected, `A` independent, `B = V \ A`, `w ∈ A`, `k ≥ 1` with `deg a ≥ k` for every
`a ∈ A \ {w}`, and `a₀ ∈ A \ {w}`, `K` as produced by Lemma 6 (`exists_key_vertex`): `K` is the
component of `G − N[a₀]` containing `w`, and the key claim holds. Then there is `X ⊆ B` with
`|X| = k − 1` such that
* (i) `G − X` is connected;
* (ii) every `x ∈ X` is adjacent to `a₀` or has a neighbour in `B \ X`;
* (iii) `w` has a neighbour in `B \ X`;
* (iv) every `a ∈ A \ {w}` has a neighbour in `B \ X`.

## Helper lemmas

* `ReachIn.induction_on`: a property that holds at `x` and propagates along edges inside `D`
  holds at every `y` with `ReachIn G D x y`.
* `ReachIn.exists_adj_of_ne`: if `ReachIn G D x y` and `x ≠ y`, then `x` has a neighbour in `D`.
* `reachIn_iff_exists_walk`: `ReachIn G D x y` iff some walk of `G` from `x` to `y` has all its
  vertices in `D`.
* `exists_adj_out_of_mem`: in a connected graph, a set that is neither empty nor everything has an
  edge leaving it.
* `exists_nonseparating_vertex` (Lemma 4): a connected set `P` with `r ∈ P` has a vertex `z ∈ P`
  such that `P \ {z}` is still connected from `r`, and `z = r` or `z` has a neighbour in `P`.
-/

open Finset SimpleGraph

namespace WOWII177

set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

/-- Induction along walks inside `D`: a property that holds at `x` and propagates along edges of
`G[D]` holds at every vertex joined to `x` inside `D`. -/
theorem ReachIn.induction_on {D : Finset V} {x y : V} (h : ReachIn G D x y) (P : V → Prop)
    (hx : P x) (hstep : ∀ u v, u ∈ D → v ∈ D → G.Adj u v → P u → P v) : P y := by
  obtain ⟨hx', hy', ⟨p⟩⟩ := h
  suffices H : ∀ (a b : (D : Set V)) (_ : (G.induce (D : Set V)).Walk a b), P a.1 → P b.1 from
    H _ _ p hx
  intro a b q
  induction q with
  | nil => exact id
  | @cons a b c hab _ ih => exact fun ha => ih (hstep a.1 b.1 a.2 b.2 hab ha)

/-- If `x ≠ y` are joined inside `D`, then `x` has a neighbour in `D`. -/
theorem ReachIn.exists_adj_of_ne {D : Finset V} {x y : V} (h : ReachIn G D x y) (hxy : x ≠ y) :
    ∃ u ∈ D, G.Adj x u := by
  have := h.induction_on (fun t => t = x ∨ ∃ u ∈ D, G.Adj x u) (Or.inl rfl)
    (fun u v _ hv huv hu => by
      rcases hu with rfl | hu
      · exact Or.inr ⟨v, hv, huv⟩
      · exact Or.inr hu)
  rcases this with h' | h'
  · exact absurd h'.symm hxy
  · exact h'

/-- `ReachIn G D x y` iff some walk of `G` from `x` to `y` has all its vertices in `D`. -/
theorem reachIn_iff_exists_walk {D : Finset V} {x y : V} :
    ReachIn G D x y ↔ ∃ p : G.Walk x y, ∀ t ∈ p.support, t ∈ D := by
  constructor
  · intro h
    refine h.induction_on (fun u => ∃ p : G.Walk x u, ∀ t ∈ p.support, t ∈ D)
      ⟨Walk.nil, fun t ht => ?_⟩ ?_
    · rw [Walk.support_nil, List.mem_singleton] at ht
      exact ht ▸ h.left_mem
    · rintro u v - hv huv ⟨p, hp⟩
      refine ⟨p.concat huv, fun t ht => ?_⟩
      rw [Walk.support_concat, List.mem_append, List.mem_singleton] at ht
      rcases ht with ht | rfl
      · exact hp t ht
      · exact hv
  · rintro ⟨p, hp⟩
    induction p with
    | nil => exact ReachIn.refl (hp _ (List.mem_singleton_self _))
    | @cons a b c hab q ih =>
      have hb : b ∈ D := hp _ (List.mem_cons_of_mem _ q.start_mem_support)
      exact (ReachIn.of_adj (hp _ List.mem_cons_self) hb hab).trans
        (ih fun t ht => hp t (List.mem_cons_of_mem _ ht))

/-- In a connected graph, a set `S` with `x ∈ S` and `y ∉ S` has an edge leaving it. -/
theorem exists_adj_out_of_mem (hG : G.Connected) {S : Finset V} {x y : V} (hx : x ∈ S)
    (hy : y ∉ S) : ∃ u ∈ S, ∃ v, v ∉ S ∧ G.Adj u v := by
  obtain ⟨p⟩ := hG.preconnected x y
  obtain ⟨d, -, hu, hv⟩ := p.exists_boundary_dart (S : Set V) hx hy
  exact ⟨d.fst, hu, d.snd, hv, d.adj⟩

/-- **Lemma 4** (removing a farthest vertex). Let `P` be a set all of whose vertices are joined
to `r ∈ P` inside `P`. Then some `z ∈ P` (a vertex farthest from `r` in `G[P]`) satisfies: every
`v ∈ P \ {z}` is joined to `r` inside `P \ {z}`, and either `z = r` or `z` has a neighbour in `P`
other than itself. -/
theorem exists_nonseparating_vertex {P : Finset V} {r : V} (hr : r ∈ P)
    (hP : ∀ v ∈ P, ReachIn G P r v) :
    ∃ z ∈ P, (∀ v ∈ P, v ≠ z → ReachIn G (P.erase z) r v) ∧
      (z = r ∨ ∃ u ∈ P, u ≠ z ∧ G.Adj z u) := by
  let S : V → Set ℕ := fun v => {n | ∃ p : G.Walk r v, p.length = n ∧ ∀ t ∈ p.support, t ∈ P}
  have hS : ∀ v ∈ P, (S v).Nonempty := fun v hv => by
    obtain ⟨p, hp⟩ := reachIn_iff_exists_walk.1 (hP v hv)
    exact ⟨p.length, p, rfl, hp⟩
  obtain ⟨z, hz, hmax⟩ := P.exists_max_image (fun v => sInf (S v)) ⟨r, hr⟩
  refine ⟨z, hz, fun v hv hvz => ?_, ?_⟩
  · obtain ⟨p, hplen, hpP⟩ := Nat.sInf_mem (hS v hv)
    have hzp : z ∉ p.support := by
      intro hzp
      have h1 : sInf (S z) ≤ (p.takeUntil z hzp).length :=
        Nat.sInf_le ⟨_, rfl, fun t ht => hpP t (p.support_takeUntil_subset_support hzp ht)⟩
      have h2 := hmax v hv
      have h3 := congrArg Walk.length (p.take_spec hzp)
      rw [Walk.length_append] at h3
      have h4 : (p.dropUntil z hzp).length ≠ 0 := fun h0 => hvz (Walk.eq_of_length_eq_zero h0).symm
      omega
    exact reachIn_iff_exists_walk.2
      ⟨p, fun t ht => mem_erase.2 ⟨fun h => hzp (h ▸ ht), hpP t ht⟩⟩
  · by_cases hzr : z = r
    · exact Or.inl hzr
    · obtain ⟨u, hu, hzu⟩ := (hP z hz).symm.exists_adj_of_ne hzr
      exact Or.inr ⟨u, hu, hzu.ne.symm, hzu⟩

variable [DecidableRel G.Adj]

/-- **Lemma 7.** -/
theorem exists_removable_set (hG : G.Connected) {A : Finset V} (hA : G.IsIndepSet (A : Set V))
    {w a₀ : V} (hw : w ∈ A) (ha₀ : a₀ ∈ A) (ha₀w : a₀ ≠ w) {k : ℕ} (hk : 1 ≤ k)
    (hdeg : ∀ a ∈ A, a ≠ w → k ≤ G.degree a) {K : Finset V}
    (hwK : w ∈ K) (hKa₀ : ∀ v ∈ K, v ≠ a₀ ∧ ¬ G.Adj a₀ v)
    (hKclosed : ∀ v ∈ K, ∀ u, G.Adj v u → u ∈ K ∨ G.Adj a₀ u)
    (hKconn : ∀ v ∈ K, ReachIn G K w v)
    (hkey : ∀ a ∈ A, a ∉ K → a ≠ a₀ → ∀ u, G.Adj a₀ u → (∃ v ∈ K, G.Adj u v) → G.Adj a u) :
    ∃ X : Finset V, Disjoint X A ∧ X.card + 1 = k ∧
      (∀ x y, x ∉ X → y ∉ X → ReachIn G Xᶜ x y) ∧
      (∀ x ∈ X, G.Adj a₀ x ∨ ∃ y, y ∉ A ∧ y ∉ X ∧ G.Adj x y) ∧
      (∃ y, y ∉ A ∧ y ∉ X ∧ G.Adj w y) ∧
      (∀ a ∈ A, a ≠ w → ∃ y, y ∉ A ∧ y ∉ X ∧ G.Adj a y) := by
  classical
  have : Nonempty V := ⟨w⟩
  -- independence of `A`
  have hindep : ∀ a ∈ A, ∀ u, G.Adj a u → u ∉ A := fun a ha u hau huA => hA ha huA hau.ne hau
  have ha₀N : ∀ u, G.Adj a₀ u → u ∉ A := hindep a₀ ha₀
  -- `R = V \ N[a₀]`
  set R : Finset V := univ.filter (fun v => v ≠ a₀ ∧ ¬ G.Adj a₀ v) with hRdef
  have hmemR : ∀ v, v ∈ R ↔ v ≠ a₀ ∧ ¬ G.Adj a₀ v := fun v => by simp [hRdef]
  have hRadj : ∀ v ∈ R, ∀ u, G.Adj v u → u ∈ R ∨ G.Adj a₀ u := by
    intro v hv u hvu
    by_cases hu : G.Adj a₀ u
    · exact Or.inr hu
    · refine Or.inl ((hmemR u).2 ⟨?_, hu⟩)
      rintro rfl
      exact ((hmemR v).1 hv).2 hvu.symm
  have hKR : K ⊆ R := fun v hv => (hmemR v).2 (hKa₀ v hv)
  -- components of `G[R]`
  set comp : V → Finset V := fun v => R.filter (fun u => ReachIn G R v u) with hcompdef
  have hmemcomp : ∀ v u, u ∈ comp v ↔ ReachIn G R v u := by
    intro v u
    simp only [hcompdef, mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨h.right_mem, h⟩⟩
  have hcompR : ∀ v, comp v ⊆ R := fun v => filter_subset _ _
  have hself : ∀ v ∈ R, v ∈ comp v := fun v hv => (hmemcomp v v).2 (ReachIn.refl hv)
  have hcompeq : ∀ v u, u ∈ comp v → comp u = comp v := by
    intro v u hu
    have hvu := (hmemcomp v u).1 hu
    ext t
    rw [hmemcomp, hmemcomp]
    exact ⟨fun h => hvu.trans h, fun h => hvu.symm.trans h⟩
  have hcompadj : ∀ v x y, x ∈ comp v → y ∈ R → G.Adj x y → y ∈ comp v := by
    intro v x y hx hy hxy
    rw [hmemcomp] at hx ⊢
    exact hx.trans (ReachIn.of_adj hx.right_mem hy hxy)
  have hcompconn : ∀ v x y, x ∈ comp v → y ∈ comp v → ReachIn G (comp v) x y := by
    have h1 : ∀ v u, u ∈ comp v → ReachIn G (comp v) v u := by
      intro v u hu
      have hvu := (hmemcomp v u).1 hu
      exact hvu.induction_on (fun t => ReachIn G (comp v) v t)
        (ReachIn.refl (hself v hvu.left_mem))
        (fun a b _ hb hab hva => hva.trans
          (ReachIn.of_adj hva.right_mem (hcompadj v a b hva.right_mem hb hab) hab))
    intro v x y hx hy
    exact (h1 v x hx).symm.trans (h1 v y hy)
  -- `K` is the component of `w`
  have hKcomp : ∀ u, u ∈ K ↔ u ∈ comp w := by
    intro u
    rw [hmemcomp]
    refine ⟨fun hu => (hKconn u hu).mono hKR, fun h => ?_⟩
    exact h.induction_on (· ∈ K) hwK
      (fun a b _ hb hab ha => (hKclosed a ha b hab).resolve_right ((hmemR b).1 hb).2)
  -- `y* ∈ W` (Lemma 6(c))
  obtain ⟨u₀, hu₀K, ys, hysK, hu₀ys⟩ := exists_adj_out_of_mem hG hwK (fun h => (hKa₀ a₀ h).1 rfl)
  have hys : G.Adj a₀ ys := (hKclosed u₀ hu₀K ys hu₀ys).resolve_left hysK
  -- pure components
  set Pures : Finset (Finset V) :=
    (R.filter (fun v => ∀ u ∈ comp v, u ∉ A)).image comp with hPuresdef
  have hmemPures : ∀ P, P ∈ Pures ↔ ∃ v ∈ R, (∀ u ∈ comp v, u ∉ A) ∧ comp v = P := by
    intro P
    simp only [hPuresdef, mem_image, mem_filter, and_assoc]
  have hPure_data : ∀ P ∈ Pures, ∃ y r z, G.Adj a₀ y ∧ r ∈ P ∧ G.Adj y r ∧ z ∈ P ∧
      (∀ v ∈ P, v ≠ z → ReachIn G (P.erase z) r v) ∧ (z = r ∨ ∃ u ∈ P, u ≠ z ∧ G.Adj z u) := by
    intro P hP
    obtain ⟨v, hvR, -, rfl⟩ := (hmemPures P).1 hP
    obtain ⟨r, hr, y, hy, hry⟩ := exists_adj_out_of_mem hG (hself v hvR)
      (fun h => ((hmemR a₀).1 (hcompR v h)).1 rfl)
    have hy' : G.Adj a₀ y := by
      rcases hRadj r (hcompR v hr) y hry with h | h
      · exact absurd (hcompadj v r y hr h hry) hy
      · exact h
    obtain ⟨z, hz, hz1, hz2⟩ := exists_nonseparating_vertex hr (fun t ht => hcompconn v r t hr ht)
    exact ⟨y, r, z, hy', hr, hry.symm, hz, hz1, hz2⟩
  choose! yP rP zP hyP hrP hyrP hzP hzP1 hzP2 using hPure_data
  have hPpure : ∀ P ∈ Pures, ∀ u ∈ P, u ∉ A := by
    intro P hP u hu
    obtain ⟨v, -, hv, rfl⟩ := (hmemPures P).1 hP
    exact hv u hu
  have hPR : ∀ P ∈ Pures, P ⊆ R := by
    intro P hP
    obtain ⟨v, -, -, rfl⟩ := (hmemPures P).1 hP
    exact hcompR v
  have hPcomp : ∀ P ∈ Pures, ∀ u ∈ P, comp u = P := by
    intro P hP u hu
    obtain ⟨v, -, -, rfl⟩ := (hmemPures P).1 hP
    exact hcompeq v u hu
  have hPdisj : ∀ P ∈ Pures, ∀ Q ∈ Pures, ∀ u, u ∈ P → u ∈ Q → P = Q := by
    intro P hP Q hQ u huP huQ
    rw [← hPcomp P hP u huP, hPcomp Q hQ u huQ]
  -- the sets `Y` and `Z`
  set Y : Finset V := insert ys (Pures.image yP) with hYdef
  set Z : Finset V := (G.neighborFinset a₀ \ Y) ∪ Pures.image zP with hZdef
  have hYcard : Y.card ≤ Pures.card + 1 := by
    have h1 : Y.card ≤ (Pures.image yP).card + 1 := card_insert_le _ _
    have h2 := card_image_le (s := Pures) (f := yP)
    omega
  have hzinj : (Pures.image zP).card = Pures.card := by
    refine card_image_of_injOn (fun P hP Q hQ h => hPdisj P hP Q hQ (zP P) (hzP P hP) ?_)
    rw [h]
    exact hzP Q hQ
  have hdisjZ : Disjoint (G.neighborFinset a₀ \ Y) (Pures.image zP) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    obtain ⟨P, hP, rfl⟩ := mem_image.1 hx2
    exact ((hmemR _).1 (hPR P hP (hzP P hP))).2 ((mem_neighborFinset _ _ _).1 (mem_sdiff.1 hx1).1)
  have hZcard : k - 1 ≤ Z.card := by
    rw [hZdef, card_union_of_disjoint hdisjZ, hzinj]
    have h1 := card_sdiff_add_card (G.neighborFinset a₀) Y
    have h2 := card_le_card (subset_union_left (s₁ := G.neighborFinset a₀) (s₂ := Y))
    have h3 : k ≤ (G.neighborFinset a₀).card := by
      rw [card_neighborFinset_eq_degree]
      exact hdeg a₀ ha₀ ha₀w
    omega
  obtain ⟨X, hXZ, hXcard⟩ := exists_subset_card_eq hZcard
  -- facts about `X`
  have hXcases : ∀ x ∈ X, (G.Adj a₀ x ∧ x ∉ Y) ∨ ∃ P ∈ Pures, zP P = x := by
    intro x hx
    rcases mem_union.1 (hXZ hx) with h | h
    · rw [mem_sdiff, mem_neighborFinset] at h
      exact Or.inl h
    · exact Or.inr (mem_image.1 h)
  have hXR : ∀ x ∈ X, x ∈ R → ∃ P ∈ Pures, zP P = x := by
    intro x hx hxR
    rcases hXcases x hx with h | h
    · exact absurd h.1 ((hmemR x).1 hxR).2
    · exact h
  have hYX : ∀ y ∈ Y, G.Adj a₀ y → y ∉ X := by
    intro y hy hay hyX
    rcases hXcases y hyX with h | ⟨P, hP, rfl⟩
    · exact h.2 hy
    · exact ((hmemR _).1 (hPR P hP (hzP P hP))).2 hay
  have hysX : ys ∉ X := hYX ys (mem_insert_self _ _) hys
  have hyPX : ∀ P ∈ Pures, yP P ∉ X := fun P hP =>
    hYX _ (mem_insert_of_mem (mem_image_of_mem _ hP)) (hyP P hP)
  have hXA : Disjoint X A := by
    rw [Finset.disjoint_left]
    intro x hx hxA
    rcases hXcases x hx with h | ⟨P, hP, rfl⟩
    · exact ha₀N x h.1 hxA
    · exact hPpure P hP _ (hzP P hP) hxA
  have hXP : ∀ P ∈ Pures, ∀ x ∈ X, x ∈ P → x = zP P := by
    intro P hP x hx hxP
    obtain ⟨Q, hQ, rfl⟩ := hXR x hx (hPR P hP hxP)
    rw [hPdisj P hP Q hQ _ hxP (hzP Q hQ)]
  have hXC : ∀ v, (∃ a ∈ comp v, a ∈ A) → ∀ x ∈ comp v, x ∉ X := by
    rintro v ⟨a, ha, haA⟩ x hx hxX
    obtain ⟨P, hP, rfl⟩ := hXR _ hxX (hcompR v hx)
    have hvP : comp v = P := (hcompeq v _ hx).symm.trans (hPcomp P hP _ (hzP P hP))
    exact hPpure P hP a (hvP ▸ ha) haA
  have hKX : ∀ x ∈ K, x ∉ X := fun x hx =>
    hXC w ⟨w, (hKcomp w).1 hwK, hw⟩ x ((hKcomp x).1 hx)
  have ha₀X : a₀ ∉ X := fun h => Finset.disjoint_left.1 hXA h ha₀
  -- (i): every vertex outside `X` is joined to `a₀` outside `X`
  have hreach : ∀ v, v ∉ X → ReachIn G Xᶜ a₀ v := by
    have ha₀' : a₀ ∈ Xᶜ := mem_compl.2 ha₀X
    have hys' : ReachIn G Xᶜ a₀ ys := ReachIn.of_adj ha₀' (mem_compl.2 hysX) hys
    have hKXc : K ⊆ Xᶜ := fun x hx => mem_compl.2 (hKX x hx)
    have hw' : ReachIn G Xᶜ a₀ w := hys'.trans
      ((ReachIn.of_adj (mem_compl.2 hysX) (hKXc hu₀K) hu₀ys.symm).trans
        ((hKconn u₀ hu₀K).symm.mono hKXc))
    intro v hvX
    by_cases hva₀ : v = a₀
    · rw [hva₀]
      exact ReachIn.refl ha₀'
    by_cases hav : G.Adj a₀ v
    · exact ReachIn.of_adj ha₀' (mem_compl.2 hvX) hav
    have hvR : v ∈ R := (hmemR v).2 ⟨hva₀, hav⟩
    by_cases hvK : v ∈ K
    · exact hw'.trans ((hKconn v hvK).mono hKXc)
    by_cases hpure : ∀ u ∈ comp v, u ∉ A
    · -- `v` lies in a pure component `P`
      have hPP : comp v ∈ Pures := (hmemPures _).2 ⟨v, hvR, hpure, rfl⟩
      have hPXc : (comp v).erase (zP (comp v)) ⊆ Xᶜ := fun x hx =>
        mem_compl.2 fun hxX => (mem_erase.1 hx).1 (hXP _ hPP x hxX (mem_erase.1 hx).2)
      have hyr : ReachIn G Xᶜ a₀ (yP (comp v)) :=
        ReachIn.of_adj ha₀' (mem_compl.2 (hyPX _ hPP)) (hyP _ hPP)
      have hPv : ∀ t ∈ comp v, t ≠ zP (comp v) → ReachIn G Xᶜ a₀ t := by
        intro t ht htz
        have h1 := hzP1 _ hPP t ht htz
        exact hyr.trans ((ReachIn.of_adj (mem_compl.2 (hyPX _ hPP)) (hPXc h1.left_mem)
          (hyrP _ hPP)).trans (h1.mono hPXc))
      by_cases hvz : v = zP (comp v)
      · rcases hzP2 _ hPP with h | ⟨u, hu, huz, hzu⟩
        · have hvr : v = rP (comp v) := hvz.trans h
          rw [hvr] at hvX ⊢
          exact hyr.trans (ReachIn.of_adj (mem_compl.2 (hyPX _ hPP)) (mem_compl.2 hvX)
            (hyrP _ hPP))
        · rw [← hvz] at hzu
          exact (hPv u hu huz).trans (ReachIn.of_adj (mem_compl.2 fun huX => huz
            (hXP _ hPP u huX hu)) (mem_compl.2 hvX) hzu.symm)
      · exact hPv v (hself v hvR) hvz
    · -- `v` lies in a component `C ≠ K` that meets `A`
      push Not at hpure
      obtain ⟨a', ha'C, ha'A⟩ := hpure
      have ha'R := hcompR v ha'C
      have ha'K : a' ∉ K := by
        intro ha'K
        apply hvK
        rw [hKcomp, ← hcompeq w a' ((hKcomp a').1 ha'K), hcompeq v a' ha'C]
        exact hself v hvR
      have hadj := hkey a' ha'A ha'K ((hmemR a').1 ha'R).1 ys hys ⟨u₀, hu₀K, hu₀ys.symm⟩
      have hCX : comp v ⊆ Xᶜ := fun x hx => mem_compl.2 (hXC v ⟨a', ha'C, ha'A⟩ x hx)
      exact hys'.trans ((ReachIn.of_adj (mem_compl.2 hysX) (hCX ha'C) hadj.symm).trans
        ((hcompconn v a' v ha'C (hself v hvR)).mono hCX))
  refine ⟨X, hXA, by omega, fun x y hx hy => (hreach x hx).symm.trans (hreach y hy), ?_, ?_, ?_⟩
  · -- (ii)
    intro x hx
    rcases hXcases x hx with h | ⟨P, hP, rfl⟩
    · exact Or.inl h.1
    · right
      rcases hzP2 P hP with h | ⟨u, hu, huz, hzu⟩
      · refine ⟨yP P, ha₀N _ (hyP P hP), hyPX P hP, ?_⟩
        rw [h]
        exact (hyrP P hP).symm
      · exact ⟨u, hPpure P hP u hu, fun huX => huz (hXP P hP u huX hu), hzu⟩
  · -- (iii)
    by_cases hu₀w : u₀ = w
    · refine ⟨ys, ha₀N ys hys, hysX, ?_⟩
      rw [← hu₀w]
      exact hu₀ys
    · obtain ⟨u, huK, hwu⟩ := (hKconn u₀ hu₀K).exists_adj_of_ne (Ne.symm hu₀w)
      exact ⟨u, hindep w hw u hwu, hKX u huK, hwu⟩
  · -- (iv)
    intro a ha haw
    by_contra hcon
    push Not at hcon
    have hsub : G.neighborFinset a ⊆ X := by
      intro y hy
      rw [mem_neighborFinset] at hy
      by_contra hyX
      exact hcon y (hindep a ha y hy) hyX hy
    have h1 := card_le_card hsub
    rw [card_neighborFinset_eq_degree] at h1
    have h2 := hdeg a ha haw
    omega

end WOWII177
