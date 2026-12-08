import WOWII133.Infra

/-!
# WOWII Conjecture 133: the sparse regime (theorist B, Theorems 1 and 2)

Formalisation of Sections 2–7 of `work/proof_B.md`.

* `rad_add_l_le_path_of_l_le_rad_sub_one` (**Theorem 2**): `lavg ≤ rad - 1` ⇒ conjecture
  (from Chung's bound `two_mul_radius_le_path_add_one`, no C4 hypothesis needed).
* `eccent_toNat_add_two_le_path` (**Lemma 1**): `l(v) ≥ 2` ⇒ `path ≥ ecc(v) + 2`.
* `rad_add_l_le_path_of_sum_le_two_mul` (**Corollary 1**): `∑ l ≤ 2n` ⇒ conjecture.
* `sum_indepNeighborsCard_le_of_dist_le_two` (**Lemma 4**, generalised: also covers rad 1):
  some vertex of eccentricity `≤ 2` and `path ≤ 4` ⇒ `∑ l ≤ 2n`.
* `dist_le_three_of_path_le_five` (**Lemma 5**), `indepNeighborsCard_le_two_of_ecc_three`
  (**Lemma 6**), `sum_indepNeighborsCard_le_of_radius_three` (**Lemma 7**).
* `rad_add_three_le_path_or_sum_le` : `path ≥ rad + 3` or `∑ l ≤ 2n`.
* `rad_add_l_le_path_of_l_le_three` (**Theorem 1**): `lavg ≤ 3` ⇒ conjecture.
* `add_two_le_path_of_le_indepNeighborsCard_induce` (**Lemma 3**, greedy induced paths).
* `rad_add_l_le_path_of_l_le_max`: Theorems 1 + 2, `lavg ≤ max 3 (rad - 1)` ⇒ conjecture.

All results are `sorry`-free (axioms: `propext`, `Classical.choice`, `Quot.sound`).

## Notes on the informal proof (no mathematical error was found; deviations / small fixes)

* Corollary 1: we do not classify the graphs with all `l(v) ≤ 1` (K2, K3); in that case
  `∑ l ≤ n` and `path ≥ rad + 1` suffice.
* Lemma 4 is proved for any vertex `c` with `d(c, v) ≤ 2` for all `v` (so the `rad = 1` case of
  §7 is subsumed), and via per-vertex bounds `l(c) ≤ |A|`, `l(a) ≤ 1 + |N(a) ∩ B|`,
  `l(x) ≤ 1 + #(cross-edge partners of x)` instead of the global edge identity of §5 (iii).
  The structural core (iv)–(vi) "at most one cross edge" is `cross_unique`.
* Lemma 5: proof_B takes `d(v, z) = 4` and `d(y₂, x) = 3`; formally `d(v, z) ≥ 5` is excluded
  first by `dist + 1 ≤ path`, and `x` is taken on a geodesic from `y₂` to a vertex at
  distance `≥ 3`.
* Lemma 6 (S4): instead of "y₃ is not a leaf" + separation by `y₂`, we take the neighbour `t`
  of `y₃` on a geodesic from `y₃` to a vertex `u` with `d(y₂, u) = 3`; (S3) forces `t ~ y₂`,
  and if `d(v, t) = 3`, (S3) on `v y₁ y₂ t` forces the next vertex towards `u` to be `y₃`
  again, contradicting the distances. Same content as proof_B.
* Lemma 3 follows directly from the endpoint lemma `indepNeighborsCard_head_le` of `Infra`
  (the first vertex of a longest induced path has `l ≤ max 1 (path - 2)`), which is exactly the
  greedy counting of proof_B §4.
-/

open SimpleGraph Finset

set_option linter.unusedSectionVars false

namespace WOWII133

variable {α : Type*} [Fintype α] [DecidableEq α]

/-! ## Theorem 2 -/

section Thm2

variable {G : SimpleGraph α}

/-- **Theorem 2 (proof_B).** If `lavg ≤ rad - 1` then `rad + lavg ≤ path` (no C4 hypothesis
needed: this is Chung's bound `path ≥ 2 rad - 1`). -/
theorem rad_add_l_le_path_of_l_le_rad_sub_one (hG : G.Connected)
    (h : l G ≤ (G.radius.toNat : ℝ) - 1) : (G.radius.toNat : ℝ) + l G ≤ path G := by
  have h2 := two_mul_radius_le_path_add_one hG
  have h3 : ((2 * G.radius.toNat : ℕ) : ℝ) ≤ ((path G + 1 : ℕ) : ℝ) := by exact_mod_cast h2
  push_cast at h3
  linarith

end Thm2

/-! ## General helpers -/

section Helpers

variable {G : SimpleGraph α}

/-- Distance step: if `d(u, v) = k + 1` then `u` has a neighbour at distance `k` from `v`. -/
theorem exists_adj_dist_eq_of_dist_eq_succ (hG : G.Connected) {u v : α} {k : ℕ}
    (h : G.dist u v = k + 1) : ∃ w, G.Adj u w ∧ G.dist w v = k := by
  obtain ⟨p, hp⟩ := hG.exists_walk_length_eq_dist u v
  have hpos : 0 < p.length := by omega
  refine ⟨p.getVert 1, ?_, ?_⟩
  · have := p.adj_getVert_succ (i := 0) hpos
    simpa using this
  · have := p.dist_getVert_of_length_eq_dist hp (i := 1) (j := p.length) (by omega) le_rfl
    rw [p.getVert_length] at this
    omega

/-- Two vertices at distance two have a common neighbour. -/
theorem exists_common_adj_of_dist_eq_two (hG : G.Connected) {u v : α} (h : G.dist u v = 2) :
    ∃ w, G.Adj u w ∧ G.Adj w v := by
  obtain ⟨w, huw, hwv⟩ := exists_adj_dist_eq_of_dist_eq_succ hG (k := 1) h
  exact ⟨w, huw, dist_eq_one_iff_adj.1 hwv⟩

/-- A geodesic from `v` to `z` as a list: an induced path with `d(v, z) + 1` vertices whose
`i`-th vertex is at distance `i` from `v` and `d(v,z) - i` from `z`. -/
theorem exists_geodesic_list (hG : G.Connected) (v z : α) :
    ∃ L : List α, G.isInducedPath L ∧ L.length = G.dist v z + 1 ∧
      ∀ i (hi : i < L.length), G.dist v L[i] = i ∧ G.dist L[i] z = G.dist v z - i := by
  obtain ⟨p, hp⟩ := hG.exists_walk_length_eq_dist v z
  refine ⟨p.support, p.isInducedPath_support_of_length_eq_dist hp, by
    rw [Walk.length_support, hp], fun i hi => ?_⟩
  rw [Walk.length_support] at hi
  rw [← p.getVert_eq_support_getElem (by omega)]
  have h1 := p.dist_getVert_of_length_eq_dist hp (Nat.zero_le i) (by omega)
  have h2 := p.dist_getVert_of_length_eq_dist hp (show i ≤ p.length by omega) le_rfl
  rw [p.getVert_zero] at h1
  rw [p.getVert_length] at h2
  exact ⟨by simpa using h1, by omega⟩

theorem dist_triangle' (hG : G.Connected) (x y z : α) : G.dist x z ≤ G.dist x y + G.dist y z :=
  hG.dist_triangle

/-- Adjacent vertices have distances to any third vertex differing by at most one. -/
theorem dist_le_dist_add_one_of_adj (hG : G.Connected) {x y : α} (hxy : G.Adj x y) (z : α) :
    G.dist z y ≤ G.dist z x + 1 := by
  have := hG.dist_triangle (u := z) (v := x) (w := y)
  rw [dist_eq_one_iff_adj.2 hxy] at this
  exact this

theorem ne_of_dist_ne {x y z : α} (h : G.dist z x ≠ G.dist z y) : x ≠ y := by
  rintro rfl; exact h rfl

theorem not_adj_of_dist_add_two_le (hG : G.Connected) {x y z : α}
    (h : G.dist z x + 2 ≤ G.dist z y) : ¬ G.Adj x y := by
  intro hxy
  have := dist_le_dist_add_one_of_adj hG hxy z
  omega

theorem not_adj_of_dist_add_two_le' (hG : G.Connected) {x y z : α}
    (h : G.dist z y + 2 ≤ G.dist z x) : ¬ G.Adj x y := by
  intro hxy
  exact not_adj_of_dist_add_two_le hG h hxy.symm

/-- An explicit induced `P₅` gives `path ≥ 5`. -/
theorem five_le_path_of {a b c d e : α} (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d)
    (hde : G.Adj d e)
    (hac : a ≠ c) (had : a ≠ d) (hae : a ≠ e) (hbd : b ≠ d) (hbe : b ≠ e) (hce : c ≠ e)
    (nac : ¬ G.Adj a c) (nad : ¬ G.Adj a d) (nae : ¬ G.Adj a e) (nbd : ¬ G.Adj b d)
    (nbe : ¬ G.Adj b e) (nce : ¬ G.Adj c e) : 5 ≤ path G := by
  have h : G.isInducedPath [a, b, c, d, e] := by
    refine isInducedPath_cons_cons.2 ⟨isInducedPath_cons_cons.2 ⟨isInducedPath_cons_cons.2
      ⟨isInducedPath_pair hde, ?_, hcd, ?_⟩, ?_, hbc, ?_⟩, ?_, hab, ?_⟩ <;>
    simp [hab.ne, hbc.ne, hcd.ne, *]
  simpa using length_le_path_of_isInducedPath G _ h

/-- An explicit induced `P₆` gives `path ≥ 6`. -/
theorem six_le_path_of {a b c d e f : α} (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d)
    (hde : G.Adj d e) (hef : G.Adj e f)
    (hac : a ≠ c) (had : a ≠ d) (hae : a ≠ e) (haf : a ≠ f) (hbd : b ≠ d) (hbe : b ≠ e)
    (hbf : b ≠ f) (hce : c ≠ e) (hcf : c ≠ f) (hdf : d ≠ f)
    (nac : ¬ G.Adj a c) (nad : ¬ G.Adj a d) (nae : ¬ G.Adj a e) (naf : ¬ G.Adj a f)
    (nbd : ¬ G.Adj b d) (nbe : ¬ G.Adj b e) (nbf : ¬ G.Adj b f) (nce : ¬ G.Adj c e)
    (ncf : ¬ G.Adj c f) (ndf : ¬ G.Adj d f) : 6 ≤ path G := by
  have h : G.isInducedPath [a, b, c, d, e, f] := by
    refine isInducedPath_cons_cons.2 ⟨isInducedPath_cons_cons.2 ⟨isInducedPath_cons_cons.2
      ⟨isInducedPath_cons_cons.2 ⟨isInducedPath_pair hef, ?_, hde, ?_⟩, ?_, hcd, ?_⟩, ?_, hbc,
        ?_⟩, ?_, hab, ?_⟩ <;>
    simp [hab.ne, hbc.ne, hcd.ne, hde.ne, *]
  simpa using length_le_path_of_isInducedPath G _ h

variable [DecidableRel G.Adj]

/-- In a C4-free graph, an independent set `S ⊆ N(v)` meets the closed neighbourhood of any
`y ≠ v` in at most one vertex. -/
theorem card_filter_closedNbhd_le_one (hC4 : ¬ HasC4 G) {v y : α} {S : Finset α}
    (hS : ∀ s ∈ S, G.Adj v s) (hind : G.IsIndepSet (S : Set α)) (hyv : y ≠ v) :
    (S.filter (fun s => s = y ∨ G.Adj s y)).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro s hs t ht
  rw [Finset.mem_filter] at hs ht
  by_contra hst
  obtain ⟨hs, hsy⟩ := hs
  obtain ⟨ht, hty⟩ := ht
  rcases hsy with rfl | hsy <;> rcases hty with rfl | hty
  · exact hst rfl
  · exact hind hs ht hst hty.symm
  · exact hind hs ht hst hsy
  · exact hst (eq_of_common_adj_of_not_hasC4 hC4 hyv.symm (hS s hs) hsy.symm (hS t ht)
      hty.symm)

theorem le_card_filter_not_closedNbhd (hC4 : ¬ HasC4 G) {v y : α} {S : Finset α}
    (hS : ∀ s ∈ S, G.Adj v s) (hind : G.IsIndepSet (S : Set α)) (hyv : y ≠ v) :
    S.card ≤ (S.filter (fun s => ¬ (s = y ∨ G.Adj s y))).card + 1 := by
  have h1 := card_filter_closedNbhd_le_one hC4 hS hind hyv
  have h2 := Finset.card_filter_add_card_filter_not (s := S) (fun s => s = y ∨ G.Adj s y)
  omega

theorem exists_mem_indep_not_closedNbhd (hC4 : ¬ HasC4 G) {v y : α} {S : Finset α}
    (hS : ∀ s ∈ S, G.Adj v s) (hind : G.IsIndepSet (S : Set α)) (hyv : y ≠ v)
    (hcard : 2 ≤ S.card) : ∃ s ∈ S, s ≠ y ∧ ¬ G.Adj s y := by
  have := le_card_filter_not_closedNbhd hC4 hS hind hyv
  obtain ⟨s, hs⟩ := Finset.card_pos.1 (show 0 < (S.filter (fun s => ¬ (s = y ∨ G.Adj s y))).card by omega)
  rw [Finset.mem_filter, not_or] at hs
  exact ⟨s, hs.1, hs.2⟩

theorem exists_two_mem_indep_not_closedNbhd (hC4 : ¬ HasC4 G) {v y : α} {S : Finset α}
    (hS : ∀ s ∈ S, G.Adj v s) (hind : G.IsIndepSet (S : Set α)) (hyv : y ≠ v)
    (hcard : 3 ≤ S.card) : ∃ w ∈ S, ∃ w' ∈ S, w ≠ w' ∧ (w ≠ y ∧ ¬ G.Adj w y) ∧
      (w' ≠ y ∧ ¬ G.Adj w' y) := by
  have := le_card_filter_not_closedNbhd hC4 hS hind hyv
  obtain ⟨w, hw, w', hw', hne⟩ := Finset.one_lt_card.1 (show 1 < (S.filter (fun s => ¬ (s = y ∨ G.Adj s y))).card by omega)
  rw [Finset.mem_filter, not_or] at hw hw'
  exact ⟨w, hw.1, w', hw'.1, hne, hw.2, hw'.2⟩

theorem exists_mem_indep_not_closedNbhd₂ (hC4 : ¬ HasC4 G) {v y y' : α} {S : Finset α}
    (hS : ∀ s ∈ S, G.Adj v s) (hind : G.IsIndepSet (S : Set α)) (hyv : y ≠ v) (hy'v : y' ≠ v)
    (hcard : 3 ≤ S.card) : ∃ s ∈ S, (s ≠ y ∧ ¬ G.Adj s y) ∧ (s ≠ y' ∧ ¬ G.Adj s y') := by
  have := le_card_filter_not_closedNbhd hC4 hS hind hyv
  set S1 := S.filter (fun s => ¬ (s = y ∨ G.Adj s y)) with hS1
  have hS1S : S1 ⊆ S := Finset.filter_subset _ _
  obtain ⟨s, hs, h⟩ := exists_mem_indep_not_closedNbhd hC4 (S := S1) (fun s hs => hS s (hS1S hs))
    (hind.mono (by exact_mod_cast hS1S)) hy'v (by omega)
  have hs' := hs
  rw [hS1, Finset.mem_filter, not_or] at hs'
  exact ⟨s, hs'.1, hs'.2, h⟩

end Helpers

/-! ## Lemma 1 and Corollary 1 -/

section Lemma1

variable {G : SimpleGraph α} [DecidableRel G.Adj]

/-- **Lemma 1 (proof_B).** In a connected C4-free graph, `l(v) ≥ 2` implies
`path ≥ ecc(v) + 2`: a geodesic from `v` to a farthest vertex can be extended at `v` by an
independent neighbour of `v` not in `N[y₁]`. -/
theorem eccent_toNat_add_two_le_path (hG : G.Connected) (hC4 : ¬ HasC4 G) {v : α}
    (hv : 2 ≤ indepNeighborsCard G v) : (G.eccent v).toNat + 2 ≤ path G := by
  obtain ⟨S, hS, hind, hcard⟩ := exists_indepSet_nbhd_card_eq (G := G) v
  obtain ⟨z, hz⟩ := exists_dist_eq_eccent_toNat (G := G) v
  rw [← hz]
  obtain ⟨L, hL, hlen, hd⟩ := exists_geodesic_list hG v z
  rcases Nat.eq_zero_or_pos (G.dist v z) with h0 | hpos
  · obtain ⟨s, hs⟩ := Finset.card_pos.1 (show 0 < S.card by omega)
    have := two_le_path_of_adj G (hS s hs)
    omega
  · have h1 : 1 < L.length := by omega
    have hL0 : L[0] = v := by
      have := (hd 0 (by omega)).1
      exact (hG.dist_eq_zero_iff.1 this).symm
    have hy1 : L[1] ≠ v := by
      intro h
      have := (hd 1 h1).1
      rw [h, dist_self] at this
      omega
    obtain ⟨u, huS, huy, hnadj⟩ := exists_mem_indep_not_closedNbhd hC4 hS hind hy1 (by omega)
    have hvu := hS u huS
    have hdu : G.dist v u = 1 := dist_eq_one_iff_adj.2 hvu
    have hnew : G.isInducedPath (u :: L) := by
      rw [isInducedPath_cons]
      refine ⟨hL, ?_, fun i hi => ?_⟩
      · intro hmem
        obtain ⟨i, hi, hiu⟩ := List.getElem_of_mem hmem
        have := (hd i hi).1
        rw [hiu, hdu] at this
        subst this
        exact huy hiu.symm
      · constructor
        · intro hadj
          by_contra hi0
          rcases (show i = 1 ∨ i = 2 ∨ 3 ≤ i by omega) with rfl | rfl | h3
          · exact hnadj hadj
          · have := hL.eq_mid_of_not_hasC4 hC4 (i := 0) (by omega) (y := u)
              (by rw [hL0]; exact hvu.symm) (by simpa using hadj)
            exact huy (by simpa using this)
          · have := (hd i hi).1
            have := dist_le_dist_add_one_of_adj hG hadj v
            omega
        · rintro rfl; rw [hL0]; exact hvu.symm
    have := length_le_path_of_isInducedPath G _ hnew
    simp only [List.length_cons] at this
    omega

/-- Reduction with an integer slope: `∑ l ≤ k n` and `rad + k ≤ path` give the conjecture. -/
theorem rad_add_l_le_path_of_sum_le_mul [Nonempty α] {k : ℕ}
    (hsum : ∑ v, indepNeighborsCard G v ≤ k * Fintype.card α)
    (hp : G.radius.toNat + k ≤ path G) : (G.radius.toNat : ℝ) + l G ≤ path G := by
  apply rad_add_l_le_path_of_sum_le_nat
  have := Nat.mul_le_mul_left (Fintype.card α) hp
  rw [Nat.mul_add] at this
  rw [Nat.mul_comm k] at hsum
  omega

/-- **Corollary 1 (proof_B).** In a connected C4-free graph, `∑ l ≤ 2 n` (i.e. `lavg ≤ 2`)
implies the conjecture. (If all `l(v) ≤ 1`, use `path ≥ rad + 1`; otherwise Lemma 1.) -/
theorem rad_add_l_le_path_of_sum_le_two_mul [Nontrivial α] (hG : G.Connected)
    (hC4 : ¬ HasC4 G) (h : ∑ v, indepNeighborsCard G v ≤ 2 * Fintype.card α) :
    (G.radius.toNat : ℝ) + l G ≤ path G := by
  by_cases hall : ∀ v, indepNeighborsCard G v ≤ 1
  · apply rad_add_l_le_path_of_sum_le_mul (k := 1)
    · calc ∑ v, indepNeighborsCard G v ≤ ∑ _v : α, 1 := Finset.sum_le_sum (fun v _ => hall v)
        _ = 1 * Fintype.card α := by simp
    · exact radius_toNat_add_one_le_path hG
  · push Not at hall
    obtain ⟨v, hv⟩ := hall
    apply rad_add_l_le_path_of_sum_le_mul (k := 2) h
    have h1 := eccent_toNat_add_two_le_path hG hC4 hv
    have h2 := radius_toNat_le_eccent_toNat hG v
    omega

end Lemma1


/-! ## Lemma 4: eccentricity-2 centre and no induced `P₅`

Generalised from `rad = 2` to "some vertex `c` with `d(c, v) ≤ 2` for all `v`" (this also
covers `rad = 1`). Proof (proof_B §5, reorganised as per-vertex bounds instead of the edge
identity): with `A = N(c)`, `B = {v : d(c,v) = 2}`,
* `l(c) ≤ deg c = |A|`;
* for `a ∈ A`: `l(a) ≤ 1 + |N(a) ∩ B|` (an independent set of `N(a)` meets `N[c]` at most once),
  and `∑_{a ∈ A} |N(a) ∩ B| ≤ |B|` (each `x ∈ B` has a unique parent in `A`);
* for `x ∈ B` with parent `w`: `l(x) ≤ 1 + |N(x) \ N[w]|`, and `N(x) \ N[w]` consists of
  *cross-edge* partners of `x`; when `path ≤ 4` there is at most one cross edge
  (`cross_unique`, proof_B §5 (iv)–(vi)), so `∑_{x ∈ B} l(x) ≤ |B| + 2`.
Total: `∑ l ≤ |A| + (|A| + |B|) + (|B| + 2) = 2 n`. -/

section Lemma4

variable {G : SimpleGraph α} [DecidableRel G.Adj]

/-- A cross edge relative to `c`: an edge between two vertices at distance two from `c` whose
parents (neighbours in `N(c)`) differ. -/
def IsCrossEdge (G : SimpleGraph α) (c x y : α) : Prop :=
  G.dist c x = 2 ∧ G.dist c y = 2 ∧ G.Adj x y ∧
    ∃ a a', G.Adj c a ∧ G.Adj c a' ∧ G.Adj a x ∧ G.Adj a' y ∧ a ≠ a'

theorem ne_of_dist_two {c x : α} (hx : G.dist c x = 2) : c ≠ x := by
  rintro rfl; simp at hx

theorem not_adj_of_dist_two {c x : α} (hx : G.dist c x = 2) : ¬ G.Adj c x := by
  intro h; rw [dist_eq_one_iff_adj.2 h] at hx; omega

theorem ne_of_adj_of_dist_two {c a x : α} (ha : G.Adj c a) (hx : G.dist c x = 2) : a ≠ x := by
  rintro rfl; exact not_adj_of_dist_two hx ha

/-- Parent uniqueness (proof_B F4). -/
theorem parent_unique (hC4 : ¬ HasC4 G) {c x a b : α} (hx : G.dist c x = 2) (ha : G.Adj c a)
    (hb : G.Adj c b) (hax : G.Adj a x) (hbx : G.Adj b x) : a = b :=
  eq_of_common_adj_of_not_hasC4 hC4 (ne_of_dist_two hx) ha hax.symm hb hbx.symm

/-- proof_B §5 (iv): with a cross edge `xy` (parents `a ≠ a'`) and `path ≤ 4`,
`N(c) = {a, a'}`. -/
theorem cross_aux_A (hC4 : ¬ HasC4 G) (hp : path G ≤ 4) {c x y a a' : α}
    (hx : G.dist c x = 2) (hy : G.dist c y = 2) (hxy : G.Adj x y)
    (ha : G.Adj c a) (ha' : G.Adj c a') (hax : G.Adj a x) (hay : G.Adj a' y) (haa : a ≠ a')
    {b : α} (hb : G.Adj c b) : b = a ∨ b = a' := by
  by_contra hne
  push Not at hne
  obtain ⟨hba, hba'⟩ := hne
  have nay : ¬ G.Adj a y := fun h => haa (parent_unique hC4 hy ha ha' h hay)
  have na'x : ¬ G.Adj a' x := fun h => haa (parent_unique hC4 hx ha ha' hax h)
  have nbx : ¬ G.Adj b x := fun h => hba (parent_unique hC4 hx hb ha h hax)
  have nby : ¬ G.Adj b y := fun h => hba' (parent_unique hC4 hy hb ha' h hay)
  have hba_adj : G.Adj b a := by
    by_contra nba
    have := five_le_path_of hb.symm ha hax hxy hba (ne_of_adj_of_dist_two hb hx)
      (ne_of_adj_of_dist_two hb hy) (ne_of_dist_two hx) (ne_of_dist_two hy)
      (ne_of_adj_of_dist_two ha hy) nba nbx nby (not_adj_of_dist_two hx)
      (not_adj_of_dist_two hy) nay
    omega
  have hba'_adj : G.Adj b a' := by
    by_contra nba'
    have := five_le_path_of hb.symm ha' hay hxy.symm hba' (ne_of_adj_of_dist_two hb hy)
      (ne_of_adj_of_dist_two hb hx) (ne_of_dist_two hy) (ne_of_dist_two hx)
      (ne_of_adj_of_dist_two ha' hx) nba' nby nbx (not_adj_of_dist_two hy)
      (not_adj_of_dist_two hx) (fun h => na'x h)
    omega
  have := eq_of_common_adj_of_not_hasC4 hC4 haa hba_adj.symm hba'_adj.symm ha.symm ha'.symm
  subst this
  exact G.irrefl hb

/-- proof_B §5 (v): with a cross edge `xy` (parents `a ≠ a'`) and `path ≤ 4`, every child
`x'` of `a` is `x` or adjacent to `x`. -/
theorem cross_aux_B (hC4 : ¬ HasC4 G) (hp : path G ≤ 4) {c x y a a' : α}
    (hx : G.dist c x = 2) (hy : G.dist c y = 2) (hxy : G.Adj x y)
    (ha : G.Adj c a) (ha' : G.Adj c a') (hax : G.Adj a x) (hay : G.Adj a' y) (haa : a ≠ a')
    {x' : α} (hx' : G.dist c x' = 2) (hax' : G.Adj a x') : x' = x ∨ G.Adj x' x := by
  by_contra hne
  push Not at hne
  obtain ⟨hxx, nxx⟩ := hne
  have nay : ¬ G.Adj a y := fun h => haa (parent_unique hC4 hy ha ha' h hay)
  have na'x : ¬ G.Adj a' x := fun h => haa (parent_unique hC4 hx ha ha' hax h)
  have hay' : a ≠ y := ne_of_adj_of_dist_two ha hy
  have naa : ¬ G.Adj a a' := fun h =>
    (ne_of_adj_of_dist_two ha' hx)
      (eq_of_common_adj_of_not_hasC4 hC4 hay' hax hxy.symm h hay.symm).symm
  have nx'y : ¬ G.Adj x' y := fun h =>
    hxx (eq_of_common_adj_of_not_hasC4 hC4 hay' hax hxy.symm hax' h.symm).symm
  have nx'a' : ¬ G.Adj x' a' := fun h => haa (parent_unique hC4 hx' ha ha' hax' h.symm)
  have := five_le_path_of hax'.symm hax hxy hay.symm hxx (fun h => nay (h ▸ hax'))
    (ne_of_adj_of_dist_two ha' hx').symm hay' haa (ne_of_adj_of_dist_two ha' hx).symm
    nxx nx'y nx'a' nay naa (fun h => na'x h.symm)
  omega

/-- With a cross edge `xy` (parents `a`, `a'`), any edge `x₁y₁` with `x₁` a child of `a` and
`y₁` a child of `a'` is `xy` itself. -/
theorem cross_case (hC4 : ¬ HasC4 G) (hp : path G ≤ 4) {c x y a a' : α}
    (hx : G.dist c x = 2) (hy : G.dist c y = 2) (hxy : G.Adj x y)
    (ha : G.Adj c a) (ha' : G.Adj c a') (hax : G.Adj a x) (hay : G.Adj a' y) (haa : a ≠ a')
    {x₁ y₁ : α} (hx₁ : G.dist c x₁ = 2) (hy₁ : G.dist c y₁ = 2) (hxy₁ : G.Adj x₁ y₁)
    (hax₁ : G.Adj a x₁) (hay₁ : G.Adj a' y₁) : x₁ = x ∧ y₁ = y := by
  have hay' : a ≠ y := ne_of_adj_of_dist_two ha hy
  rcases cross_aux_B hC4 hp hx hy hxy ha ha' hax hay haa hx₁ hax₁ with h1 | h1 <;>
  rcases cross_aux_B hC4 hp hy hx hxy.symm ha' ha hay hax (Ne.symm haa) hy₁ hay₁ with h2 | h2
  · exact ⟨h1, h2⟩
  · subst h1
    exact absurd (eq_of_common_adj_of_not_hasC4 hC4 h2.ne' hxy.symm hxy₁.symm hay.symm
      hay₁.symm) (ne_of_adj_of_dist_two ha' hx).symm
  · subst h2
    exact absurd (eq_of_common_adj_of_not_hasC4 hC4 hay' hax hxy.symm hax₁ hxy₁.symm)
      (fun h => G.irrefl (h ▸ h1))
  · have hxy₁' : x ≠ y₁ := fun e => haa (parent_unique hC4 hx ha ha' hax (by rw [e]; exact hay₁))
    have e := eq_of_common_adj_of_not_hasC4 hC4 hxy₁' hxy h2 h1.symm hxy₁.symm
    exact absurd (parent_unique hC4 hy ha ha' (by rw [e]; exact hax₁) hay) haa

/-- proof_B §5 (iv)–(vi): if `path ≤ 4` there is at most one cross edge. -/
theorem cross_unique (hC4 : ¬ HasC4 G) (hp : path G ≤ 4) {c x y x₁ y₁ : α}
    (h1 : IsCrossEdge G c x y) (h2 : IsCrossEdge G c x₁ y₁) :
    (x₁ = x ∧ y₁ = y) ∨ (x₁ = y ∧ y₁ = x) := by
  obtain ⟨hx, hy, hxy, a, a', ha, ha', hax, hay, haa⟩ := h1
  obtain ⟨hx₁, hy₁, hxy₁, b, b', hb, hb', hbx₁, hby₁, hbb⟩ := h2
  rcases cross_aux_A hC4 hp hx hy hxy ha ha' hax hay haa hb with rfl | rfl <;>
  rcases cross_aux_A hC4 hp hx hy hxy ha ha' hax hay haa hb' with rfl | rfl
  · exact absurd rfl hbb
  · exact Or.inl (cross_case hC4 hp hx hy hxy ha ha' hax hay haa hx₁ hy₁ hxy₁ hbx₁ hby₁)
  · have := cross_case hC4 hp hx hy hxy ha ha' hax hay haa hy₁ hx₁ hxy₁.symm hby₁ hbx₁
    exact Or.inr ⟨this.2, this.1⟩
  · exact absurd rfl hbb

/-- A neighbour `y₁` of a vertex `z` at distance two from `c`, outside the closed
neighbourhood of the parent `w` of `z`, spans a cross edge with `z`. -/
theorem isCrossEdge_of_adj (hG : G.Connected) (hC4 : ¬ HasC4 G) {c z w y₁ : α}
    (hc : ∀ v, G.dist c v ≤ 2) (hz : G.dist c z = 2) (hw : G.Adj c w) (hwz : G.Adj w z)
    (hzy : G.Adj z y₁) (hyw : y₁ ≠ w) (nwy : ¬ G.Adj w y₁) : IsCrossEdge G c z y₁ := by
  have hy₁ : G.dist c y₁ = 2 := by
    have h2 := hc y₁
    have h0 : G.dist c y₁ ≠ 0 := by
      intro h
      have := hG.dist_eq_zero_iff.1 h
      subst this
      exact not_adj_of_dist_two hz hzy.symm
    have h1 : G.dist c y₁ ≠ 1 := by
      intro h
      exact hyw (parent_unique hC4 hz hw (dist_eq_one_iff_adj.1 h) hwz hzy.symm).symm
    omega
  obtain ⟨b, hb, hby⟩ := exists_common_adj_of_dist_eq_two hG hy₁
  exact ⟨hz, hy₁, hzy, w, b, hw, hb, hwz, hby, fun e => nwy (e ▸ hby)⟩

/-- `l(u) ≤ 1 + |N(u) \ N[w]|` for a neighbour `w` of `u` (C4-free). -/
theorem indepNeighborsCard_le_one_add_card_filter (hC4 : ¬ HasC4 G) {u w : α}
    (huw : G.Adj u w) :
    indepNeighborsCard G u ≤
      1 + ((G.neighborFinset u).filter (fun y => y ≠ w ∧ ¬ G.Adj w y)).card := by
  obtain ⟨S, hS, hind, hcard⟩ := exists_indepSet_nbhd_card_eq (G := G) u
  have h1 := le_card_filter_not_closedNbhd hC4 hS hind huw.ne'
  have h2 : (S.filter (fun s => ¬ (s = w ∨ G.Adj s w))).card ≤
      ((G.neighborFinset u).filter (fun y => y ≠ w ∧ ¬ G.Adj w y)).card := by
    apply Finset.card_le_card
    intro s hs
    rw [Finset.mem_filter, not_or] at hs
    rw [Finset.mem_filter, mem_neighborFinset]
    exact ⟨hS s hs.1, hs.2.1, fun h => hs.2.2 h.symm⟩
  omega

/-- Per-vertex bound on `B = {d(c, ·) = 2}` (proof_B §5 (iv)–(vi)). -/
theorem exists_indepNeighborsCard_le_of_dist_two (hG : G.Connected) (hC4 : ¬ HasC4 G)
    (hp : path G ≤ 4) {c : α} (hc : ∀ v, G.dist c v ≤ 2) :
    ∃ x y : α, ∀ z, G.dist c z = 2 →
      indepNeighborsCard G z ≤ 1 + (if z = x then 1 else 0) + (if z = y then 1 else 0) := by
  by_cases hex : ∃ x y, IsCrossEdge G c x y
  · obtain ⟨x, y, hxy⟩ := hex
    refine ⟨x, y, fun z hz => ?_⟩
    obtain ⟨w, hw, hwz⟩ := exists_common_adj_of_dist_eq_two hG hz
    have hb := indepNeighborsCard_le_one_add_card_filter hC4 hwz.symm
    set F := (G.neighborFinset z).filter (fun y => y ≠ w ∧ ¬ G.Adj w y) with hF
    have hmem : ∀ y₁ ∈ F, (z = x ∧ y₁ = y) ∨ (z = y ∧ y₁ = x) := by
      intro y₁ hy₁
      rw [hF, Finset.mem_filter, mem_neighborFinset] at hy₁
      exact cross_unique hC4 hp hxy
        (isCrossEdge_of_adj hG hC4 hc hz hw hwz hy₁.1 hy₁.2.1 hy₁.2.2)
    have hxy' : x ≠ y := hxy.2.2.1.ne
    by_cases hzx : z = x
    · have hF1 : F.card ≤ 1 := by
        rw [Finset.card_le_one]
        intro a ha b hb
        rcases hmem a ha with h | h <;> rcases hmem b hb with h' | h'
        · rw [h.2, h'.2]
        · exact absurd (hzx.symm.trans h'.1) hxy'
        · exact absurd (hzx.symm.trans h.1) hxy'
        · exact absurd (hzx.symm.trans h.1) hxy'
      rw [if_pos hzx, if_neg (fun h => hxy' (hzx.symm.trans h))]
      omega
    · by_cases hzy : z = y
      · have hF1 : F.card ≤ 1 := by
          rw [Finset.card_le_one]
          intro a ha b hb
          rcases hmem a ha with h | h <;> rcases hmem b hb with h' | h'
          · exact absurd h.1 hzx
          · exact absurd h.1 hzx
          · exact absurd h'.1 hzx
          · rw [h.2, h'.2]
        rw [if_neg hzx, if_pos hzy]
        omega
      · have hF0 : F.card = 0 := by
          rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
          intro a ha
          rcases hmem a ha with h | h
          · exact hzx h.1
          · exact hzy h.1
        rw [if_neg hzx, if_neg hzy]
        omega
  · push Not at hex
    refine ⟨c, c, fun z hz => ?_⟩
    obtain ⟨w, hw, hwz⟩ := exists_common_adj_of_dist_eq_two hG hz
    have hb := indepNeighborsCard_le_one_add_card_filter hC4 hwz.symm
    have hF0 : ((G.neighborFinset z).filter (fun y => y ≠ w ∧ ¬ G.Adj w y)).card = 0 := by
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro a ha
      rw [Finset.mem_filter, mem_neighborFinset] at ha
      exact hex z a (isCrossEdge_of_adj hG hC4 hc hz hw hwz ha.1 ha.2.1 ha.2.2)
    have hzc : z ≠ c := (ne_of_dist_two hz).symm
    rw [if_neg hzc]
    omega

/-- Per-vertex bound on `A = N(c)`: `l(a) ≤ 1 + |N(a) ∩ B|`. -/
theorem indepNeighborsCard_le_of_adj_center (hG : G.Connected) (hC4 : ¬ HasC4 G) {c a : α}
    (hc : ∀ v, G.dist c v ≤ 2) (ha : G.Adj c a) :
    indepNeighborsCard G a ≤
      1 + ((univ.filter (fun x => G.dist c x = 2)).filter (G.Adj a)).card := by
  have hb := indepNeighborsCard_le_one_add_card_filter hC4 ha.symm
  have : ((G.neighborFinset a).filter (fun y => y ≠ c ∧ ¬ G.Adj c y)).card ≤
      ((univ.filter (fun x => G.dist c x = 2)).filter (G.Adj a)).card := by
    apply Finset.card_le_card
    intro y hy
    rw [Finset.mem_filter, mem_neighborFinset] at hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨?_, hy.1⟩
    have h2 := hc y
    have h0 : G.dist c y ≠ 0 := fun h => hy.2.1 (hG.dist_eq_zero_iff.1 h).symm
    have h1 : G.dist c y ≠ 1 := fun h => hy.2.2 (dist_eq_one_iff_adj.1 h)
    omega
  omega

/-- **Lemma 4 (proof_B), generalised.** In a connected C4-free graph with a vertex `c` such
that `d(c, v) ≤ 2` for all `v`, and `path ≤ 4`, we have `∑ l ≤ 2 n`. -/
theorem sum_indepNeighborsCard_le_of_dist_le_two (hG : G.Connected) (hC4 : ¬ HasC4 G)
    (hp : path G ≤ 4) {c : α} (hc : ∀ v, G.dist c v ≤ 2) :
    ∑ v, indepNeighborsCard G v ≤ 2 * Fintype.card α := by
  set D : ℕ → Finset α := fun i => univ.filter (fun v => G.dist c v = i) with hD
  have hsplit : ∀ f : α → ℕ, ∑ v, f v = ∑ v ∈ D 0, f v + ∑ v ∈ D 1, f v + ∑ v ∈ D 2, f v := by
    intro f
    rw [← Finset.sum_fiberwise_of_maps_to (s := univ) (t := range 3)
      (g := fun v => G.dist c v) (fun v _ => Finset.mem_range.2 (by have := hc v; omega)) f]
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_zero, zero_add]
  have hD0 : D 0 = {c} := by
    ext v
    simp only [hD, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun h => (hG.dist_eq_zero_iff.1 h).symm, fun h => by rw [h]; simp⟩
  have hcard := hsplit (fun _ => 1)
  simp only [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ] at hcard
  rw [hD0, Finset.card_singleton] at hcard
  rw [hsplit (indepNeighborsCard G), hD0, Finset.sum_singleton]
  have hc1 : indepNeighborsCard G c ≤ (D 1).card := by
    have := indepNeighborsCard_le_degree' (G := G) c
    have e : G.degree c = (D 1).card := by
      rw [← card_neighborFinset_eq_degree]; congr 1; ext v; simp [hD, dist_eq_one_iff_adj]
    omega
  have hA : ∑ v ∈ D 1, indepNeighborsCard G v ≤ (D 1).card + (D 2).card := by
    calc ∑ v ∈ D 1, indepNeighborsCard G v
        ≤ ∑ v ∈ D 1, (1 + ((D 2).filter (G.Adj v)).card) := by
          apply Finset.sum_le_sum
          intro v hv
          simp only [hD, Finset.mem_filter, Finset.mem_univ, true_and] at hv
          exact indepNeighborsCard_le_of_adj_center hG hC4 hc (dist_eq_one_iff_adj.1 hv)
      _ = (D 1).card + ∑ v ∈ D 1, ((D 2).filter (G.Adj v)).card := by
          rw [Finset.sum_add_distrib]; simp
      _ ≤ (D 1).card + (D 2).card := by
          have e : ∑ v ∈ D 1, ((D 2).filter (G.Adj v)).card =
              ∑ x ∈ D 2, ((D 1).filter (fun a => G.Adj a x)).card :=
            Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := D 1)
              (t := D 2) (r := G.Adj)
          have h : ∑ x ∈ D 2, ((D 1).filter (fun a => G.Adj a x)).card ≤ ∑ x ∈ D 2, 1 := by
            apply Finset.sum_le_sum
            intro x hx
            rw [Finset.card_le_one]
            intro a ha b hb
            simp only [hD, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb hx
            exact parent_unique hC4 hx (dist_eq_one_iff_adj.1 ha.1)
              (dist_eq_one_iff_adj.1 hb.1) ha.2 hb.2
          simp only [Finset.sum_const, smul_eq_mul, mul_one] at h
          omega
  obtain ⟨x, y, hxy⟩ := exists_indepNeighborsCard_le_of_dist_two hG hC4 hp hc
  have hB : ∑ v ∈ D 2, indepNeighborsCard G v ≤ (D 2).card + 2 := by
    calc ∑ v ∈ D 2, indepNeighborsCard G v
        ≤ ∑ v ∈ D 2, (1 + (if v = x then 1 else 0) + (if v = y then 1 else 0)) := by
          apply Finset.sum_le_sum
          intro v hv
          simp only [hD, Finset.mem_filter, Finset.mem_univ, true_and] at hv
          exact hxy v hv
      _ = (D 2).card + (if x ∈ D 2 then 1 else 0) + (if y ∈ D 2 then 1 else 0) := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq',
            Finset.sum_ite_eq']
          simp
      _ ≤ (D 2).card + 2 := by split_ifs <;> omega
  omega

end Lemma4

/-! ## Lemmas 5–7: radius 3, no induced `P₆` -/

section Lemma5

variable {G : SimpleGraph α} [DecidableRel G.Adj]

theorem ne_of_dist_eq {x y z : α} {i j : ℕ} (hx : G.dist z x = i) (hy : G.dist z y = j)
    (hij : i ≠ j) : x ≠ y := by
  rintro rfl; exact hij (hx.symm.trans hy)

theorem not_adj_of_dist_eq (hG : G.Connected) {x y z : α} {i j : ℕ} (hx : G.dist z x = i)
    (hy : G.dist z y = j) (hij : i + 2 ≤ j ∨ j + 2 ≤ i) : ¬ G.Adj x y := by
  intro h
  have h1 := dist_le_dist_add_one_of_adj hG h z
  have h2 := dist_le_dist_add_one_of_adj hG h.symm z
  omega

/-- A path of length three realising `d(u, x) = 3`. -/
theorem exists_path3 (hG : G.Connected) {u x : α} (h : G.dist u x = 3) :
    ∃ q₁ q₂, G.Adj u q₁ ∧ G.Adj q₁ q₂ ∧ G.Adj q₂ x ∧ G.dist u q₂ = 2 := by
  obtain ⟨q₁, h1, d1⟩ := exists_adj_dist_eq_of_dist_eq_succ hG (k := 2) h
  obtain ⟨q₂, h2, d2⟩ := exists_adj_dist_eq_of_dist_eq_succ hG (k := 1) d1
  have h3 : G.Adj q₂ x := dist_eq_one_iff_adj.1 d2
  refine ⟨q₁, q₂, h1, h2, h3, ?_⟩
  have e1 := dist_le_dist_add_one_of_adj hG h1 u
  have e2 := dist_le_dist_add_one_of_adj hG h2 u
  have e3 := dist_le_dist_add_one_of_adj hG h3 u
  have e0 : G.dist u u = 0 := dist_self
  omega

/-- A geodesic `v y₁ y₂ y₃ z` realising `d(v, z) = 4`, with all distances from both ends. -/
theorem exists_path4 (hG : G.Connected) {v z : α} (h : G.dist v z = 4) :
    ∃ y₁ y₂ y₃, G.Adj v y₁ ∧ G.Adj y₁ y₂ ∧ G.Adj y₂ y₃ ∧ G.Adj y₃ z ∧
      G.dist v y₂ = 2 ∧ G.dist v y₃ = 3 ∧ G.dist z y₂ = 2 ∧ G.dist z y₁ = 3 := by
  obtain ⟨y₁, h1, d1⟩ := exists_adj_dist_eq_of_dist_eq_succ hG (k := 3) h
  obtain ⟨y₂, y₃, h2, h3, h4, d13⟩ := exists_path3 hG d1
  have e1 := dist_le_dist_add_one_of_adj hG h1 v
  have e2 := dist_le_dist_add_one_of_adj hG h2 v
  have e3 := dist_le_dist_add_one_of_adj hG h3 v
  have e0 : G.dist v v = 0 := dist_self
  have t2 := hG.dist_triangle (u := v) (v := y₂) (w := z)
  have t3 := hG.dist_triangle (u := v) (v := y₃) (w := z)
  have f4 := dist_le_dist_add_one_of_adj hG h4.symm z
  have fz : G.dist z z = 0 := dist_self
  have f3 := dist_le_dist_add_one_of_adj hG h3.symm z
  rw [dist_eq_one_iff_adj.2 h4] at t3
  have c2 : G.dist y₂ z = G.dist z y₂ := dist_comm
  have c1 : G.dist y₁ z = G.dist z y₁ := dist_comm
  refine ⟨y₁, y₂, y₃, h1, h2, h3, h4, by omega, by omega, by omega, by omega⟩

/-- proof_B Lemma 5 (a): if `v y₁ y₂ y₃ z` is a geodesic and `path ≤ 5`, every neighbour of
`v` is `y₁` or adjacent to `y₁`. -/
theorem lemma5_a (hG : G.Connected) (hC4 : ¬ HasC4 G) (hp : path G ≤ 5) {v y1 y2 y3 z : α}
    (h01 : G.Adj v y1) (h12 : G.Adj y1 y2) (h23 : G.Adj y2 y3) (h34 : G.Adj y3 z)
    (dv2 : G.dist v y2 = 2) (dv3 : G.dist v y3 = 3) (dvz : G.dist v z = 4)
    {v' : α} (hv' : G.Adj v v') : v' = y1 ∨ G.Adj v' y1 := by
  by_contra hne
  push Not at hne
  obtain ⟨hne1, nadj1⟩ := hne
  have dv0 : G.dist v v = 0 := dist_self
  have dv1 : G.dist v y1 = 1 := dist_eq_one_iff_adj.2 h01
  have dv' : G.dist v v' = 1 := dist_eq_one_iff_adj.2 hv'
  have hvy2 : v ≠ y2 := ne_of_dist_eq dv0 dv2 (by decide)
  have := six_le_path_of hv'.symm h01 h12 h23 h34 hne1 (ne_of_dist_eq dv' dv2 (by decide))
    (ne_of_dist_eq dv' dv3 (by decide)) (ne_of_dist_eq dv' dvz (by decide))
    hvy2 (ne_of_dist_eq dv0 dv3 (by decide)) (ne_of_dist_eq dv0 dvz (by decide))
    (ne_of_dist_eq dv1 dv3 (by decide)) (ne_of_dist_eq dv1 dvz (by decide))
    (ne_of_dist_eq dv2 dvz (by decide))
    nadj1
    (fun h => hne1 (eq_of_common_adj_of_not_hasC4 hC4 hvy2 hv' h.symm h01 h12.symm))
    (not_adj_of_dist_eq hG dv' dv3 (by decide)) (not_adj_of_dist_eq hG dv' dvz (by decide))
    (not_adj_of_dist_eq hG dv0 dv2 (by decide)) (not_adj_of_dist_eq hG dv0 dv3 (by decide))
    (not_adj_of_dist_eq hG dv0 dvz (by decide)) (not_adj_of_dist_eq hG dv1 dv3 (by decide))
    (not_adj_of_dist_eq hG dv1 dvz (by decide)) (not_adj_of_dist_eq hG dv2 dvz (by decide))
  omega

/-- proof_B Lemma 5 (c): the induced `P₆` `v y₁ y₂ q₁ q₂ x`. -/
theorem lemma5_c (hG : G.Connected) (hC4 : ¬ HasC4 G) (hp : path G ≤ 5) {v y1 y2 y3 z : α}
    (h01 : G.Adj v y1) (h12 : G.Adj y1 y2) (h23 : G.Adj y2 y3) (h34 : G.Adj y3 z)
    (dv2 : G.dist v y2 = 2) (dv3 : G.dist v y3 = 3) (dvz : G.dist v z = 4)
    {q1 q2 x : α} (hq1 : G.Adj y2 q1) (hq12 : G.Adj q1 q2) (hq2x : G.Adj q2 x)
    (d2q2 : G.dist y2 q2 = 2) (d2x : G.dist y2 x = 3) (hq1y1 : q1 ≠ y1)
    (nq1y1 : ¬ G.Adj q1 y1) : False := by
  have dv0 : G.dist v v = 0 := dist_self
  have d22 : G.dist y2 y2 = 0 := dist_self
  have d2v : G.dist y2 v = 2 := by rw [dist_comm]; exact dv2
  have d2y1 : G.dist y2 y1 = 1 := dist_eq_one_iff_adj.2 h12.symm
  have d2q1 : G.dist y2 q1 = 1 := dist_eq_one_iff_adj.2 hq1
  have hvy2 : v ≠ y2 := ne_of_dist_eq dv0 dv2 (by decide)
  have hq2y2 : q2 ≠ y2 := ne_of_dist_eq d2q2 d22 (by decide)
  have := six_le_path_of h01 h12 hq1 hq12 hq2x hvy2 (ne_of_dist_eq d2v d2q1 (by decide))
    (fun h => hq1y1 (eq_of_common_adj_of_not_hasC4 hC4 hvy2 (by rw [h]; exact hq12.symm)
      hq1 h01 h12.symm))
    (ne_of_dist_eq d2v d2x (by decide)) (Ne.symm hq1y1) (ne_of_dist_eq d2y1 d2q2 (by decide))
    (ne_of_dist_eq d2y1 d2x (by decide)) (ne_of_dist_eq d22 d2q2 (by decide))
    (ne_of_dist_eq d22 d2x (by decide)) (ne_of_dist_eq d2q1 d2x (by decide))
    (not_adj_of_dist_eq hG dv0 dv2 (by decide))
    (fun h => hq1y1 (eq_of_common_adj_of_not_hasC4 hC4 hvy2 h hq1 h01 h12.symm))
    (fun h => by
      rcases lemma5_a hG hC4 hp h01 h12 h23 h34 dv2 dv3 dvz h with e | e
      · exact ne_of_dist_eq d2q2 d2y1 (by decide) e
      · exact hq1y1 (eq_of_common_adj_of_not_hasC4 hC4 hq2y2 hq12.symm hq1 e h12.symm))
    (fun h => by
      rcases lemma5_a hG hC4 hp h01 h12 h23 h34 dv2 dv3 dvz h with e | e
      · exact ne_of_dist_eq d2x d2y1 (by decide) e
      · exact not_adj_of_dist_eq hG d2x d2y1 (by decide) e)
    (fun h => nq1y1 h.symm)
    (fun h => hq1y1 (eq_of_common_adj_of_not_hasC4 hC4 (Ne.symm hq2y2) hq1 hq12.symm h12.symm
      h.symm))
    (not_adj_of_dist_eq hG d2y1 d2x (by decide)) (not_adj_of_dist_eq hG d22 d2q2 (by decide))
    (not_adj_of_dist_eq hG d22 d2x (by decide)) (not_adj_of_dist_eq hG d2q1 d2x (by decide))
  omega

/-- **Lemma 5 (proof_B).** In a connected C4-free graph in which every vertex has
eccentricity `≥ 3` and `path ≤ 5`, all distances are `≤ 3` (i.e. `rad ≥ 3`, `diam ≥ 4` ⇒
`path ≥ 6`). -/
theorem dist_le_three_of_path_le_five (hG : G.Connected) (hC4 : ¬ HasC4 G) (hp : path G ≤ 5)
    (hecc : ∀ x, ∃ w, 3 ≤ G.dist x w) (v z : α) : G.dist v z ≤ 3 := by
  by_contra h
  have h1 := dist_add_one_le_path hG v z
  have hd : G.dist v z = 4 := by omega
  obtain ⟨y1, y2, y3, a01, a12, a23, a34, dv2, dv3, dz2, dz1⟩ := exists_path4 hG hd
  have dzv : G.dist z v = 4 := by rw [dist_comm]; exact hd
  have dv1 : G.dist v y1 = 1 := dist_eq_one_iff_adj.2 a01
  -- a vertex `x` at distance exactly 3 from `y₂`
  obtain ⟨w, hw⟩ := hecc y2
  obtain ⟨M, -, hMlen, hdM⟩ := exists_geodesic_list hG y2 w
  have d2x : G.dist y2 M[3] = 3 := (hdM 3 (by omega)).1
  obtain ⟨q1, q2, hq1, hq12, hq2x, d2q2⟩ := exists_path3 hG d2x
  by_cases hq : q1 = y1 ∨ G.Adj q1 y1
  · -- then `q₁ ∉ N[y₃]`: use the reversed geodesic `z y₃ y₂ y₁ v`
    have hy13 : y1 ≠ y3 := ne_of_dist_eq dv1 dv3 (by decide)
    have n13 : ¬ G.Adj y1 y3 := not_adj_of_dist_eq hG dv1 dv3 (by decide)
    have hq3 : q1 ≠ y3 := by
      rintro rfl
      rcases hq with e | e
      · exact hy13 e.symm
      · exact n13 e.symm
    have nq3 : ¬ G.Adj q1 y3 := by
      intro h
      rcases hq with e | e
      · subst e; exact n13 h
      · have := eq_of_common_adj_of_not_hasC4 hC4 hy13 e.symm h.symm a12 a23.symm
        subst this
        exact G.irrefl hq1
    exact lemma5_c hG hC4 hp a34.symm a23.symm a12.symm a01.symm dz2 dz1 dzv hq1 hq12 hq2x
      d2q2 (by rw [dist_comm] at d2x ⊢; exact (by simpa using d2x)) hq3 nq3
  · push Not at hq
    exact lemma5_c hG hC4 hp a01 a12 a23 a34 dv2 dv3 hd hq1 hq12 hq2x d2q2 d2x hq.1 hq.2

end Lemma5

section Lemma6

variable {G : SimpleGraph α} [DecidableRel G.Adj]

/-- proof_B Lemma 6 (S2): for a descending path `v y₁ y₂ y₃` (`d(v, yᵢ) = i`) and a neighbour
`w ∉ N[y₁]` of `v`, every child `c'` of `w` (`d(v, c') = 2`) is adjacent to `y₂` or `y₃`
(otherwise `c' w v y₁ y₂ y₃` is an induced `P₆`). -/
theorem lemma6_S2 (hG : G.Connected) (hC4 : ¬ HasC4 G) (hp : path G ≤ 5) {v y1 y2 y3 : α}
    (h01 : G.Adj v y1) (h12 : G.Adj y1 y2) (h23 : G.Adj y2 y3)
    (dv2 : G.dist v y2 = 2) (dv3 : G.dist v y3 = 3)
    {w c' : α} (hw : G.Adj v w) (hwy : w ≠ y1) (nwy : ¬ G.Adj w y1) (hwc : G.Adj w c')
    (dc : G.dist v c' = 2) : G.Adj c' y2 ∨ G.Adj c' y3 := by
  by_contra hne
  push Not at hne
  obtain ⟨nc2, nc3⟩ := hne
  have dv0 : G.dist v v = 0 := dist_self
  have dv1 : G.dist v y1 = 1 := dist_eq_one_iff_adj.2 h01
  have dvw : G.dist v w = 1 := dist_eq_one_iff_adj.2 hw
  have hvc : v ≠ c' := ne_of_dist_eq dv0 dc (by decide)
  have hvy2 : v ≠ y2 := ne_of_dist_eq dv0 dv2 (by decide)
  have := six_le_path_of hwc.symm hw.symm h01 h12 h23
    (ne_of_dist_eq dc dv0 (by decide)) (ne_of_dist_eq dc dv1 (by decide))
    (fun e => nc3 (by rw [e]; exact h23)) (ne_of_dist_eq dc dv3 (by decide))
    hwy (ne_of_dist_eq dvw dv2 (by decide)) (ne_of_dist_eq dvw dv3 (by decide))
    hvy2 (ne_of_dist_eq dv0 dv3 (by decide)) (ne_of_dist_eq dv1 dv3 (by decide))
    (not_adj_of_dist_eq hG dc dv0 (by decide))
    (fun h => hwy (eq_of_common_adj_of_not_hasC4 hC4 hvc hw hwc.symm h01 h))
    nc2 nc3 nwy
    (fun h => hwy (eq_of_common_adj_of_not_hasC4 hC4 hvy2 hw h.symm h01 h12.symm))
    (not_adj_of_dist_eq hG dvw dv3 (by decide))
    (not_adj_of_dist_eq hG dv0 dv2 (by decide)) (not_adj_of_dist_eq hG dv0 dv3 (by decide))
    (not_adj_of_dist_eq hG dv1 dv3 (by decide))
  omega

/-- Helper for (S3): a neighbour `t ≠ y₂` of `y₃` that is not adjacent to `y₂` must be adjacent
to every neighbour `w ∉ N[y₁]` of `v` (otherwise `w v y₁ y₂ y₃ t` is an induced `P₆`). -/
theorem lemma6_S3_aux (hG : G.Connected) (hC4 : ¬ HasC4 G) (hp : path G ≤ 5)
    {v y1 y2 y3 : α} (h01 : G.Adj v y1) (h12 : G.Adj y1 y2) (h23 : G.Adj y2 y3)
    (dv2 : G.dist v y2 = 2) (dv3 : G.dist v y3 = 3)
    {w t : α} (hw : G.Adj v w) (hwy : w ≠ y1) (nwy : ¬ G.Adj w y1)
    (hty : G.Adj y3 t) (ht2 : t ≠ y2) (nt2 : ¬ G.Adj t y2) : G.Adj w t := by
  by_contra nwt
  have dv0 : G.dist v v = 0 := dist_self
  have dv1 : G.dist v y1 = 1 := dist_eq_one_iff_adj.2 h01
  have dvw : G.dist v w = 1 := dist_eq_one_iff_adj.2 hw
  have dt := dist_le_dist_add_one_of_adj hG hty.symm v
  have hvy2 : v ≠ y2 := ne_of_dist_eq dv0 dv2 (by decide)
  have hy13 : y1 ≠ y3 := ne_of_dist_eq dv1 dv3 (by decide)
  have := six_le_path_of hw.symm h01 h12 h23 hty
    hwy (ne_of_dist_eq dvw dv2 (by decide)) (ne_of_dist_eq dvw dv3 (by decide))
    (fun e => by rw [e] at dvw; omega)
    hvy2 (ne_of_dist_eq dv0 dv3 (by decide)) (fun e => by rw [← e] at dt; omega)
    hy13 (fun e => by rw [← e] at dt; omega) (Ne.symm ht2)
    nwy (fun h => hwy (eq_of_common_adj_of_not_hasC4 hC4 hvy2 hw h.symm h01 h12.symm))
    (not_adj_of_dist_eq hG dvw dv3 (by decide)) nwt
    (not_adj_of_dist_eq hG dv0 dv2 (by decide)) (not_adj_of_dist_eq hG dv0 dv3 (by decide))
    (fun h => by rw [dist_eq_one_iff_adj.2 h] at dt; omega)
    (not_adj_of_dist_eq hG dv1 dv3 (by decide))
    (fun h => ht2 (eq_of_common_adj_of_not_hasC4 hC4 hy13 h12 h23.symm h hty).symm)
    (fun h => nt2 h.symm)
  omega

/-- proof_B Lemma 6 (S3): if `l(v) ≥ 3` then for every descending path `v y₁ y₂ y₃`, every
neighbour `t ≠ y₂` of `y₃` is adjacent to `y₂`. -/
theorem lemma6_S3 (hG : G.Connected) (hC4 : ¬ HasC4 G) (hp : path G ≤ 5) {v y1 y2 y3 : α}
    (h01 : G.Adj v y1) (h12 : G.Adj y1 y2) (h23 : G.Adj y2 y3)
    (dv2 : G.dist v y2 = 2) (dv3 : G.dist v y3 = 3)
    {I : Finset α} (hI : ∀ s ∈ I, G.Adj v s) (hind : G.IsIndepSet (I : Set α))
    (hI3 : 3 ≤ I.card) {t : α} (hty : G.Adj y3 t) (ht2 : t ≠ y2) : G.Adj t y2 := by
  by_contra nt2
  have dv0 : G.dist v v = 0 := dist_self
  have dv1 : G.dist v y1 = 1 := dist_eq_one_iff_adj.2 h01
  have hy1v : y1 ≠ v := ne_of_dist_eq dv1 dv0 (by decide)
  obtain ⟨w, hw, w', hw', hne, ⟨hwy, nwy⟩, ⟨hw'y, nw'y⟩⟩ :=
    exists_two_mem_indep_not_closedNbhd hC4 hI hind hy1v hI3
  have h1 := lemma6_S3_aux hG hC4 hp h01 h12 h23 dv2 dv3 (hI w hw) hwy nwy hty ht2 nt2
  have h2 := lemma6_S3_aux hG hC4 hp h01 h12 h23 dv2 dv3 (hI w' hw') hw'y nw'y hty ht2 nt2
  have hvt : v ≠ t := by
    rintro rfl
    exact not_adj_of_dist_eq hG dv0 dv3 (by decide) hty.symm
  exact hne (eq_of_common_adj_of_not_hasC4 hC4 hvt (hI w hw) h1.symm (hI w' hw') h2.symm)

/-- **Lemma 6 (proof_B).** In a connected C4-free graph in which every vertex has
eccentricity exactly `3` and `path ≤ 5`, every vertex has `l(v) ≤ 2`. -/
theorem indepNeighborsCard_le_two_of_ecc_three (hG : G.Connected) (hC4 : ¬ HasC4 G)
    (hp : path G ≤ 5) (hecc : ∀ x, ∃ w, 3 ≤ G.dist x w) (hdiam : ∀ x w, G.dist x w ≤ 3)
    (v : α) : indepNeighborsCard G v ≤ 2 := by
  by_contra hv
  push Not at hv
  obtain ⟨I, hI, hind, hcard⟩ := exists_indepSet_nbhd_card_eq (G := G) v
  have hI3 : 3 ≤ I.card := by omega
  have dv0 : G.dist v v = 0 := dist_self
  -- a descending path `v y₁ y₂ z`
  obtain ⟨z, hz⟩ := hecc v
  have hvz : G.dist v z = 3 := le_antisymm (hdiam v z) hz
  obtain ⟨y1, y2, h01, h12, h23, dv2⟩ := exists_path3 hG hvz
  have dv1 : G.dist v y1 = 1 := dist_eq_one_iff_adj.2 h01
  have hy1v : y1 ≠ v := ne_of_dist_eq dv1 dv0 (by decide)
  have hvy2 : v ≠ y2 := ne_of_dist_eq dv0 dv2 (by decide)
  have hy2z : y2 ≠ z := ne_of_dist_eq dv2 hvz (by decide)
  have S3 : ∀ {t}, G.Adj z t → t ≠ y2 → G.Adj t y2 := fun hzt ht2 =>
    lemma6_S3 hG hC4 hp h01 h12 h23 dv2 hvz hI hind hI3 hzt ht2
  -- (S4) `z` has a second neighbour `t`, adjacent to `y₂`
  obtain ⟨u, hu⟩ := hecc y2
  have d2u : G.dist y2 u = 3 := le_antisymm (hdiam y2 u) hu
  have hzu3 := hdiam z u
  have e1 := dist_le_dist_add_one_of_adj hG h23.symm u
  have c1 : G.dist u y2 = G.dist y2 u := dist_comm
  have c2 : G.dist u z = G.dist z u := dist_comm
  obtain ⟨t, hzt, dtu⟩ := exists_adj_dist_eq_of_dist_eq_succ hG (u := z) (v := u)
    (k := G.dist z u - 1) (by omega)
  have ht2 : t ≠ y2 := fun e => by rw [e] at dtu; omega
  have nt2 : G.Adj t y2 := S3 hzt ht2
  have hy2t : y2 ≠ t := Ne.symm ht2
  have dvt1 := dist_le_dist_add_one_of_adj hG hzt.symm v
  have dvt2 := hdiam v t
  have e2 := dist_le_dist_add_one_of_adj hG nt2 u
  have c3 : G.dist u t = G.dist t u := dist_comm
  -- `t` is at distance 2 from `v`
  have dvt : G.dist v t = 2 := by
    by_contra hne
    have dvt3 : G.dist v t = 3 := by omega
    obtain ⟨s, hts, dsu⟩ := exists_adj_dist_eq_of_dist_eq_succ hG (u := t) (v := u)
      (k := G.dist t u - 1) (by omega)
    have hs2 : s ≠ y2 := fun e => by rw [e] at dsu; omega
    have hsy2 : G.Adj s y2 :=
      lemma6_S3 hG hC4 hp h01 h12 nt2.symm dv2 dvt3 hI hind hI3 hts hs2
    have := eq_of_common_adj_of_not_hasC4 hC4 hy2t hsy2.symm hts h23 hzt.symm
    rw [this] at dsu
    omega
  -- the parent `y₁'` of `t`
  obtain ⟨y1', hvy1', hy1't⟩ := exists_common_adj_of_dist_eq_two hG dvt
  have dvy1' : G.dist v y1' = 1 := dist_eq_one_iff_adj.2 hvy1'
  have hy1'v : y1' ≠ v := ne_of_dist_eq dvy1' dv0 (by decide)
  -- (S5) choose `w ∈ I` outside `N[y₁] ∪ N[y₁']`
  obtain ⟨w, hwI, ⟨hwy1, nwy1⟩, ⟨hwy1', nwy1'⟩⟩ :=
    exists_mem_indep_not_closedNbhd₂ hC4 hI hind hy1v hy1'v hI3
  have hvw := hI w hwI
  have dvw : G.dist v w = 1 := dist_eq_one_iff_adj.2 hvw
  have hvt : v ≠ t := ne_of_dist_eq dv0 dvt (by decide)
  have nwy2 : ¬ G.Adj w y2 := fun h =>
    hwy1 (eq_of_common_adj_of_not_hasC4 hC4 hvy2 hvw h.symm h01 h12.symm)
  have nwt : ¬ G.Adj w t := fun h =>
    hwy1' (eq_of_common_adj_of_not_hasC4 hC4 hvt hvw h.symm hvy1' hy1't.symm)
  -- `N(z) = {y₂, t}`
  have hNz : ∀ s, G.Adj z s → s = y2 ∨ s = t := fun s hs => by
    by_cases hs2 : s = y2
    · exact Or.inl hs2
    · exact Or.inr (eq_of_common_adj_of_not_hasC4 hC4 hy2z (S3 hs hs2).symm hs nt2.symm hzt)
  -- `w` has no child
  have hnochild : ∀ c', G.Adj w c' → G.dist v c' = 2 → False := by
    intro c' hwc dc
    have A := lemma6_S2 hG hC4 hp h01 h12 h23 dv2 hvz hvw hwy1 nwy1 hwc dc
    have B := lemma6_S2 hG hC4 hp hvy1' hy1't hzt.symm dvt hvz hvw hwy1' nwy1' hwc dc
    by_cases hcz : G.Adj c' z
    · rcases hNz c' hcz.symm with e | e
      · exact nwy2 (e ▸ hwc)
      · exact nwt (e ▸ hwc)
    · have hc2 : G.Adj c' y2 := A.resolve_right hcz
      have hct : G.Adj c' t := B.resolve_right hcz
      have := eq_of_common_adj_of_not_hasC4 hC4 hy2t hc2.symm hct.symm h23 hzt.symm
      rw [this] at dc
      omega
  -- (S6) contradiction from `d(w, z)`
  have dwz := hdiam w z
  have tri := hG.dist_triangle (u := v) (v := w) (w := z)
  rcases (show G.dist w z = 2 ∨ G.dist w z = 3 by omega) with h2 | h3
  · obtain ⟨s, hws, hsz⟩ := exists_common_adj_of_dist_eq_two hG h2
    rcases hNz s hsz.symm with e | e
    · exact nwy2 (e ▸ hws)
    · exact nwt (e ▸ hws)
  · obtain ⟨s1, hws1, ds1⟩ := exists_adj_dist_eq_of_dist_eq_succ hG (k := 2) h3
    obtain ⟨s2, hs12, hs2z⟩ := exists_common_adj_of_dist_eq_two hG ds1
    have e3 := dist_le_dist_add_one_of_adj hG hws1 v
    rcases (show G.dist v s1 = 0 ∨ G.dist v s1 = 1 ∨ G.dist v s1 = 2 by omega) with
      d0 | d1 | d2
    · have := hG.dist_eq_zero_iff.1 d0
      rw [← this] at ds1
      omega
    · have hvs1 := dist_eq_one_iff_adj.1 d1
      rcases hNz s2 hs2z.symm with e | e
      · rw [e] at hs12
        have := eq_of_common_adj_of_not_hasC4 hC4 hvy2 hvs1 hs12.symm h01 h12.symm
        exact nwy1 (this ▸ hws1)
      · rw [e] at hs12
        have := eq_of_common_adj_of_not_hasC4 hC4 hvt hvs1 hs12.symm hvy1' hy1't.symm
        exact nwy1' (this ▸ hws1)
    · exact hnochild s1 hws1 d2

end Lemma6

section Theorem1

variable {G : SimpleGraph α} [DecidableRel G.Adj]

/-- **Lemma 7 (proof_B).** In a connected C4-free graph with `rad ≥ 3` and `path ≤ 5`,
`∑ l ≤ 2 n` (all eccentricities equal 3 by Lemma 5, then Lemma 6). -/
theorem sum_indepNeighborsCard_le_of_radius_three (hG : G.Connected) (hC4 : ¬ HasC4 G)
    (hr : 3 ≤ G.radius.toNat) (hp : path G ≤ 5) :
    ∑ v, indepNeighborsCard G v ≤ 2 * Fintype.card α := by
  have hecc : ∀ x, ∃ w, 3 ≤ G.dist x w := fun x => by
    obtain ⟨w, hw⟩ := exists_radius_toNat_le_dist hG x
    exact ⟨w, le_trans hr hw⟩
  have hdiam := dist_le_three_of_path_le_five hG hC4 hp hecc
  calc ∑ v, indepNeighborsCard G v ≤ ∑ _v : α, 2 := Finset.sum_le_sum
        (fun v _ => indepNeighborsCard_le_two_of_ecc_three hG hC4 hp hecc hdiam v)
    _ = 2 * Fintype.card α := by
        rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]

/-- **Key dichotomy.** A connected C4-free graph satisfies `path ≥ rad + 3` or `∑ l ≤ 2 n`. -/
theorem rad_add_three_le_path_or_sum_le [Nontrivial α] (hG : G.Connected) (hC4 : ¬ HasC4 G) :
    G.radius.toNat + 3 ≤ path G ∨ ∑ v, indepNeighborsCard G v ≤ 2 * Fintype.card α := by
  by_cases hpath : G.radius.toNat + 3 ≤ path G
  · exact Or.inl hpath
  right
  push Not at hpath
  have hne := hG.nonempty
  rcases (show G.radius.toNat ≤ 2 ∨ G.radius.toNat = 3 ∨ 4 ≤ G.radius.toNat by omega) with
    hr | hr | hr
  · obtain ⟨c, hc⟩ := G.exists_eccent_eq_radius
    have hcd : ∀ v, G.dist c v ≤ 2 := fun v => by
      have := dist_le_eccent_toNat hG c v
      rw [hc] at this
      omega
    exact sum_indepNeighborsCard_le_of_dist_le_two hG hC4 (by omega) hcd
  · exact sum_indepNeighborsCard_le_of_radius_three hG hC4 (by omega) (by omega)
  · have := two_mul_radius_le_path_add_one hG
    omega

/-- **Theorem 1 (proof_B).** WOWII Conjecture 133 holds for every connected C4-free graph
with `lavg ≤ 3`. -/
theorem rad_add_l_le_path_of_l_le_three [Nontrivial α] (hG : G.Connected) (hC4 : ¬ HasC4 G)
    (h : l G ≤ 3) : (G.radius.toNat : ℝ) + l G ≤ path G := by
  rcases rad_add_three_le_path_or_sum_le hG hC4 with hp | hs
  · have : ((G.radius.toNat + 3 : ℕ) : ℝ) ≤ path G := by exact_mod_cast hp
    push_cast at this
    linarith
  · exact rad_add_l_le_path_of_sum_le_two_mul hG hC4 hs

/-- **Theorems 1 + 2 combined:** the conjecture holds whenever `lavg ≤ max 3 (rad - 1)`. -/
theorem rad_add_l_le_path_of_l_le_max [Nontrivial α] (hG : G.Connected) (hC4 : ¬ HasC4 G)
    (h : l G ≤ 3 ∨ l G ≤ (G.radius.toNat : ℝ) - 1) : (G.radius.toNat : ℝ) + l G ≤ path G := by
  rcases h with h | h
  · exact rad_add_l_le_path_of_l_le_three hG hC4 h
  · exact rad_add_l_le_path_of_l_le_rad_sub_one hG h

end Theorem1

/-! ## Lemma 3: greedy induced paths

proof_B §4 builds the path greedily; here it follows at once from the endpoint lemma
`indepNeighborsCard_head_le` of `Infra` (the first vertex `x` of a longest induced path has
`l(x) ≤ max 1 (path - 2)`), which is the same counting argument. -/

section Lemma3

variable {G : SimpleGraph α}

/-- **Lemma 3 (proof_B), `H = G`.** In a C4-free graph in which every vertex has `l(x) ≥ λ ≥ 2`,
`path ≥ λ + 2`. -/
theorem add_two_le_path_of_le_indepNeighborsCard [Nonempty α] [DecidableRel G.Adj]
    (hC4 : ¬ HasC4 G) {lam : ℕ} (hlam : 2 ≤ lam) (h : ∀ x, lam ≤ indepNeighborsCard G x) :
    lam + 2 ≤ path G := by
  obtain ⟨L, hL, hlen⟩ := exists_isInducedPath_length_eq_path G
  have h1 := one_le_path G
  cases L with
  | nil => simp at hlen; omega
  | cons x l =>
    have h2 := indepNeighborsCard_head_le hC4 hL hlen
    have h3 := h x
    rcases le_total 1 (path G - 2) with h4 | h4
    · rw [max_eq_right h4] at h2; omega
    · rw [max_eq_left h4] at h2; omega

/-- **Lemma 3 (proof_B).** If `H = G[s]` is a nonempty induced subgraph of the C4-free graph
`G` with `l_H(x) ≥ λ ≥ 2` for every vertex `x` of `H` (local independence computed in `H`),
then `path G ≥ λ + 2`. -/
theorem add_two_le_path_of_le_indepNeighborsCard_induce (hC4 : ¬ HasC4 G) (s : Set α)
    [Fintype s] [Nonempty s] {lam : ℕ} (hlam : 2 ≤ lam)
    (h : ∀ x : s, lam ≤ indepNeighborsCard (G.induce s) x) : lam + 2 ≤ path G := by
  classical
  exact (add_two_le_path_of_le_indepNeighborsCard (not_hasC4_induce s hC4) hlam h).trans
    (path_induce_le s)

end Lemma3

end WOWII133
