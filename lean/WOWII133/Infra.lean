import Mathlib.Combinatorics.SimpleGraph.Diam
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import FormalConjecturesForMathlib.Combinatorics.SimpleGraph.VertexDistance
import FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Independence
import FormalConjecturesForMathlib.Combinatorics.SimpleGraph.InducedTreeNeighborhood

/-!
# Infrastructure for WOWII Conjecture 133

`path G ≥ rad G + l(G) ^ cC4(G)`.

* Part 4a/4b (first, since everything uses it): induced path API — `getElem`
  characterisation, cons / append / glue / reverse / prefix / suffix / infix, transfer along
  induced embeddings, existence of a longest induced path, non-extendability of a longest
  induced path at its ends.
* Part 1: geodesics are induced paths; `dist + 1 ≤ path`, `ecc + 1 ≤ path`,
  `rad + 1 ≤ path`, `diam + 1 ≤ path`.
* Part 2: the C4 case and the fully proved reduction of the verbatim statement of
  conjecture 133 to its C4-free case (`conjecture133_of_c4free`), plus combinatorial reformulations.
* Part 3: local structure of C4-free graphs: `l(v) + t(v) = deg v` (`t(v)` = edges inside
  `N(v)`), `∑ l + #(triangle edges) = 2m`, endpoint lemma for longest induced paths.
* Part 5: Erdős–Saks–Sós / Chung: `2 rad ≤ path + 1`.
* Part 6: edge-weight reformulation, a discharging lemma, and vertex-deletion lemmas
  (`G - x` is C4-free, `l` drops by ≤ 1 on neighbours of `x`, `rad (G - x) ≥ rad G - 1`,
  `∑ l` under deletion).
-/

open SimpleGraph Finset

set_option linter.unusedSectionVars false

namespace WOWII133

variable {α : Type*} [Fintype α] [DecidableEq α]

/-! ## Part 4a: basic induced path API -/

section InducedPathBasic

variable (G : SimpleGraph α)

/-- `isInducedPath` with `getElem` instead of `List.get`. -/
theorem isInducedPath_iff {l : List α} :
    G.isInducedPath l ↔ l.Nodup ∧ ∀ (i j : ℕ) (hi : i < l.length) (hj : j < l.length),
      (G.Adj l[i] l[j] ↔ (i + 1 = j ∨ j + 1 = i)) := by
  unfold isInducedPath
  constructor
  · rintro ⟨hn, h⟩
    exact ⟨hn, fun i j hi hj => h ⟨i, hi⟩ ⟨j, hj⟩⟩
  · rintro ⟨hn, h⟩
    exact ⟨hn, fun a b => h a b a.isLt b.isLt⟩

theorem isInducedPath_nil : G.isInducedPath [] :=
  (isInducedPath_iff G).2 ⟨List.nodup_nil, fun _ _ hi _ => absurd hi (Nat.not_lt_zero _)⟩

theorem isInducedPath_singleton (x : α) : G.isInducedPath [x] := by
  refine (isInducedPath_iff G).2 ⟨List.nodup_singleton x, fun i j hi hj => ?_⟩
  have hi0 : i = 0 := by simpa using hi
  have hj0 : j = 0 := by simpa using hj
  subst hi0; subst hj0
  simp

variable {G}

theorem _root_.SimpleGraph.isInducedPath.nodup {l : List α} (h : G.isInducedPath l) : l.Nodup := h.1

theorem _root_.SimpleGraph.isInducedPath.adj_iff {l : List α} (h : G.isInducedPath l) {i j : ℕ}
    (hi : i < l.length) (hj : j < l.length) :
    G.Adj l[i] l[j] ↔ (i + 1 = j ∨ j + 1 = i) :=
  ((isInducedPath_iff G).1 h).2 i j hi hj

/-- Consecutive vertices of an induced path are adjacent. -/
theorem _root_.SimpleGraph.isInducedPath.adj_succ {l : List α} (h : G.isInducedPath l) {i : ℕ}
    (hi : i + 1 < l.length) : G.Adj l[i] l[i + 1] :=
  (h.adj_iff (by omega) hi).2 (Or.inl rfl)

/-- Characterisation of `isInducedPath` for a cons. -/
theorem isInducedPath_cons {x : α} {l : List α} :
    G.isInducedPath (x :: l) ↔ G.isInducedPath l ∧ x ∉ l ∧
      ∀ (i : ℕ) (hi : i < l.length), (G.Adj x l[i] ↔ i = 0) := by
  simp only [isInducedPath_iff, List.nodup_cons, List.length_cons]
  constructor
  · rintro ⟨⟨hx, hn⟩, h⟩
    refine ⟨⟨hn, fun i j hi hj => ?_⟩, hx, fun i hi => ?_⟩
    · have := h (i + 1) (j + 1) (by omega) (by omega)
      simp only [List.getElem_cons_succ] at this
      rw [this]; omega
    · have := h 0 (i + 1) (by omega) (by omega)
      simp only [List.getElem_cons_succ, List.getElem_cons_zero] at this
      rw [this]; omega
  · rintro ⟨⟨hn, h⟩, hx, hxl⟩
    refine ⟨⟨hx, hn⟩, fun i j hi hj => ?_⟩
    rcases i with _ | i <;> rcases j with _ | j
    · simp
    · simp only [List.getElem_cons_succ, List.getElem_cons_zero]
      rw [hxl j (by omega)]; omega
    · simp only [List.getElem_cons_succ, List.getElem_cons_zero]
      rw [G.adj_comm, hxl i (by omega)]; omega
    · simp only [List.getElem_cons_succ]
      rw [h i j (by omega) (by omega)]; omega

/-- Prepending a vertex `x` in front of `y :: l`: `x` must be new, adjacent to `y` and to no
other vertex of the path. -/
theorem isInducedPath_cons_cons {x y : α} {l : List α} :
    G.isInducedPath (x :: y :: l) ↔ G.isInducedPath (y :: l) ∧ x ∉ y :: l ∧ G.Adj x y ∧
      ∀ z ∈ l, ¬ G.Adj x z := by
  rw [isInducedPath_cons]
  apply and_congr_right; intro _
  apply and_congr_right; intro _
  constructor
  · intro h
    refine ⟨(h 0 (by simp)).2 rfl, fun z hz hxz => ?_⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hz
    have := (h (i + 1) (by simp; omega)).1 (by simpa using hxz)
    omega
  · rintro ⟨hxy, hz⟩ i hi
    rcases i with _ | i
    · simpa using hxy
    · simp only [List.getElem_cons_succ, Nat.add_one_ne_zero, iff_false]
      exact hz _ (List.getElem_mem _)

theorem _root_.SimpleGraph.isInducedPath.tail {l : List α} (h : G.isInducedPath l) : G.isInducedPath l.tail := by
  cases l with
  | nil => exact h
  | cons x l => exact (isInducedPath_cons.1 h).1

theorem isInducedPath_pair {x y : α} (hxy : G.Adj x y) : G.isInducedPath [x, y] :=
  isInducedPath_cons_cons.2 ⟨isInducedPath_singleton G y, by simp [hxy.ne], hxy, by simp⟩

/-- Reversing an induced path gives an induced path. -/
theorem _root_.SimpleGraph.isInducedPath.reverse {l : List α} (h : G.isInducedPath l) :
    G.isInducedPath l.reverse := by
  rw [isInducedPath_iff] at h ⊢
  refine ⟨List.nodup_reverse.2 h.1, fun i j hi hj => ?_⟩
  simp only [List.length_reverse] at hi hj
  simp only [List.getElem_reverse]
  rw [h.2 _ _ (by omega) (by omega)]
  omega

@[simp] theorem isInducedPath_reverse {l : List α} :
    G.isInducedPath l.reverse ↔ G.isInducedPath l :=
  ⟨fun h => by simpa using h.reverse, fun h => h.reverse⟩

/-- A prefix of an induced path is an induced path. -/
theorem _root_.SimpleGraph.isInducedPath.of_append_left {l₁ l₂ : List α} (h : G.isInducedPath (l₁ ++ l₂)) :
    G.isInducedPath l₁ := by
  rw [isInducedPath_iff] at h ⊢
  refine ⟨h.1.sublist (List.sublist_append_left l₁ l₂), fun i j hi hj => ?_⟩
  have := h.2 i j (by simp; omega) (by simp; omega)
  rwa [List.getElem_append_left hi, List.getElem_append_left hj] at this

/-- A suffix of an induced path is an induced path. -/
theorem _root_.SimpleGraph.isInducedPath.of_append_right {l₁ l₂ : List α} (h : G.isInducedPath (l₁ ++ l₂)) :
    G.isInducedPath l₂ := by
  have h' : G.isInducedPath (l₂.reverse ++ l₁.reverse) := by
    rw [← List.reverse_append]; exact h.reverse
  exact isInducedPath_reverse.1 h'.of_append_left

/-- A contiguous sublist of an induced path is an induced path. -/
theorem _root_.SimpleGraph.isInducedPath.of_infix {l l' : List α} (h : G.isInducedPath l') (hl : l <:+: l') :
    G.isInducedPath l := by
  obtain ⟨s, t, rfl⟩ := hl
  exact h.of_append_left.of_append_right

theorem _root_.SimpleGraph.isInducedPath.take {l : List α} (h : G.isInducedPath l) (n : ℕ) :
    G.isInducedPath (l.take n) := by
  rw [← List.take_append_drop n l] at h
  exact h.of_append_left

theorem _root_.SimpleGraph.isInducedPath.drop {l : List α} (h : G.isInducedPath l) (n : ℕ) :
    G.isInducedPath (l.drop n) := by
  rw [← List.take_append_drop n l] at h
  exact h.of_append_right

/-- Appending a vertex `x` after the last vertex `y` of an induced path `l ++ [y]`. -/
theorem isInducedPath_append_pair {x y : α} {l : List α} :
    G.isInducedPath (l ++ [y, x]) ↔ G.isInducedPath (l ++ [y]) ∧ x ∉ l ++ [y] ∧ G.Adj y x ∧
      ∀ z ∈ l, ¬ G.Adj z x := by
  have e1 : (l ++ [y, x]).reverse = x :: y :: l.reverse := by simp
  have e2 : (l ++ [y]).reverse = y :: l.reverse := by simp
  rw [← isInducedPath_reverse, e1, isInducedPath_cons_cons, ← e2, isInducedPath_reverse]
  simp only [List.mem_reverse, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    G.adj_comm x]

/-- An induced path is a chain of adjacent vertices. -/
theorem _root_.SimpleGraph.isInducedPath.isChain {l : List α} (h : G.isInducedPath l) : l.IsChain G.Adj := by
  rw [List.isChain_iff_getElem]
  intro i hi
  exact h.adj_succ hi

/-- Vertices of an induced path that are not consecutive are not adjacent (membership form):
if `x` comes at position `i` and `y` at position `j` with `i + 1 < j`, they are non-adjacent. -/
theorem _root_.SimpleGraph.isInducedPath.not_adj_of_lt {l : List α} (h : G.isInducedPath l) {i j : ℕ}
    (hi : i < l.length) (hj : j < l.length) (hij : i + 1 < j) : ¬ G.Adj l[i] l[j] := by
  rw [h.adj_iff hi hj]; omega

/-- There is an induced path with exactly `path G` vertices (general vertex type). -/
theorem exists_isInducedPath_length_eq_path' {β : Type*} [Fintype β] [DecidableEq β]
    (H : SimpleGraph β) : ∃ l : List β, H.isInducedPath l ∧ l.length = path H := by
  by_contra hne
  push Not at hne
  have h1 : path H ≤ path H - 1 :=
    path_le_of_isInducedPath_length_le H _ (fun l hl => by
      have h2 := length_le_path_of_isInducedPath H l hl
      have h3 := hne l hl
      omega)
  have h0 : path H = 0 := by omega
  exact hne [] (isInducedPath_nil H) (by simp [h0])

/-- Characterisation of `isInducedPath` for an append. -/
theorem isInducedPath_append {l₁ l₂ : List α} :
    G.isInducedPath (l₁ ++ l₂) ↔ G.isInducedPath l₁ ∧ G.isInducedPath l₂ ∧
      (∀ x ∈ l₁, x ∉ l₂) ∧
      ∀ (i j : ℕ) (hi : i < l₁.length) (hj : j < l₂.length),
        (G.Adj l₁[i] l₂[j] ↔ (i + 1 = l₁.length ∧ j = 0)) := by
  constructor
  · intro h
    refine ⟨h.of_append_left, h.of_append_right, ?_, ?_⟩
    · intro x hx hx2
      exact (List.nodup_append.1 h.nodup).2.2 x hx x hx2 rfl
    · intro i j hi hj
      have := h.adj_iff (i := i) (j := l₁.length + j) (by simp; omega) (by simp; omega)
      rw [List.getElem_append_left hi, List.getElem_append_right (by omega)] at this
      simp only [Nat.add_sub_cancel_left] at this
      rw [this]; omega
  · rintro ⟨h₁, h₂, hd, hc⟩
    rw [isInducedPath_iff]
    refine ⟨List.nodup_append.2 ⟨h₁.nodup, h₂.nodup, fun x hx y hy hxy => hd x hx (hxy ▸ hy)⟩,
      fun a b ha hb => ?_⟩
    simp only [List.length_append] at ha hb
    rcases lt_or_ge a l₁.length with ha1 | ha1 <;> rcases lt_or_ge b l₁.length with hb1 | hb1
    · rw [List.getElem_append_left ha1, List.getElem_append_left hb1, h₁.adj_iff ha1 hb1]
    · rw [List.getElem_append_left ha1, List.getElem_append_right hb1,
        hc a (b - l₁.length) ha1 (by omega)]
      omega
    · rw [List.getElem_append_right ha1, List.getElem_append_left hb1, G.adj_comm,
        hc b (a - l₁.length) hb1 (by omega)]
      omega
    · rw [List.getElem_append_right ha1, List.getElem_append_right hb1,
        h₂.adj_iff (by omega) (by omega)]
      omega

/-- **Gluing two induced paths** `l₁ ++ [a]` and `b :: l₂` along an edge `ab`, provided they
are disjoint and `ab` is the only edge between them. -/
theorem isInducedPath_glue {l₁ l₂ : List α} {a b : α}
    (h₁ : G.isInducedPath (l₁ ++ [a])) (h₂ : G.isInducedPath (b :: l₂))
    (hd : ∀ x ∈ l₁ ++ [a], x ∉ b :: l₂) (hab : G.Adj a b)
    (hno : ∀ x ∈ l₁ ++ [a], ∀ y ∈ b :: l₂, G.Adj x y → x = a ∧ y = b) :
    G.isInducedPath (l₁ ++ a :: b :: l₂) := by
  have e : l₁ ++ a :: b :: l₂ = (l₁ ++ [a]) ++ (b :: l₂) := by simp
  rw [e, isInducedPath_append]
  refine ⟨h₁, h₂, hd, fun i j hi hj => ⟨fun hadj => ?_, ?_⟩⟩
  · obtain ⟨hx, hy⟩ := hno _ (List.getElem_mem _) _ (List.getElem_mem _) hadj
    have hlen : l₁.length < (l₁ ++ [a]).length := by simp
    have ha : (l₁ ++ [a])[l₁.length]'hlen = a := by simp
    have hi' : i = l₁.length := by
      exact (List.Nodup.getElem_inj_iff h₁.nodup).1 (hx.trans ha.symm)
    have hj' : j = 0 := by
      have hb : (b :: l₂)[0] = b := rfl
      exact (List.Nodup.getElem_inj_iff h₂.nodup).1 (hy.trans hb.symm)
    simp [hi', hj']
  · rintro ⟨hi', rfl⟩
    have hi'' : i = l₁.length := by simp at hi'; omega
    subst hi''
    simpa using hab

/-- Two vertices of an induced path at positions `i ≤ j` are at distance at most `j - i`. -/
theorem _root_.SimpleGraph.isInducedPath.dist_le {l : List α} (h : G.isInducedPath l)
    {i j : ℕ} (hij : i ≤ j) (hj : j < l.length) :
    G.dist (l[i]'(by omega)) l[j] ≤ j - i := by
  induction j, hij using Nat.le_induction with
  | base => simp
  | succ j hij ih =>
    have hadj := h.adj_succ hj
    have htri := hadj.reachable.dist_triangle_right (l[i]'(by omega))
    rw [dist_eq_one_iff_adj.2 hadj] at htri
    have := ih (by omega)
    omega

/-- Induced paths are preserved by induced embeddings. -/
theorem _root_.SimpleGraph.isInducedPath.map_embedding {β : Type*} [Fintype β] [DecidableEq β]
    {H : SimpleGraph β} (f : H ↪g G) {l : List β} (hl : H.isInducedPath l) :
    G.isInducedPath (l.map f) := by
  rw [isInducedPath_iff] at hl ⊢
  refine ⟨hl.1.map f.injective, fun i j hi hj => ?_⟩
  simp only [List.getElem_map, f.map_adj_iff]
  simp only [List.length_map] at hi hj
  exact hl.2 i j hi hj

/-- `path` is monotone under induced embeddings. -/
theorem path_le_path_of_embedding {β : Type*} [Fintype β] [DecidableEq β]
    {H : SimpleGraph β} (f : H ↪g G) : path H ≤ path G := by
  obtain ⟨l, hl, hlen⟩ := exists_isInducedPath_length_eq_path' H
  rw [← hlen, ← List.length_map (f := f)]
  exact length_le_path_of_isInducedPath G _ (hl.map_embedding f)

/-- `path` of an induced subgraph is at most `path` of the graph. -/
theorem path_induce_le (s : Set α) [Fintype s] : path (G.induce s) ≤ path G :=
  path_le_path_of_embedding (Embedding.induce s)

end InducedPathBasic

/-! ## Part 4b: `path` as a maximum -/

section PathMax

variable (G : SimpleGraph α)

/-- There is an induced path with exactly `path G` vertices. -/
theorem exists_isInducedPath_length_eq_path :
    ∃ l : List α, G.isInducedPath l ∧ l.length = path G :=
  exists_isInducedPath_length_eq_path' G

/-- `path G` is the maximum length of an induced path (characterisation). -/
theorem path_eq_iff (k : ℕ) :
    path G = k ↔ (∃ l : List α, G.isInducedPath l ∧ l.length = k) ∧
      ∀ l : List α, G.isInducedPath l → l.length ≤ k := by
  constructor
  · rintro rfl
    exact ⟨exists_isInducedPath_length_eq_path G, length_le_path_of_isInducedPath G⟩
  · rintro ⟨⟨l, hl, hlk⟩, hk⟩
    exact le_antisymm (path_le_of_isInducedPath_length_le G k hk)
      (hlk ▸ length_le_path_of_isInducedPath G l hl)

/-- Any vertex is an induced path, so `1 ≤ path G` on a nonempty type. -/
theorem one_le_path [Nonempty α] : 1 ≤ path G := by
  obtain ⟨x⟩ := ‹Nonempty α›
  simpa using length_le_path_of_isInducedPath G [x] (isInducedPath_singleton G x)

/-- An edge is an induced path, so `2 ≤ path G` when `G` has an edge. -/
theorem two_le_path_of_adj {x y : α} (h : G.Adj x y) : 2 ≤ path G := by
  simpa using length_le_path_of_isInducedPath G [x, y] (isInducedPath_pair h)

variable {G}

/-- **Non-extendability at the front.** If `x :: l` is a longest induced path and `y` is a
neighbour of `x` off the path, then `y` is adjacent to some vertex of `l`. -/
theorem exists_adj_of_isInducedPath_cons_longest {x y : α} {l : List α}
    (hl : G.isInducedPath (x :: l)) (hlong : (x :: l).length = path G)
    (hy : y ∉ x :: l) (hyx : G.Adj y x) : ∃ z ∈ l, G.Adj y z := by
  by_contra hcon
  push Not at hcon
  have hnew : G.isInducedPath (y :: x :: l) := isInducedPath_cons_cons.2 ⟨hl, hy, hyx, hcon⟩
  have := length_le_path_of_isInducedPath G _ hnew
  simp only [List.length_cons] at this hlong
  omega

/-- **Non-extendability at the back.** If `l ++ [x]` is a longest induced path and `y` is a
neighbour of `x` off the path, then `y` is adjacent to some vertex of `l`. -/
theorem exists_adj_of_isInducedPath_concat_longest {x y : α} {l : List α}
    (hl : G.isInducedPath (l ++ [x])) (hlong : (l ++ [x]).length = path G)
    (hy : y ∉ l ++ [x]) (hyx : G.Adj y x) : ∃ z ∈ l, G.Adj y z := by
  have hl' : G.isInducedPath (x :: l.reverse) := by simpa using hl.reverse
  obtain ⟨z, hz, hyz⟩ := exists_adj_of_isInducedPath_cons_longest hl'
    (by simpa using hlong) (by simpa [or_comm] using hy) hyx
  exact ⟨z, List.mem_reverse.1 hz, hyz⟩

end PathMax

/-! ## Part 1: geodesics are induced paths -/

section Geodesic

variable {G : SimpleGraph α}

/-- A list whose entries are "isometric to an interval of ℕ" is an induced path. -/
theorem isInducedPath_of_dist_eq {l : List α}
    (h : ∀ (i j : ℕ) (hi : i < l.length) (hj : j < l.length), i ≤ j →
      G.dist l[i] l[j] = j - i) :
    G.isInducedPath l := by
  have key : ∀ (i j : ℕ) (hi : i < l.length) (hj : j < l.length),
      G.dist l[i] l[j] = max (j - i) (i - j) := by
    intro i j hi hj
    rcases le_total i j with hij | hij
    · rw [h i j hi hj hij]; omega
    · rw [dist_comm, h j i hj hi hij]; omega
  refine (isInducedPath_iff G).2 ⟨?_, fun i j hi hj => ?_⟩
  · rw [List.nodup_iff_injective_get]
    intro a b hab
    have hd := key a b a.2 b.2
    have : l[(a : ℕ)] = l[(b : ℕ)] := hab
    rw [this, dist_self] at hd
    ext; omega
  · rw [← dist_eq_one_iff_adj, key i j hi hj]
    omega

/-- Along any walk, `dist (getVert i) (getVert j) ≤ j - i`. -/
theorem _root_.SimpleGraph.Walk.dist_getVert_le {u v : α} (p : G.Walk u v) {i j : ℕ} (hij : i ≤ j) :
    G.dist (p.getVert i) (p.getVert j) ≤ j - i := by
  induction j, hij using Nat.le_induction with
  | base => simp
  | succ j hij ih =>
    rcases lt_or_ge j p.length with hj | hj
    · have hadj := p.adj_getVert_succ hj
      have htri := hadj.reachable.dist_triangle_right (p.getVert i)
      rw [dist_eq_one_iff_adj.2 hadj] at htri
      omega
    · have e : p.getVert (j + 1) = p.getVert j :=
        (p.getVert_of_length_le (show p.length ≤ j + 1 by omega)).trans
          (p.getVert_of_length_le hj).symm
      rw [e]
      omega

/-- Along a shortest walk, `dist (getVert i) (getVert j) = j - i`. -/
theorem _root_.SimpleGraph.Walk.dist_getVert_of_length_eq_dist {u v : α} (p : G.Walk u v)
    (hp : p.length = G.dist u v) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ p.length) :
    G.dist (p.getVert i) (p.getVert j) = j - i := by
  refine le_antisymm (p.dist_getVert_le hij) ?_
  have h1 : G.dist u (p.getVert i) ≤ i := by
    simpa [p.getVert_zero] using p.dist_getVert_le (Nat.zero_le i)
  have h2 : G.dist (p.getVert j) v ≤ p.length - j := by
    simpa [p.getVert_length] using p.dist_getVert_le hj
  have t1 := (p.take i).reachable.dist_triangle_left v
  have t2 := (p.drop j).reachable.dist_triangle_right (p.getVert i)
  omega

/-- **Geodesic lemma.** The support of a shortest walk is an induced path. -/
theorem _root_.SimpleGraph.Walk.isInducedPath_support_of_length_eq_dist {u v : α} (p : G.Walk u v)
    (hp : p.length = G.dist u v) : G.isInducedPath p.support := by
  apply isInducedPath_of_dist_eq
  intro i j hi hj hij
  rw [Walk.length_support] at hi hj
  rw [← p.getVert_eq_support_getElem (by omega), ← p.getVert_eq_support_getElem (by omega)]
  exact p.dist_getVert_of_length_eq_dist hp hij (by omega)

/-- In a connected graph any two vertices are the ends of an induced path with
`dist u v + 1` vertices. -/
theorem exists_isInducedPath_length_eq_dist_add_one (hG : G.Connected) (u v : α) :
    ∃ l : List α, G.isInducedPath l ∧ l.length = G.dist u v + 1 ∧
      l.head? = some u ∧ l.getLast? = some v := by
  obtain ⟨p, hp⟩ := hG.exists_walk_length_eq_dist u v
  refine ⟨p.support, p.isInducedPath_support_of_length_eq_dist hp, by
    rw [Walk.length_support, hp], ?_, ?_⟩
  · rw [← Walk.cons_tail_support]; rfl
  · rw [List.getLast?_eq_some_getLast (by simp), Walk.getLast_support]

theorem dist_add_one_le_path (hG : G.Connected) (u v : α) : G.dist u v + 1 ≤ path G := by
  obtain ⟨l, hl, hlen, -⟩ := exists_isInducedPath_length_eq_dist_add_one hG u v
  exact hlen ▸ length_le_path_of_isInducedPath G l hl

theorem eccent_toNat_add_one_le_path (hG : G.Connected) (v : α) :
    (G.eccent v).toNat + 1 ≤ path G := by
  obtain ⟨w, hw⟩ := G.exists_edist_eq_eccent_of_finite v
  rw [← hw]
  exact dist_add_one_le_path hG v w

theorem radius_toNat_add_one_le_path (hG : G.Connected) : G.radius.toNat + 1 ≤ path G := by
  have := hG.nonempty
  obtain ⟨u, hu⟩ := G.exists_eccent_eq_radius
  rw [← hu]
  exact eccent_toNat_add_one_le_path hG u

theorem diam_add_one_le_path (hG : G.Connected) : G.diam + 1 ≤ path G := by
  have := hG.nonempty
  obtain ⟨u, v, huv⟩ := G.exists_dist_eq_diam
  rw [← huv]
  exact dist_add_one_le_path hG u v

/-- A connected graph with two distinct non-adjacent vertices has an induced `P₃`. -/
theorem three_le_path_of_not_adj (hG : G.Connected) {u v : α} (huv : u ≠ v)
    (hnadj : ¬ G.Adj u v) : 3 ≤ path G := by
  have h1 := hG.one_lt_dist_of_ne_of_not_adj huv hnadj
  have h2 := dist_add_one_le_path hG u v
  omega

/-- A connected graph on a nontrivial vertex type has radius at least one. -/
theorem one_le_radius_toNat [Nontrivial α] (hG : G.Connected) : 1 ≤ G.radius.toNat := by
  have h0 := G.radius_ne_zero_of_nontrivial
  have ht : G.radius ≠ ⊤ := (radius_ne_top_iff (G := G)).2 hG
  by_contra h
  apply h0
  have : G.radius.toNat = 0 := by omega
  rcases ENat.toNat_eq_zero.1 this with h' | h'
  · exact h'
  · exact absurd h' ht

end Geodesic

/-! ## Part 2: the C4 case and the reduction of conjecture 133 -/

section Reduction

variable (G : SimpleGraph α)

/-- `G` contains a (not necessarily induced) 4-cycle. Verbatim the `hasC4` of the statement. -/
def HasC4 : Prop :=
  ∃ a b c d : α, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
    G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a

variable {G}

/-- **The C4 case** of conjecture 133 (`cC4 = 0`): `rad + l ^ 0 ≤ path`.
It holds for every connected graph. -/
theorem c4_case (hG : G.Connected) : (G.radius.toNat : ℝ) + l G ^ 0 ≤ path G := by
  rw [pow_zero]
  exact_mod_cast radius_toNat_add_one_le_path hG

/-- `l G` unfolded: the average of `indepNeighborsCard`. -/
theorem l_eq : l G = (∑ v, (indepNeighborsCard G v : ℝ)) / (Fintype.card α : ℝ) := rfl

/-- **Combinatorial reformulation** (real form). -/
theorem rad_add_l_le_path_of_sum_le [Nonempty α]
    (h : ∑ v, (indepNeighborsCard G v : ℝ) ≤
      Fintype.card α * ((path G : ℝ) - G.radius.toNat)) :
    (G.radius.toNat : ℝ) + l G ≤ path G := by
  have hn : (0 : ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos
  have hl : l G ≤ (path G : ℝ) - G.radius.toNat := by
    rw [l_eq, div_le_iff₀ hn, mul_comm]
    exact h
  linarith

/-- **Combinatorial reformulation** (natural-number form):
`∑ v, l(v) + n * rad ≤ n * path` implies `rad + lavg ≤ path`. -/
theorem rad_add_l_le_path_of_sum_le_nat [Nonempty α]
    (h : ∑ v, indepNeighborsCard G v + Fintype.card α * G.radius.toNat ≤
      Fintype.card α * path G) :
    (G.radius.toNat : ℝ) + l G ≤ path G := by
  apply rad_add_l_le_path_of_sum_le
  have h' : ((∑ v, indepNeighborsCard G v + Fintype.card α * G.radius.toNat : ℕ) : ℝ) ≤
      ((Fintype.card α * path G : ℕ) : ℝ) := by exact_mod_cast h
  push_cast at h'
  rw [mul_sub]
  linarith

variable [Nontrivial α]

/-- **Fully proved reduction**: conjecture 133 (verbatim statement) follows from its C4-free
case. -/
theorem conjecture133_of_c4free
    (hfree : ∀ (G : SimpleGraph α) [DecidableRel G.Adj], G.Connected → ¬ HasC4 G →
      (G.radius.toNat : ℝ) + l G ≤ path G)
    (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected) :
    let rad := G.radius.toNat
    let hasC4 := ∃ a b c d : α, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a
    let cC4 : ℕ := if hasC4 then 0 else 1
    (rad : ℝ) + l G ^ cC4 ≤ (path G : ℝ) := by
  intro rad hasC4 cC4
  by_cases hc : hasC4
  · have e : cC4 = 0 := if_pos hc
    rw [e]
    exact c4_case h
  · have e : cC4 = 1 := if_neg hc
    rw [e, pow_one]
    exact hfree G h hc

end Reduction

/-! ## Part 3: local structure of C4-free graphs -/

section C4Free

variable {G : SimpleGraph α}

/-- In a C4-free graph two distinct vertices have at most one common neighbour. -/
theorem eq_of_common_adj_of_not_hasC4 (hC4 : ¬ HasC4 G) {x y a b : α} (hxy : x ≠ y)
    (hxa : G.Adj x a) (hya : G.Adj y a) (hxb : G.Adj x b) (hyb : G.Adj y b) : a = b := by
  by_contra hab
  exact hC4 ⟨x, a, y, b, hxa.ne, hxy, hxb.ne, hya.ne', hab, hyb.ne, hxa, hya.symm, hyb,
    hxb.symm⟩

theorem card_common_neighborFinset_le_one [DecidableRel G.Adj] (hC4 : ¬ HasC4 G) {x y : α}
    (hxy : x ≠ y) : (G.neighborFinset x ∩ G.neighborFinset y).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro a ha b hb
  simp only [Finset.mem_inter, mem_neighborFinset] at ha hb
  exact eq_of_common_adj_of_not_hasC4 hC4 hxy ha.1 ha.2 hb.1 hb.2

/-- In a C4-free graph, inside `N(v)` every vertex has at most one neighbour. -/
theorem eq_of_adj_of_mem_nbhd (hC4 : ¬ HasC4 G) {v w x y : α} (hvw : G.Adj v w)
    (hvx : G.Adj v x) (hvy : G.Adj v y) (hwx : G.Adj w x) (hwy : G.Adj w y) : x = y :=
  eq_of_common_adj_of_not_hasC4 hC4 hvw.ne' hwx hvx hwy hvy

theorem card_filter_adj_nbhd_le_one [DecidableRel G.Adj] (hC4 : ¬ HasC4 G) {v w : α}
    (hvw : G.Adj v w) : ((G.neighborFinset v).filter (G.Adj w)).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro x hx y hy
  simp only [Finset.mem_filter, mem_neighborFinset] at hx hy
  exact eq_of_adj_of_mem_nbhd hC4 hvw hx.1 hy.1 hx.2 hy.2

/-- In a C4-free graph, two vertices at distance two on an induced path have the middle vertex
as their only common neighbour. -/
theorem _root_.SimpleGraph.isInducedPath.eq_mid_of_not_hasC4 (hC4 : ¬ HasC4 G) {l : List α}
    (hl : G.isInducedPath l) {i : ℕ} (hi : i + 2 < l.length) {y : α}
    (hyi : G.Adj y l[i]) (hyj : G.Adj y l[i + 2]) : y = l[i + 1] := by
  have hne : l[i] ≠ l[i + 2] := by
    intro h
    have := (List.Nodup.getElem_inj_iff hl.nodup).1 h
    omega
  exact eq_of_common_adj_of_not_hasC4 hC4 hne hyi.symm hyj.symm (hl.adj_succ (by omega))
    (hl.adj_succ hi).symm

/-- An independent set inside `N(v)` gives a lower bound for `indepNeighborsCard G v`. -/
theorem card_le_indepNeighborsCard {v : α} {I : Finset α} (hI : ∀ x ∈ I, G.Adj v x)
    (hind : G.IsIndepSet (I : Set α)) : I.card ≤ indepNeighborsCard G v := by
  classical
  let J : Finset (G.neighborSet v) := I.subtype (fun x => x ∈ G.neighborSet v)
  have hJ : J.card = I.card := by
    rw [Finset.card_subtype, Finset.filter_true_of_mem]
    exact fun x hx => hI x hx
  have hJind : (G.induce (G.neighborSet v)).IsIndepSet (J : Set (G.neighborSet v)) := by
    intro x hx y hy hxy hadj
    simp only [Finset.mem_coe, Finset.mem_subtype, J] at hx hy
    exact hind hx hy (fun h => hxy (Subtype.ext h)) hadj
  rw [← hJ]
  exact hJind.card_le_indepNum

/-- `indepNeighborsCard G v` is attained by an independent subset of `N(v)` (repo lemma). -/
theorem exists_indepSet_nbhd_card_eq (v : α) :
    ∃ S : Finset α, (∀ s ∈ S, G.Adj v s) ∧ G.IsIndepSet (S : Set α) ∧
      S.card = indepNeighborsCard G v :=
  exists_indepSet_finset_neighbors G v

/-- Characterisation of `indepNeighborsCard` as a maximum. -/
theorem indepNeighborsCard_eq_iff (v : α) (k : ℕ) :
    indepNeighborsCard G v = k ↔
      (∃ S : Finset α, (∀ s ∈ S, G.Adj v s) ∧ G.IsIndepSet (S : Set α) ∧ S.card = k) ∧
      ∀ S : Finset α, (∀ s ∈ S, G.Adj v s) → G.IsIndepSet (S : Set α) → S.card ≤ k := by
  constructor
  · rintro rfl
    exact ⟨exists_indepSet_nbhd_card_eq v, fun S h1 h2 => card_le_indepNeighborsCard h1 h2⟩
  · rintro ⟨⟨S, h1, h2, rfl⟩, hle⟩
    obtain ⟨T, t1, t2, ht⟩ := exists_indepSet_nbhd_card_eq (G := G) v
    exact le_antisymm (ht ▸ hle T t1 t2) (card_le_indepNeighborsCard h1 h2)

variable [DecidableRel G.Adj]

variable (G) in
/-- The edges inside the neighbourhood of `v`. In a C4-free graph their number is the
number of triangles through `v`. -/
def nbhdEdges (v : α) : Finset (Sym2 α) := internalEdges G (G.neighborFinset v)

theorem mk_mem_nbhdEdges {v a b : α} :
    s(a, b) ∈ nbhdEdges G v ↔ G.Adj a b ∧ G.Adj v a ∧ G.Adj v b := by
  simp [nbhdEdges, internalEdges, Finset.insert_subset_iff, Sym2.toFinset_mk_eq]

/-- **Upper bound.** In a C4-free graph, an independent set `I ⊆ N(v)` satisfies
`|I| + #edges(N(v)) ≤ deg v`. -/
theorem card_add_card_nbhdEdges_le (hC4 : ¬ HasC4 G) (v : α) {I : Finset α}
    (hI : ∀ x ∈ I, G.Adj v x) (hind : G.IsIndepSet (I : Set α)) :
    I.card + (nbhdEdges G v).card ≤ G.degree v := by
  have hsub : I ⊆ G.neighborFinset v := fun x hx => (mem_neighborFinset _ _ _).2 (hI x hx)
  have key : (nbhdEdges G v).card ≤ (G.neighborFinset v \ I).card := by
    apply Finset.card_le_card_of_forall_subsingleton (fun e w => w ∈ e)
    · intro e he
      induction e using Sym2.ind with
      | h a b =>
        obtain ⟨hab, hva, hvb⟩ := mk_mem_nbhdEdges.1 he
        by_cases ha : a ∈ I
        · by_cases hb : b ∈ I
          · exact absurd hab (hind ha hb hab.ne)
          · exact ⟨b, Finset.mem_sdiff.2 ⟨(mem_neighborFinset _ _ _).2 hvb, hb⟩,
              Sym2.mem_mk_right a b⟩
        · exact ⟨a, Finset.mem_sdiff.2 ⟨(mem_neighborFinset _ _ _).2 hva, ha⟩,
            Sym2.mem_mk_left a b⟩
    · intro w _ e₁ he₁ e₂ he₂
      obtain ⟨he₁, hw₁⟩ := he₁
      obtain ⟨he₂, hw₂⟩ := he₂
      obtain ⟨x, rfl⟩ := Sym2.mem_iff_exists.1 hw₁
      obtain ⟨y, rfl⟩ := Sym2.mem_iff_exists.1 hw₂
      obtain ⟨hwx, hvw, hvx⟩ := mk_mem_nbhdEdges.1 he₁
      obtain ⟨hwy, -, hvy⟩ := mk_mem_nbhdEdges.1 he₂
      rw [eq_of_adj_of_mem_nbhd hC4 hvw hvx hvy hwx hwy]
  have hcard := Finset.card_sdiff_add_card_eq_card hsub
  rw [card_neighborFinset_eq_degree] at hcard
  omega

/-- **Lower bound.** In a C4-free graph there is an independent `I ⊆ N(v)` with
`deg v ≤ |I| + #edges(N(v))` (drop the larger endpoint of each edge inside `N(v)`). -/
theorem exists_indepSet_degree_le_card_add (hC4 : ¬ HasC4 G) (v : α) :
    ∃ I : Finset α, (∀ x ∈ I, G.Adj v x) ∧ G.IsIndepSet (I : Set α) ∧
      G.degree v ≤ I.card + (nbhdEdges G v).card := by
  set N := G.neighborFinset v with hN
  let e := Fintype.equivFin α
  let P : α → Prop := fun w => ∃ x ∈ N, G.Adj w x ∧ e x < e w
  let B := N.filter P
  let I := N.filter (fun w => ¬ P w)
  have hmemN : ∀ {x}, x ∈ N ↔ G.Adj v x := fun {x} => mem_neighborFinset _ _ _
  -- two adjacent vertices of `N` cannot both be in `B`
  have hBB : ∀ {a b : α}, a ∈ B → b ∈ B → G.Adj a b → False := by
    intro a b ha hb hab
    obtain ⟨haN, x, hxN, hax, hxa⟩ := Finset.mem_filter.1 ha
    obtain ⟨hbN, y, hyN, hby, hyb⟩ := Finset.mem_filter.1 hb
    have h1 : x = b := eq_of_adj_of_mem_nbhd hC4 (hmemN.1 haN) (hmemN.1 hxN) (hmemN.1 hbN)
      hax hab
    have h2 : y = a := eq_of_adj_of_mem_nbhd hC4 (hmemN.1 hbN) (hmemN.1 hyN) (hmemN.1 haN)
      hby hab.symm
    subst h1; subst h2
    exact lt_asymm hxa hyb
  have hB : B.card ≤ (nbhdEdges G v).card := by
    apply Finset.card_le_card_of_forall_subsingleton (fun w e => w ∈ e)
    · intro w hw
      obtain ⟨hwN, x, hxN, hwx, -⟩ := Finset.mem_filter.1 hw
      exact ⟨s(w, x), mk_mem_nbhdEdges.2 ⟨hwx, hmemN.1 hwN, hmemN.1 hxN⟩, Sym2.mem_mk_left w x⟩
    · intro f hf
      induction f using Sym2.ind with
      | h a b =>
        obtain ⟨hab, -, -⟩ := mk_mem_nbhdEdges.1 hf
        intro w₁ hw₁ w₂ hw₂
        obtain ⟨hw₁B, hw₁e⟩ := hw₁
        obtain ⟨hw₂B, hw₂e⟩ := hw₂
        rcases Sym2.mem_iff.1 hw₁e with rfl | rfl <;> rcases Sym2.mem_iff.1 hw₂e with rfl | rfl
        · rfl
        · exact (hBB hw₁B hw₂B hab).elim
        · exact (hBB hw₂B hw₁B hab).elim
        · rfl
  refine ⟨I, fun x hx => hmemN.1 (Finset.mem_filter.1 hx).1, ?_, ?_⟩
  · intro a ha b hb hab hadj
    rw [Finset.mem_coe, Finset.mem_filter] at ha hb
    rcases lt_or_gt_of_ne (e.injective.ne hab) with h | h
    · exact hb.2 ⟨a, ha.1, hadj.symm, h⟩
    · exact ha.2 ⟨b, hb.1, hadj, h⟩
  · have hsplit := Finset.card_filter_add_card_filter_not (s := N) P
    have hdeg : N.card = G.degree v := card_neighborFinset_eq_degree G v
    have h1 : (N.filter P).card = B.card := rfl
    have h2 : (N.filter (fun w => ¬ P w)).card = I.card := rfl
    omega

/-- **`l(v) = deg(v) - t(v)`** for C4-free graphs, where `t(v)` = number of edges inside
`N(v)`. -/
theorem indepNeighborsCard_add_card_nbhdEdges (hC4 : ¬ HasC4 G) (v : α) :
    indepNeighborsCard G v + (nbhdEdges G v).card = G.degree v := by
  apply le_antisymm
  · obtain ⟨S, h1, h2, h3⟩ := exists_indepSet_nbhd_card_eq (G := G) v
    rw [← h3]
    exact card_add_card_nbhdEdges_le hC4 v h1 h2
  · obtain ⟨I, h1, h2, h3⟩ := exists_indepSet_degree_le_card_add hC4 v
    have := card_le_indepNeighborsCard h1 h2
    omega

theorem indepNeighborsCard_eq_degree_sub (hC4 : ¬ HasC4 G) (v : α) :
    indepNeighborsCard G v = G.degree v - (nbhdEdges G v).card := by
  have := indepNeighborsCard_add_card_nbhdEdges hC4 v
  omega

/-- `l(v) ≤ deg(v)` (repo lemma, no C4 hypothesis). -/
theorem indepNeighborsCard_le_degree' (v : α) : indepNeighborsCard G v ≤ G.degree v :=
  indepNeighborsCard_le_degree G v

/-- Summed form: in a C4-free graph `∑ l(v) + ∑ t(v) = 2 m`. -/
theorem sum_indepNeighborsCard_add_sum_card_nbhdEdges (hC4 : ¬ HasC4 G) :
    ∑ v, indepNeighborsCard G v + ∑ v, (nbhdEdges G v).card = 2 * G.edgeFinset.card := by
  rw [← Finset.sum_add_distrib, ← G.sum_degrees_eq_twice_card_edges]
  exact Finset.sum_congr rfl (fun v _ => indepNeighborsCard_add_card_nbhdEdges hC4 v)


/-- Double counting: `∑ v, t(v) = ∑_{e ∈ E} #{v : e ⊆ N(v)}` (no C4 hypothesis). -/
theorem sum_card_nbhdEdges_eq :
    ∑ v, (nbhdEdges G v).card =
      ∑ e ∈ G.edgeFinset, (Finset.univ.filter (fun v => e ∈ nbhdEdges G v)).card := by
  have hsub : ∀ v, nbhdEdges G v ⊆ G.edgeFinset := fun v => Finset.filter_subset _ _
  have h1 : ∀ v, (nbhdEdges G v).card =
      ∑ e ∈ G.edgeFinset, if e ∈ nbhdEdges G v then 1 else 0 := by
    intro v
    rw [Finset.sum_boole, Nat.cast_id, Finset.filter_mem_eq_inter,
      Finset.inter_eq_right.2 (hsub v)]
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun e _ => ?_)
  rw [Finset.sum_boole, Nat.cast_id]

variable (G) in
/-- The edges of `G` that lie in a triangle. -/
def triangleEdges : Finset (Sym2 α) :=
  G.edgeFinset.filter (fun e => ∃ v, e ∈ nbhdEdges G v)

/-- In a C4-free graph every edge lies in at most one triangle. -/
theorem card_filter_mem_nbhdEdges_le_one (hC4 : ¬ HasC4 G) {e : Sym2 α}
    (he : e ∈ G.edgeFinset) : (Finset.univ.filter (fun v => e ∈ nbhdEdges G v)).card ≤ 1 := by
  induction e using Sym2.ind with
  | h a b =>
    have hab : G.Adj a b := mem_edgeFinset.1 he
    rw [Finset.card_le_one]
    intro x hx y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mk_mem_nbhdEdges] at hx hy
    exact eq_of_common_adj_of_not_hasC4 hC4 hab.ne hx.2.1.symm hx.2.2.symm hy.2.1.symm
      hy.2.2.symm

/-- In a C4-free graph `∑ v, t(v)` is the number of edges lying in a triangle. -/
theorem sum_card_nbhdEdges_eq_card_triangleEdges (hC4 : ¬ HasC4 G) :
    ∑ v, (nbhdEdges G v).card = (triangleEdges G).card := by
  rw [sum_card_nbhdEdges_eq, triangleEdges, Finset.card_filter]
  refine Finset.sum_congr rfl (fun e he => ?_)
  have h := card_filter_mem_nbhdEdges_le_one hC4 he
  by_cases hex : ∃ v, e ∈ nbhdEdges G v
  · rw [if_pos hex]
    obtain ⟨v, hv⟩ := hex
    have : 0 < (Finset.univ.filter (fun v => e ∈ nbhdEdges G v)).card :=
      Finset.card_pos.2 ⟨v, by simp [hv]⟩
    omega
  · rw [if_neg hex, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro v _ hv
    exact hex ⟨v, hv⟩

/-- **Edge form** for C4-free graphs: `∑ v, l(v) + #(edges in triangles) = 2 m`, i.e.
`∑ v, l(v) = ∑_{e ∈ E} (2 - [e lies in a triangle])`. -/
theorem sum_indepNeighborsCard_add_card_triangleEdges (hC4 : ¬ HasC4 G) :
    ∑ v, indepNeighborsCard G v + (triangleEdges G).card = 2 * G.edgeFinset.card := by
  rw [← sum_card_nbhdEdges_eq_card_triangleEdges hC4]
  exact sum_indepNeighborsCard_add_sum_card_nbhdEdges hC4

/-! ### Endpoint lemma (briefing fact 4) -/

/-- In a C4-free graph, a vertex `z ∉ x :: l` adjacent to `x` and to `l[1]` does not exist
when `x :: l` is an induced path (`x, l[0], l[1]` would close a 4-cycle with `z`). -/
theorem not_adj_head_of_adj_second (hC4 : ¬ HasC4 G) {x z : α} {l : List α}
    (hl : G.isInducedPath (x :: l)) (hz : z ∉ x :: l) (h1 : 1 < l.length)
    (hzx : G.Adj z x) (hz1 : G.Adj z l[1]) : False := by
  have hx0 : G.Adj x l[0] := ((isInducedPath_cons.1 hl).2.2 0 (by omega)).2 rfl
  have h01 : G.Adj l[0] l[1] := (isInducedPath_cons.1 hl).1.adj_succ h1
  have hx1 : x ≠ l[1] := fun h => (isInducedPath_cons.1 hl).2.1 (h ▸ List.getElem_mem _)
  have := eq_of_common_adj_of_not_hasC4 hC4 hx1 hzx.symm hz1.symm hx0 h01.symm
  exact hz (List.mem_cons_of_mem _ (this ▸ List.getElem_mem _))

/-- Every neighbour of the first vertex `x` of a longest induced path `x :: l`
(C4-free graph) is adjacent to or equal to some `l[k]` with `k ≠ 1`. -/
theorem exists_index_of_adj_head_longest (hC4 : ¬ HasC4 G) {x z : α} {l : List α}
    (hl : G.isInducedPath (x :: l)) (hlong : (x :: l).length = path G) (hzx : G.Adj z x) :
    ∃ k, ∃ hk : k < l.length, k ≠ 1 ∧ (G.Adj z l[k] ∨ z = l[k]) := by
  by_cases hz : z ∈ x :: l
  · rcases List.mem_cons.1 hz with rfl | hzl
    · exact absurd hzx (G.irrefl)
    · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hzl
      have := ((isInducedPath_cons.1 hl).2.2 k hk).1 hzx.symm
      exact ⟨k, hk, by omega, Or.inr rfl⟩
  · obtain ⟨w, hw, hzw⟩ := exists_adj_of_isInducedPath_cons_longest hl hlong hz hzx
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hw
    refine ⟨k, hk, ?_, Or.inl hzw⟩
    rintro rfl
    exact not_adj_head_of_adj_second hC4 hl hz hk hzx hzw

/-- **Endpoint lemma, independence form.** If `x :: l` is a longest induced path of a C4-free
graph, then `l(x) ≤ max 1 (path G - 2)`. -/
theorem indepNeighborsCard_head_le (hC4 : ¬ HasC4 G) {x : α} {l : List α}
    (hl : G.isInducedPath (x :: l)) (hlong : (x :: l).length = path G) :
    indepNeighborsCard G x ≤ max 1 (path G - 2) := by
  obtain ⟨S, hS, hind, hcard⟩ := exists_indepSet_nbhd_card_eq (G := G) x
  let K := (Finset.range l.length).erase 1
  have hle : S.card ≤ K.card := by
    apply Finset.card_le_card_of_forall_subsingleton
      (fun z k => ∃ hk : k < l.length, G.Adj z l[k] ∨ z = l[k])
    · intro z hz
      obtain ⟨k, hk, hk1, h⟩ := exists_index_of_adj_head_longest hC4 hl hlong (hS z hz).symm
      exact ⟨k, Finset.mem_erase.2 ⟨hk1, Finset.mem_range.2 hk⟩, hk, h⟩
    · intro k _ z₁ hz₁ z₂ hz₂
      obtain ⟨hz₁S, hk, h₁⟩ := hz₁
      obtain ⟨hz₂S, _, h₂⟩ := hz₂
      have hxk : x ≠ l[k] := fun h => (isInducedPath_cons.1 hl).2.1 (h ▸ List.getElem_mem _)
      rcases h₁ with h₁ | rfl <;> rcases h₂ with h₂ | h₂
      · exact eq_of_common_adj_of_not_hasC4 hC4 hxk (hS z₁ hz₁S) h₁.symm (hS z₂ hz₂S) h₂.symm
      · by_contra hne
        exact hind hz₁S hz₂S hne (h₂ ▸ h₁)
      · by_contra hne
        exact hind hz₁S hz₂S hne (h₂.symm)
      · exact h₂.symm
  have hK : K.card ≤ max 1 (path G - 2) := by
    have h1 : K.card ≤ (Finset.range l.length).card := Finset.card_erase_le
    rw [Finset.card_range] at h1
    simp only [List.length_cons] at hlong
    rcases Nat.lt_or_ge l.length 2 with h | h
    · omega
    · have h2 : K.card = l.length - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_range.2 (by omega)), Finset.card_range]
      omega
  omega

/-- **Endpoint lemma, degree form.** If `x :: l` is a longest induced path of a C4-free graph,
then `deg x ≤ max 2 (path G - 1)`. -/
theorem degree_head_le (hC4 : ¬ HasC4 G) {x : α} {l : List α}
    (hl : G.isInducedPath (x :: l)) (hlong : (x :: l).length = path G) :
    G.degree x ≤ max 2 (path G - 1) := by
  simp only [List.length_cons] at hlong
  rcases Nat.eq_zero_or_pos l.length with h0 | hpos
  · -- `path G = 1`: `x` has no neighbour, otherwise an edge would be a longer induced path
    have hdeg : G.degree x = 0 := by
      rw [← card_neighborFinset_eq_degree, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro y hy
      have := two_le_path_of_adj G ((mem_neighborFinset _ _ _).1 hy)
      omega
    omega
  · let Y := (G.neighborFinset x).erase l[0]
    let K := (Finset.range l.length).erase 1
    have hY : Y.card ≤ K.card := by
      apply Finset.card_le_card_of_forall_subsingleton
        (fun z k => ∃ hk : k < l.length, G.Adj z l[k])
      · intro z hz
        obtain ⟨hz0, hzN⟩ := Finset.mem_erase.1 hz
        have hzx := ((mem_neighborFinset _ _ _).1 hzN).symm
        obtain ⟨k, hk, hk1, h⟩ := exists_index_of_adj_head_longest hC4 hl hlong hzx
        rcases h with h | rfl
        · exact ⟨k, Finset.mem_erase.2 ⟨hk1, Finset.mem_range.2 hk⟩, hk, h⟩
        · have := ((isInducedPath_cons.1 hl).2.2 k hk).1 hzx.symm
          subst this
          exact absurd rfl hz0
      · intro k _ z₁ hz₁ z₂ hz₂
        obtain ⟨hz₁Y, hk, h₁⟩ := hz₁
        obtain ⟨hz₂Y, _, h₂⟩ := hz₂
        have hxk : x ≠ l[k] := fun h => (isInducedPath_cons.1 hl).2.1 (h ▸ List.getElem_mem _)
        exact eq_of_common_adj_of_not_hasC4 hC4 hxk
          ((mem_neighborFinset _ _ _).1 (Finset.mem_erase.1 hz₁Y).2) h₁.symm
          ((mem_neighborFinset _ _ _).1 (Finset.mem_erase.1 hz₂Y).2) h₂.symm
    have hYcard : G.degree x ≤ Y.card + 1 := by
      have := Finset.pred_card_le_card_erase (s := G.neighborFinset x) (a := l[0])
      rw [card_neighborFinset_eq_degree] at this
      change _ ≤ Y.card at this
      omega
    have h1 : K.card ≤ (Finset.range l.length).card := Finset.card_erase_le
    rw [Finset.card_range] at h1
    rcases Nat.lt_or_ge l.length 2 with h | h
    · omega
    · have h2 : K.card = l.length - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_range.2 (by omega)), Finset.card_range]
      omega

/-- Endpoint lemma for the last vertex of a longest induced path (independence form). -/
theorem indepNeighborsCard_last_le (hC4 : ¬ HasC4 G) {x : α} {l : List α}
    (hl : G.isInducedPath (l ++ [x])) (hlong : (l ++ [x]).length = path G) :
    indepNeighborsCard G x ≤ max 1 (path G - 2) :=
  indepNeighborsCard_head_le hC4 (l := l.reverse) (by simpa using hl.reverse)
    (by simpa using hlong)

/-- Endpoint lemma for the last vertex of a longest induced path (degree form). -/
theorem degree_last_le (hC4 : ¬ HasC4 G) {x : α} {l : List α}
    (hl : G.isInducedPath (l ++ [x])) (hlong : (l ++ [x]).length = path G) :
    G.degree x ≤ max 2 (path G - 1) :=
  degree_head_le hC4 (l := l.reverse) (by simpa using hl.reverse) (by simpa using hlong)

end C4Free

/-! ## Part 5: Erdős–Saks–Sós / Chung: `path G ≥ 2 rad G - 1`

Proof (F. Chung, in Erdős–Saks–Sós 1986, Thm 2.2): induction on `|V|`. Take a non-cut vertex
`v`. If `rad (G - v) ≥ rad G`, use induction. Otherwise a centre `c` of `G - v` is within
`r - 1` of every vertex except `v`, and `d(c, v) = r`. Let `c = v₀, …, v_r = v` be a geodesic,
`w` a vertex with `d(v₂, w) ≥ r` and `c = u₀, …, u_k = w` a geodesic (`k ∈ {r-2, r-1}`).
Then `v_r … v₁ v₀ u₁ … u_k` is induced, unless `v₁ ~ u₁` (and `k = r - 1`), in which case
`v_r … v₁ u₁ … u_k` is. -/

section ESS

variable {G : SimpleGraph α}

theorem eccent_ne_top_of_connected (hG : G.Connected) (x : α) : G.eccent x ≠ ⊤ := by
  obtain ⟨w, hw⟩ := G.exists_edist_eq_eccent_of_finite x
  rw [← hw]
  exact edist_ne_top_iff_reachable.2 (hG x w)

theorem dist_le_eccent_toNat (hG : G.Connected) (x w : α) :
    G.dist x w ≤ (G.eccent x).toNat :=
  ENat.toNat_le_toNat edist_le_eccent (eccent_ne_top_of_connected hG x)

theorem exists_dist_eq_eccent_toNat (x : α) : ∃ w, G.dist x w = (G.eccent x).toNat := by
  obtain ⟨w, hw⟩ := G.exists_edist_eq_eccent_of_finite x
  exact ⟨w, by rw [← hw]; rfl⟩

theorem radius_toNat_le_eccent_toNat (hG : G.Connected) (x : α) :
    G.radius.toNat ≤ (G.eccent x).toNat :=
  ENat.toNat_le_toNat radius_le_eccent (eccent_ne_top_of_connected hG x)

/-- Every vertex has a vertex at distance at least `rad G`. -/
theorem exists_radius_toNat_le_dist (hG : G.Connected) (x : α) :
    ∃ w, G.radius.toNat ≤ G.dist x w := by
  obtain ⟨w, hw⟩ := exists_dist_eq_eccent_toNat (G := G) x
  exact ⟨w, hw ▸ radius_toNat_le_eccent_toNat hG x⟩

/-- Distances in an induced subgraph dominate distances in the graph. -/
theorem dist_le_dist_induce {s : Set α} (hs : (G.induce s).Connected) (x y : s) :
    G.dist x y ≤ (G.induce s).dist x y := by
  obtain ⟨p, hp⟩ := hs.exists_walk_length_eq_dist x y
  rw [← hp, ← p.length_map (Embedding.induce s).toHom]
  exact dist_le _

/-- **Chung's construction.** Let `r ≥ 2` be such that every vertex has a vertex at distance
`≥ r`, and let `c, v` be such that `d(c, v) ≥ r` while `d(c, w) ≤ r - 1` for all `w ≠ v`.
Then `G` has an induced path on `2 r - 1` vertices. -/
theorem two_mul_le_path_add_one_of_center (hG : G.Connected) {r : ℕ} (hr : 2 ≤ r)
    (hecc : ∀ x, ∃ w, r ≤ G.dist x w) {c v : α} (hcv : r ≤ G.dist c v)
    (hother : ∀ w, w ≠ v → G.dist c w + 1 ≤ r) : 2 * r ≤ path G + 1 := by
  have tri : ∀ x y z : α, G.dist x z ≤ G.dist x y + G.dist y z :=
    fun x y z => hG.dist_triangle
  obtain ⟨p, hp⟩ := hG.exists_walk_length_eq_dist c v
  have dp : ∀ i j, i ≤ j → j ≤ p.length → G.dist (p.getVert i) (p.getVert j) = j - i :=
    fun i j hij hj => p.dist_getVert_of_length_eq_dist hp hij hj
  -- `d(c, v) = r`
  have hlen : p.length = r := by
    have hne : p.getVert (p.length - 1) ≠ v := by
      intro h
      have h1 := dp (p.length - 1) p.length (by omega) le_rfl
      rw [h, p.getVert_length, dist_self] at h1
      omega
    have h1 := hother _ hne
    have h2 := dp 0 (p.length - 1) (by omega) (by omega)
    rw [p.getVert_zero] at h2
    omega
  -- the far vertex `w` from `v₂`
  obtain ⟨w, hw⟩ := hecc (p.getVert 2)
  have hwv : w ≠ v := by
    rintro rfl
    have := dp 2 p.length (by omega) le_rfl
    rw [p.getVert_length] at this
    omega
  have hk1 := hother w hwv
  obtain ⟨q, hq⟩ := hG.exists_walk_length_eq_dist c w
  have dq : ∀ i j, i ≤ j → j ≤ q.length → G.dist (q.getVert i) (q.getVert j) = j - i :=
    fun i j hij hj => q.dist_getVert_of_length_eq_dist hq hij hj
  have hk2 : r ≤ q.length + 2 := by
    have h1 := tri (p.getVert 2) c w
    have h2 := dp 0 2 (by omega) (by omega)
    rw [p.getVert_zero, SimpleGraph.dist_comm] at h2
    omega
  have hcv' : ∀ j, j ≤ r → G.dist c (p.getVert j) = j := fun j hj => by
    simpa [p.getVert_zero] using dp 0 j (by omega) (by omega)
  have hcu : ∀ i, i ≤ q.length → G.dist c (q.getVert i) = i := fun i hi => by
    simpa [q.getVert_zero] using dq 0 i (by omega) hi
  have huw : ∀ i, i ≤ q.length → G.dist (q.getVert i) w = q.length - i := fun i hi => by
    simpa [q.getVert_length] using dq i q.length hi le_rfl
  set k := q.length with hk
  have hv2 : ∀ j, 2 ≤ j → j ≤ r → G.dist (p.getVert 2) (p.getVert j) = j - 2 :=
    fun j h1 h2 => dp 2 j h1 (by omega)
  -- (F3) `v_j` (`j ≥ 2`) is far from every `u_i`
  have F3 : ∀ j i, 2 ≤ j → j ≤ r → i ≤ k → 2 ≤ G.dist (p.getVert j) (q.getVert i) := by
    intro j i hj hjr hik
    by_contra hcon
    have t1 := tri c (q.getVert i) (p.getVert j)
    have t2 := tri (p.getVert 2) (p.getVert j) w
    have t3 := tri (p.getVert j) (q.getVert i) w
    rw [hcv' j hjr, hcu i hik, SimpleGraph.dist_comm (u := q.getVert i)] at t1
    rw [hv2 j hj hjr] at t2
    rw [huw i hik] at t3
    omega
  -- (F4) `v₁` is close to `u_i` (`i ≥ 1`) only if `i = 1`, `k = r - 1` and they are adjacent
  have F4 : ∀ i, 1 ≤ i → i ≤ k → G.dist (p.getVert 1) (q.getVert i) ≤ 1 →
      i = 1 ∧ k + 1 = r ∧ G.dist (p.getVert 1) (q.getVert i) = 1 := by
    intro i hi hik hd
    have t2 := tri (p.getVert 2) (p.getVert 1) w
    have t3 := tri (p.getVert 1) (q.getVert i) w
    have h21 := dp 1 2 (by omega) (by omega)
    rw [SimpleGraph.dist_comm] at h21
    rw [huw i hik] at t3
    omega
  have adj_iff_dist : ∀ x y : α, G.Adj x y ↔ G.dist x y = 1 := fun x y => dist_eq_one_iff_adj.symm
  -- the two halves
  let A := (List.range (r + 1)).map (fun a => p.getVert (r - a))
  let A' := (List.range r).map (fun a => p.getVert (r - a))
  let B := (List.range k).map (fun b => q.getVert (b + 1))
  have hA : G.isInducedPath A := by
    apply isInducedPath_of_dist_eq
    intro a b ha hb hab
    simp only [A, List.length_map, List.length_range] at ha hb
    simp only [A, List.getElem_map, List.getElem_range]
    rw [SimpleGraph.dist_comm, dp (r - b) (r - a) (by omega) (by omega)]
    omega
  have hA' : G.isInducedPath A' := by
    apply isInducedPath_of_dist_eq
    intro a b ha hb hab
    simp only [A', List.length_map, List.length_range] at ha hb
    simp only [A', List.getElem_map, List.getElem_range]
    rw [SimpleGraph.dist_comm, dp (r - b) (r - a) (by omega) (by omega)]
    omega
  have hB : G.isInducedPath B := by
    apply isInducedPath_of_dist_eq
    intro a b ha hb hab
    simp only [B, List.length_map, List.length_range] at ha hb
    simp only [B, List.getElem_map, List.getElem_range]
    rw [dq (a + 1) (b + 1) (by omega) (by omega)]
    omega
  have hdist0 : ∀ x y : α, x = y → G.dist x y = 0 := fun x y h => h ▸ dist_self
  by_cases hcase : ∃ i, 1 ≤ i ∧ i ≤ k ∧ G.Adj (p.getVert 1) (q.getVert i)
  · -- `v₁ ~ u₁`: use `v_r … v₁ u₁ … u_k`
    obtain ⟨i₀, hi₀, hi₀k, hadj⟩ := hcase
    obtain ⟨rfl, hkr, -⟩ := F4 i₀ hi₀ hi₀k ((adj_iff_dist _ _).1 hadj).le
    have hL : G.isInducedPath (A' ++ B) := by
      refine isInducedPath_append.2 ⟨hA', hB, ?_, ?_⟩
      · intro x hx hxB
        simp only [A', B, List.mem_map, List.mem_range] at hx hxB
        obtain ⟨a, ha, rfl⟩ := hx
        obtain ⟨b, hb, hb'⟩ := hxB
        have h0 := hdist0 _ _ hb'.symm
        rcases Nat.lt_or_ge (r - a) 2 with h | h
        · have := F4 (b + 1) (by omega) (by omega) (by
            rw [show r - a = 1 by omega] at h0; omega)
          rw [show r - a = 1 by omega] at h0
          omega
        · have := F3 (r - a) (b + 1) h (by omega) (by omega)
          omega
      · intro a b ha hb
        simp only [A', B, List.length_map, List.length_range] at ha hb
        simp only [A', B, List.getElem_map, List.getElem_range, List.length_map,
          List.length_range]
        rw [adj_iff_dist]
        rcases Nat.lt_or_ge (r - a) 2 with h | h
        · rw [show r - a = 1 by omega]
          constructor
          · intro hd
            have := F4 (b + 1) (by omega) (by omega) hd.le
            omega
          · rintro ⟨-, rfl⟩
            exact (F4 1 le_rfl (by omega) ((adj_iff_dist _ _).1 hadj).le).2.2
        · have := F3 (r - a) (b + 1) h (by omega) (by omega)
          omega
    have := length_le_path_of_isInducedPath G _ hL
    simp only [A', B, List.length_append, List.length_map, List.length_range] at this
    omega
  · -- no chord at `v₁`: use `v_r … v₁ v₀ u₁ … u_k`
    push Not at hcase
    have hL : G.isInducedPath (A ++ B) := by
      refine isInducedPath_append.2 ⟨hA, hB, ?_, ?_⟩
      · intro x hx hxB
        simp only [A, B, List.mem_map, List.mem_range] at hx hxB
        obtain ⟨a, ha, rfl⟩ := hx
        obtain ⟨b, hb, hb'⟩ := hxB
        have h0 := hdist0 _ _ hb'.symm
        rcases Nat.lt_or_ge (r - a) 1 with h | h
        · rw [show r - a = 0 by omega, p.getVert_zero] at h0
          rw [hcu (b + 1) (by omega)] at h0
          omega
        rcases Nat.lt_or_ge (r - a) 2 with h' | h'
        · rw [show r - a = 1 by omega] at h0
          have := F4 (b + 1) (by omega) (by omega) (by omega)
          omega
        · have := F3 (r - a) (b + 1) h' (by omega) (by omega)
          omega
      · intro a b ha hb
        simp only [A, B, List.length_map, List.length_range] at ha hb
        simp only [A, B, List.getElem_map, List.getElem_range, List.length_map,
          List.length_range]
        rcases Nat.lt_or_ge (r - a) 1 with h | h
        · rw [show r - a = 0 by omega, p.getVert_zero, adj_iff_dist, hcu (b + 1) (by omega)]
          omega
        rcases Nat.lt_or_ge (r - a) 2 with h' | h'
        · rw [show r - a = 1 by omega]
          simp only [hcase (b + 1) (by omega) (by omega), false_iff]
          omega
        · rw [adj_iff_dist]
          have := F3 (r - a) (b + 1) h' (by omega) (by omega)
          omega
    have := length_le_path_of_isInducedPath G _ hL
    simp only [A, B, List.length_append, List.length_map, List.length_range] at this
    omega

end ESS

universe u

/-- Auxiliary induction for the Erdős–Saks–Sós bound. -/
theorem two_mul_radius_le_path_add_one_aux (n : ℕ) :
    ∀ {β : Type u} [Fintype β] [DecidableEq β] (H : SimpleGraph β),
      Fintype.card β = n → H.Connected → 2 * H.radius.toNat ≤ path H + 1 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro β _ _ H hn hH
  have hne := hH.nonempty
  set r := H.radius.toNat with hr
  by_cases hr1 : r ≤ 1
  · have := one_le_path H
    omega
  push Not at hr1
  have hnt : Nontrivial β := by
    by_contra hnt
    rw [not_nontrivial_iff_subsingleton] at hnt
    have : H.radius = 0 := H.radius_eq_zero_iff.2 ⟨hne, hnt⟩
    rw [this] at hr
    simp at hr
    omega
  obtain ⟨v, hv⟩ := hH.exists_connected_induce_compl_singleton_of_finite_nontrivial
  have hcard : Fintype.card ({v}ᶜ : Set β) < n := by
    rw [← hn]
    exact Fintype.card_subtype_lt (p := (· ∈ ({v}ᶜ : Set β))) (x := v) (by simp)
  by_cases hcase : r ≤ (H.induce ({v}ᶜ : Set β)).radius.toNat
  · have h1 := ih _ hcard (H.induce ({v}ᶜ : Set β)) rfl hv
    have h2 := path_induce_le (G := H) ({v}ᶜ : Set β)
    omega
  · push Not at hcase
    have hne' := hv.nonempty
    obtain ⟨c, hc⟩ := (H.induce ({v}ᶜ : Set β)).exists_eccent_eq_radius
    have hother : ∀ w, w ≠ v → H.dist c w + 1 ≤ r := by
      intro w hw
      have h1 := dist_le_dist_induce hv c ⟨w, hw⟩
      have h2 := dist_le_eccent_toNat hv c ⟨w, hw⟩
      rw [hc] at h2
      exact Nat.succ_le_of_lt (lt_of_le_of_lt (h1.trans h2) hcase)
    have hecc : ∀ x, ∃ w, r ≤ H.dist x w := exists_radius_toNat_le_dist hH
    have hcv : r ≤ H.dist c v := by
      obtain ⟨w, hw⟩ := hecc c
      by_cases hwv : w = v
      · exact hwv ▸ hw
      · have := hother w hwv
        omega
    exact two_mul_le_path_add_one_of_center hH (by omega) hecc hcv hother

/-- **Erdős–Saks–Sós (proof by F. Chung).** Every connected graph has an induced path on at
least `2 rad G - 1` vertices. -/
theorem two_mul_radius_le_path_add_one {G : SimpleGraph α} (hG : G.Connected) :
    2 * G.radius.toNat ≤ path G + 1 :=
  two_mul_radius_le_path_add_one_aux _ G rfl hG

/-! ## Part 6: edge-weight reformulation, discharging, vertex deletion -/

section EdgeForm

variable {G : SimpleGraph α} [DecidableRel G.Adj]

/-- **Edge-weight reformulation** of the C4-free case: with `w(e) = 2 - [e in a triangle]`,
`∑_e w(e) + n·rad ≤ n·path` implies `rad + lavg ≤ path`. -/
theorem rad_add_l_le_path_of_edge_sum [Nonempty α] (hC4 : ¬ HasC4 G)
    (h : 2 * G.edgeFinset.card + Fintype.card α * G.radius.toNat ≤
      (triangleEdges G).card + Fintype.card α * path G) :
    (G.radius.toNat : ℝ) + l G ≤ path G := by
  apply rad_add_l_le_path_of_sum_le_nat
  have := sum_indepNeighborsCard_add_card_triangleEdges hC4
  omega

/-- Generic **discharging** lemma: if the weight of every edge is distributed among the
vertices and every vertex receives at most `k`, then the total weight is at most `n k`. -/
theorem sum_le_card_mul_of_discharge {E : Finset (Sym2 α)} (w : Sym2 α → ℝ)
    (share : Sym2 α → α → ℝ) (k : ℝ) (hshare : ∀ e ∈ E, ∑ x, share e x = w e)
    (hrecv : ∀ x, ∑ e ∈ E, share e x ≤ k) : ∑ e ∈ E, w e ≤ Fintype.card α * k := by
  calc ∑ e ∈ E, w e = ∑ e ∈ E, ∑ x, share e x := Finset.sum_congr rfl (fun e he => (hshare e he).symm)
    _ = ∑ x, ∑ e ∈ E, share e x := Finset.sum_comm
    _ ≤ ∑ _x : α, k := Finset.sum_le_sum (fun x _ => hrecv x)
    _ = Fintype.card α * k := by simp

end EdgeForm

section Deletion

variable {G : SimpleGraph α}

/-- C4-freeness is inherited by induced subgraphs. -/
theorem not_hasC4_induce (s : Set α) [Fintype s] (hC4 : ¬ HasC4 G) :
    ¬ HasC4 (G.induce s) := by
  rintro ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, h1, h2, h3, h4⟩
  exact hC4 ⟨a, b, c, d, fun h => hab (Subtype.ext h), fun h => hac (Subtype.ext h),
    fun h => had (Subtype.ext h), fun h => hbc (Subtype.ext h), fun h => hbd (Subtype.ext h),
    fun h => hcd (Subtype.ext h), h1, h2, h3, h4⟩

/-- `l(v)` does not increase when passing to an induced subgraph containing `v`. -/
theorem indepNeighborsCard_induce_le (s : Set α) [Fintype s] (v : s) :
    indepNeighborsCard (G.induce s) v ≤ indepNeighborsCard G v := by
  obtain ⟨S, hS, hind, hcard⟩ := exists_indepSet_nbhd_card_eq (G := G.induce s) v
  rw [← hcard, ← Finset.card_map (Function.Embedding.subtype _)]
  apply card_le_indepNeighborsCard
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_map.1 hx
    exact hS y hy
  · intro x hx y hy hxy hadj
    obtain ⟨x', hx', rfl⟩ := Finset.mem_map.1 (Finset.mem_coe.1 hx)
    obtain ⟨y', hy', rfl⟩ := Finset.mem_map.1 (Finset.mem_coe.1 hy)
    exact hind hx' hy' (fun h => hxy (h ▸ rfl)) hadj

/-- Deleting a vertex `x` lowers `l(v)` (for `v ≠ x`) by at most one. -/
theorem indepNeighborsCard_le_induce_compl_add_one {x v : α} (hv : v ≠ x) :
    indepNeighborsCard G v ≤
      indepNeighborsCard (G.induce ({x}ᶜ : Set α)) ⟨v, hv⟩ + 1 := by
  classical
  obtain ⟨S, hS, hind, hcard⟩ := exists_indepSet_nbhd_card_eq (G := G) v
  let T : Finset ({x}ᶜ : Set α) := (S.erase x).subtype (· ∈ ({x}ᶜ : Set α))
  have hT : T.card = (S.erase x).card := by
    rw [Finset.card_subtype, Finset.filter_true_of_mem]
    intro y hy
    exact (Finset.mem_erase.1 hy).1
  have hle := card_le_indepNeighborsCard (G := G.induce ({x}ᶜ : Set α)) (v := ⟨v, hv⟩) (I := T)
    (fun y hy => by
      simp only [T, Finset.mem_subtype] at hy
      exact hS _ (Finset.mem_of_mem_erase hy))
    (fun y hy z hz hyz hadj => by
      simp only [T, Finset.mem_coe, Finset.mem_subtype] at hy hz
      exact hind (Finset.mem_of_mem_erase hy) (Finset.mem_of_mem_erase hz)
        (fun h => hyz (Subtype.ext h)) hadj)
  have := Finset.pred_card_le_card_erase (s := S) (a := x)
  omega

/-- Deleting a vertex `x` not adjacent to `v` does not change `l(v)`. -/
theorem indepNeighborsCard_induce_compl_of_not_adj {x v : α} (hv : v ≠ x)
    (hvx : ¬ G.Adj v x) :
    indepNeighborsCard (G.induce ({x}ᶜ : Set α)) ⟨v, hv⟩ = indepNeighborsCard G v := by
  classical
  refine le_antisymm (indepNeighborsCard_induce_le _ _) ?_
  obtain ⟨S, hS, hind, hcard⟩ := exists_indepSet_nbhd_card_eq (G := G) v
  have hxS : x ∉ S := fun h => hvx (hS x h)
  let T : Finset ({x}ᶜ : Set α) := S.subtype (· ∈ ({x}ᶜ : Set α))
  have hT : T.card = S.card := by
    rw [Finset.card_subtype, Finset.filter_true_of_mem]
    intro y hy hyx
    exact hxS (hyx ▸ hy)
  rw [← hcard, ← hT]
  apply card_le_indepNeighborsCard
  · intro y hy
    simp only [T, Finset.mem_subtype] at hy
    exact hS _ hy
  · intro y hy z hz hyz hadj
    simp only [T, Finset.mem_coe, Finset.mem_subtype] at hy hz
    exact hind hy hz (fun h => hyz (Subtype.ext h)) hadj

/-- `path (G - x) ≤ path G`. -/
theorem path_induce_compl_le (x : α) : path (G.induce ({x}ᶜ : Set α)) ≤ path G :=
  path_induce_le _

/-- Deleting a non-cut vertex lowers the radius by at most one. -/
theorem radius_toNat_le_induce_compl_add_one (hG : G.Connected) {x : α}
    (hx : (G.induce ({x}ᶜ : Set α)).Connected) :
    G.radius.toNat ≤ (G.induce ({x}ᶜ : Set α)).radius.toNat + 1 := by
  have hne' := hx.nonempty
  obtain ⟨c, hc⟩ := (G.induce ({x}ᶜ : Set α)).exists_eccent_eq_radius
  set r' := (G.induce ({x}ᶜ : Set α)).radius.toNat
  have hother : ∀ w, w ≠ x → G.dist c w ≤ r' := by
    intro w hw
    have h1 := dist_le_dist_induce hx c ⟨w, hw⟩
    have h2 := dist_le_eccent_toNat hx c ⟨w, hw⟩
    rw [hc] at h2
    exact h1.trans h2
  have hcx : G.dist c x ≤ r' + 1 := by
    have hcne : (c : α) ≠ x := c.2
    obtain ⟨p, hp⟩ := hG.exists_walk_length_eq_dist (c : α) x
    have hpos : 0 < p.length := by
      rw [hp]; exact hG.pos_dist_of_ne hcne
    have hd := p.dist_getVert_of_length_eq_dist hp (Nat.zero_le (p.length - 1)) (by omega)
    rw [p.getVert_zero] at hd
    have hz : p.getVert (p.length - 1) ≠ x := by
      intro h
      rw [h, hp] at hd
      omega
    have := hother _ hz
    omega
  obtain ⟨w, hw⟩ := exists_dist_eq_eccent_toNat (G := G) (c : α)
  have h1 := radius_toNat_le_eccent_toNat hG (c : α)
  rw [← hw] at h1
  by_cases hwx : w = x
  · subst hwx; omega
  · have := hother w hwx; omega

/-- Sum of `l` under deletion of a vertex `x`:
`∑_v l_G(v) ≤ l_G(x) + deg_G(x) + ∑_{v ≠ x} l_{G - x}(v)`. -/
theorem sum_indepNeighborsCard_le_induce_compl [DecidableRel G.Adj] (x : α) :
    ∑ v, indepNeighborsCard G v ≤ indepNeighborsCard G x + G.degree x +
      ∑ v : ({x}ᶜ : Set α), indepNeighborsCard (G.induce ({x}ᶜ : Set α)) v := by
  have hsplit : ∑ v, indepNeighborsCard G v =
      indepNeighborsCard G x + ∑ v : ({x}ᶜ : Set α), indepNeighborsCard G v := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x)]
    congr 1
    exact Finset.sum_subtype _ (fun v => by simp) _
  have hdeg : ∑ v : ({x}ᶜ : Set α), (if G.Adj v x then 1 else 0) = G.degree x := by
    rw [← Finset.sum_subtype (Finset.univ.erase x) (fun v => by simp)
      (fun v => if G.Adj v x then 1 else 0)]
    rw [Finset.sum_boole, Nat.cast_id, ← card_neighborFinset_eq_degree]
    congr 1
    ext v
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true,
      mem_neighborFinset]
    constructor
    · rintro ⟨-, h⟩; exact h.symm
    · intro h; exact ⟨h.ne', h.symm⟩
  have hterm : ∀ v : ({x}ᶜ : Set α), indepNeighborsCard G v ≤
      indepNeighborsCard (G.induce ({x}ᶜ : Set α)) v + (if G.Adj v x then 1 else 0) := by
    intro v
    by_cases h : G.Adj v x
    · rw [if_pos h]
      exact indepNeighborsCard_le_induce_compl_add_one (G := G) v.2
    · rw [if_neg h, indepNeighborsCard_induce_compl_of_not_adj v.2 h, Nat.add_zero]
  have hsum := Finset.sum_le_sum (fun v (_ : v ∈ Finset.univ) => hterm v)
  rw [Finset.sum_add_distrib, hdeg] at hsum
  omega

end Deletion

end WOWII133
