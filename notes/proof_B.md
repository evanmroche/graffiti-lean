# WOWII Conjecture 133 — theorist B (structural / path-construction approach)

Status: **partial result (deliverable type (c))**. No counterexample was found and none is expected.
Proved rigorously below:

* **Theorem 1.** The conjecture holds for every connected C4-free graph with `lavg(G) <= 3`.
  This covers every known equality / near-equality case (K2, K3, stars, double stars, C5, C6,
  Petersen, theta graphs) and all subcubic graphs.
* **Theorem 2.** The conjecture holds for every connected C4-free graph with `lavg(G) <= rad(G) - 1`
  (via a complete proof of Chung's bound `path >= 2 rad - 1`).
* Hence the only open region is **`lavg > max(3, rad - 1)`** (the "dense" regime), for which
  Section 8 gives the reduction, the surviving candidate lemmas and the obstruction (a
  "factor 2" phenomenon), together with dead ends and their counterexamples.

All lemma statements were checked on the complete database of connected C4-free graphs
n = 3..13 (1,075,387 graphs); code in `search/c133/theoristB/`
(`checks.c` checks exactly the statements of Lemmas 1, 3, 4, 5, 6, 7 and Theorem 1; `stats.c`,
`tuples.c`, `t2.c`, `eccmax.c`, `loc1.c`, `fam.c` are the exploratory testers).

---------------------------------------------------------------------------------------------

## 0. Notation and conventions

G is a finite simple connected graph on n >= 2 vertices, C4-free (no 4-cycle as a subgraph).
`d(x,y)` distance, `ecc(x)` eccentricity, `r = rad(G)`, `diam(G)`. `p = path(G)` = maximum number
of vertices of an induced path. For a vertex v, `l(v) = alpha(G[N(v)])`, `t(v)` = number of triangles
through v, `L = sum_v l(v)`, `lavg = L/n`. Paths are written as vertex sequences (x_1,...,x_k);
"induced path" = the sequence consists of distinct vertices, consecutive ones are adjacent and
non-consecutive ones are non-adjacent. A *geodesic* is a shortest path; every geodesic is an
induced path.

Target (Conjecture 133, C4-free case):  `L <= n (p - r)`, i.e. `p >= r + lavg`.
(The C4 case `p >= r + 1` follows from `p >= diam + 1 >= r + 1`; see BRIEFING.)

## 1. Basic facts for C4-free graphs

**F1.** Two distinct vertices have at most one common neighbour.
*Proof.* Two common neighbours w, w' of x, y give the 4-cycle x w y w'. ∎

**F2.** For every v, G[N(v)] is a matching plus isolated vertices; every edge lies in at most one
triangle; `t(v)` = number of edges of G[N(v)]; `l(v) = deg(v) - t(v)` (one vertex from each
matching edge plus all isolated vertices) and `deg(v)/2 <= l(v) <= deg(v)`.
*Proof.* A vertex u in N(v) with two neighbours u', u'' in N(v) gives the 4-cycle v u' u u''. ∎

**F3.** `L = 2m - 3T` (T = number of triangles), since `sum t(v) = 3T`. Equivalently
`L - 2n = 2(m - n) - 3T =: X(G)` ("excess"); the conjecture says `X(G) <= n (p - r - 2)`.

**F4 (BFS from a vertex).** Fix v and put `L_i = {x : d(v,x) = i}`. Every x in L_2 has exactly one
neighbour in L_1 (at least one by definition, at most one by F1 applied to v and x); we call it
the *parent* `pi(x)`. A *descending path* from v is a path (v, y_1, ..., y_k) with y_i in L_i; it
is a geodesic.

**F5 (two descending paths).** If (v, w_1, ..., w_a) and (v, y_1, ..., y_b) are descending paths
from v with no vertex of one (other than v) equal or adjacent to a vertex of the other, then
(w_a, ..., w_1, v, y_1, ..., y_b) is an induced path with a + b + 1 vertices. (Immediate.)

## 2. Lemma 1 (geodesic + one extra vertex)

**Lemma 1.** If `l(v) >= 2` then `p >= ecc(v) + 2`.

*Proof.* Let e = ecc(v) >= 1, z with d(v,z) = e and (v = y_0, y_1, ..., y_e = z) a geodesic.
By F1, `N(v) ∩ N[y_1] ⊆ {y_1, w}` where w is the common neighbour of v and y_1 (if it exists),
and y_1 ~ w. An independent set I ⊆ N(v) with |I| = l(v) >= 2 meets {y_1, w} in at most one
vertex, so there is u ∈ I with u ≠ y_1, u ≁ y_1. Then u ≁ y_2 (else u y_2 y_1 v is a C4; note
u ≠ y_2 as d(v,y_2) = 2), and u ≁ y_i, u ≠ y_i for i >= 3 (since d(v,u) = 1 < i - 1).
So (u, y_0, ..., y_e) is an induced path on e + 2 vertices. ∎

*Check:* `checks.c`: for every graph and every vertex with l >= 2, p >= ecc + 2 (0 failures, n<=13).

**Corollary 1.** If G is not K2 or K3 then `p >= r + 2`. Hence the conjecture holds whenever
`lavg <= 2` (i.e. X(G) <= 0, e.g. trees, unicyclic graphs, all graphs with 2(m-n) <= 3T).

*Proof.* If every vertex has l(v) <= 1 then every vertex has degree 1, or degree 2 inside a
triangle (F2), so G ∈ {K2, K3}; there p = 2, r = 1, lavg = 1 and equality holds. Otherwise some v
has l(v) >= 2 and p >= ecc(v) + 2 >= r + 2 >= r + lavg. ∎

## 3. Lemma 2 (Chung's bound; Erdős–Saks–Sós 1986, Thm 2.2) — full proof

**Lemma 2.** Every connected graph G (C4-freeness not needed) satisfies `p >= 2 rad(G) - 1`.

*Proof* (reconstructed from the scan, page 64–65, with the gaps filled). Induction on n; n <= 2
is trivial. Let r = rad(G).
(a) If some proper connected induced subgraph H has rad(H) >= r, then by induction
p(G) >= p(H) >= 2 rad(H) - 1 >= 2r - 1 (induced paths of H are induced in G). So assume every
proper connected induced subgraph has radius < r. If r = 1 the claim is trivial; let r >= 2.
(b) Let v_r be a non-cut vertex (e.g. a leaf of a spanning tree). H = G - v_r is connected, so
rad(H) <= r - 1; let v_0 be a centre of H. For w ≠ v_r: d_G(v_0,w) <= d_H(v_0,w) <= r - 1.
Since ecc_G(v_0) >= r, d_G(v_0, v_r) = r. Let (v_0, v_1, ..., v_r) be a shortest path in G.
(c) ecc(v_2) >= r gives w with d(v_2, w) >= r. Then w ≠ v_r (as d(v_2,v_r) = r - 2), so
d(v_0,w) <= r - 1, and d(v_0,w) >= d(v_2,w) - 2 >= r - 2. Let P = (v_0 = p_0, p_1, ..., p_s = w)
be a shortest path, s ∈ {r-2, r-1}.
(d) No p_i (i >= 1) equals or is adjacent to a v_j with j >= 2: otherwise
`d(v_0,w) = d(v_0,p_i) + d(p_i,w) >= (d(v_0,v_j) - 1) + (d(v_j,w) - 1) >= j - 2 + d(v_2,w) - d(v_2,v_j) = d(v_2, w) >= r`,
contradiction (we used d(v_0,v_j) = j, d(v_2,v_j) = j - 2 and the triangle inequality).
(e) Hence Q = (v_r, ..., v_1, v_0, p_1, ..., p_s) is a path on r + 1 + s vertices whose only
possible chords join v_1 to some p_i, i >= 1 (both halves are geodesics; v_0 ~ p_i only for
i = 1). If v_1 ~ p_i then d(v_1,w) <= 1 + s - i, while d(v_1,w) >= d(v_2,w) - 1 >= r - 1.
If s = r - 2 this is impossible, and Q is induced with 2r - 1 vertices. If s = r - 1 it forces
i = 1; if v_1 ≁ p_1, Q is induced with 2r vertices; if v_1 ~ p_1 then
(v_r, ..., v_1, p_1, ..., p_{r-1}) is induced with 2r - 1 vertices. ∎

*Check:* p >= 2r - 1 holds on all 1,075,387 graphs; equality only for C_{2r} and the four
C6-corona-like graphs with r = 4 (`K???GOOGYDOW`, `L????GGCHAgS_p`, `L???GOOGA@oI@w`,
`L????CCA?`cIoW`), all with lavg <= 2.

**Corollary 2 (Theorem 2).** If `lavg <= r - 1` the conjecture holds (p >= 2r - 1 >= r + lavg).

## 4. Lemma 3 (greedy induced paths)

**Lemma 3.** Let H be an induced subgraph of the C4-free graph G with `l_H(x) >= λ >= 2` for all
x ∈ V(H) (l computed in H). Then `p(G) >= λ + 2`.

*Proof.* Build an induced path (x_1, ..., x_k) of H greedily. Suppose k >= 2 and let I be a
maximum independent set of N_H(x_k), |I| >= λ. A vertex y ∈ N_H(x_k) cannot be appended iff it is
equal or adjacent to some x_i, i <= k-1. Such y are: x_{k-1}; the common neighbour w of x_k and
x_{k-1} (at most one, and w ~ x_{k-1}); for i <= k-3, the unique (F1) common neighbour of x_i and
x_k; (for i = k-2 the common neighbour is x_{k-1}). I contains at most one of x_{k-1}, w, so
at most 1 + max(0, k-3) elements of I are blocked. Hence x_k can be extended whenever
λ >= 2 (k <= 3) or λ >= k - 1 (k >= 3). Starting with an edge we reach k = λ + 2. ∎

*Check:* `checks.c` (H = G): p >= min_v l(v) + 2 whenever min l >= 2: 0 failures.

**Corollary 3 (radius-free, "half" bound).** `p >= ⌈lavg/2⌉ + 2` when lavg > 2, i.e.
`lavg <= 2(p - 2)`.
*Proof.* Deleting x from an induced subgraph H lowers `sum_{y∈H} l_H(y) = sum_{e∈E(H)} w_H(e)` by
`c_H(x) = 2 l_H(x) - t_H(x) <= 2 l_H(x)` (F2/F3 in H). Starting from H = G, delete vertices with
l_H(x) < lavg/2 one at a time; each deletion strictly increases `sum l_H - lavg·|H|` (initially 0,
and 0 for the empty graph), so the process stops at a non-empty H with min l_H >= lavg/2.
Apply Lemma 3. ∎
(This is the source of the "factor 2" obstruction discussed in §8.)

## 5. Lemma 4 (radius 2, no induced P5)

**Lemma 4.** If rad(G) = 2 and p <= 4, then `L <= 2n`.

*Proof.* Let c be a centre, A = N(c), B = V \ N[c] (non-empty). Each x ∈ B has a unique parent
π(x) ∈ A (F4); write B_a = {x ∈ B : π(x) = a}.
(i) G[A] has maximum degree <= 1 (F2 at c); let M be its edge set.
(ii) An edge xy inside B is a *sibling edge* if π(x) = π(y), a *cross edge* otherwise; for a cross
edge, π(x) ≁ π(y) (else π(x) x y π(y) is a C4).
(iii) Triangles are exactly: {c,a,a'} with aa' ∈ M; {a,x,y} with xy a sibling edge in B_a (each
sibling edge lies in exactly this one triangle); triangles inside B, which consist of cross
edges only (a vertex adjacent to two vertices of B_a creates a C4 with a; c is adjacent to no
vertex of B; no x ∈ B has two neighbours in A).
Let s = #sibling edges, k = #cross edges, T_B = #triangles inside B. Then
m = |A| + |M| + |B| + s + k, T = |M| + s + T_B and, by F3,
`L = 2(n - 1) - |M| - s + 2k - 3 T_B`.
If k = 0 then L <= 2(n-1). Let k >= 1, xy a cross edge, a = π(x), a' = π(y), a ≁ a'.
(iv) A = {a, a'}: for a'' ∈ A \ {a,a'} with a'' ≁ a, the path (a'', c, a, x, y) is an induced P5
(check: a''≁x, a''≁y as their parents are a, a'; c≁x,y; a≁y; a''≁a), contradicting p <= 4;
so a'' ~ a and symmetrically (path (a'',c,a',y,x)) a'' ~ a', contradicting (i).
(v) B_a ⊆ N[x]: for x' ∈ B_a \ N[x], (x', a, x, y, a') is an induced P5 (y has at most one
neighbour in B_a, namely x, by F1 applied to a and y). Likewise B_{a'} ⊆ N[y]. So
B ⊆ {x, x̄, y, ȳ} (x̄, ȳ the possible sibling partners).
(vi) x ~ ȳ would give the C4 a' y x ȳ; x̄ ~ y likewise; x̄ ~ ȳ gives the C4 x y ȳ x̄. So k = 1
and L <= 2(n-1) + 2 = 2n. ∎

*Check:* for (r, p) = (2, 4) the maximum of lavg over the database is 2 (attained by C5).

## 6. Lemmas 5–7 (radius 3, no induced P6)

**Lemma 5.** If rad(G) >= 3 and diam(G) >= 4 then `p >= 6`.

*Proof.* Suppose p <= 5. Take v, z with d(v,z) = 4 and a geodesic (v, y_1, y_2, y_3, z); it is an
induced P5, hence not extendable at v or at z.
(a) Every v' ∈ N(v) \ {y_1} is adjacent to some y_i or z; v' ~ y_2 gives the C4 v' y_2 y_1 v;
v' ~ y_3 or v' ~ z contradicts d(v,y_3) = 3, d(v,z) = 4. So v' ~ y_1, i.e. v' is the unique
common neighbour v̄ of v and y_1: **N(v) ⊆ {y_1, v̄}**. Symmetrically N(z) ⊆ {y_3, z̄}.
(b) ecc(y_2) >= rad >= 3 gives x with d(y_2, x) = 3; let (y_2, q_1, q_2, x) be a geodesic.
Let ȳ_1 (resp. ȳ_3) be the common neighbour of y_1, y_2 (resp. y_2, y_3), if any.
The sets {y_1, ȳ_1} and {y_3, ȳ_3} are disjoint (y_1 ≁ y_3; a vertex adjacent to y_1, y_2, y_3
gives a C4 with y_1 y_2 y_3). By the symmetry v ↔ z we may assume q_1 ∉ {y_1, ȳ_1}, i.e.
q_1 ∉ N[y_1] (as q_1 ∈ N(y_2)).
(c) (v, y_1, y_2, q_1, q_2, x) is an induced P6:
distinctness: q_1 ≠ v (v ∉ N(y_2)); q_2 ≠ v (else q_1 ∈ N(v) ∩ N(y_2) = {y_1}); q_2, x ≠ y_1
and x ≠ v by distances from y_2.
non-edges: v–y_2 (distance 2); v–q_1 (q_1 ∈ N(v) ∩ N(y_2) = {y_1} impossible); v–q_2 (by (a)
q_2 would be v̄, and then v̄ q_1 y_2 y_1 is a C4); v–x (x ∈ {y_1, v̄} contradicts d(y_2,x) = 3);
y_1–q_1 (assumption); y_1–q_2 (C4 y_1 q_2 q_1 y_2); y_1–x (distance); y_2–q_2, y_2–x, q_1–x
(geodesic). Contradiction. ∎

*Check:* no graph with rad >= 3, diam >= 4 and p < 6 (0 failures).

**Lemma 6.** If every vertex of G has eccentricity 3 and p <= 5, then `l(v) <= 2` for all v.

*Proof.* Suppose l(v) >= 3; use F4 layers L_0..L_3 from v (L_3 ≠ ∅) and fix an independent
I ⊆ N(v), |I| = 3. For y ∈ L_1, `|I ∩ N[y]| <= 1` (N(v) ∩ N[y] ⊆ {y, ȳ} with y ~ ȳ, F1).
(S2) For every descending path (v, y_1, y_2, y_3) and every w ∈ I \ N[y_1], every child c' of w
(c' ∈ L_2, π(c') = w) is adjacent to y_2 or y_3: otherwise (c', w, v, y_1, y_2, y_3) is an induced
P6 (c' ≠ y_2 and c' ≁ y_1 since π(c') = w ≠ y_1 = π(y_2); c' ≁ v by layers; w ≁ y_1 by
choice; w ≁ y_2 since π(y_2) = y_1; the pairs w–y_3, v–y_2, v–y_3, y_1–y_3 are separated by
layers).
(S3) For every descending path (v, y_1, y_2, y_3): N(y_3) ⊆ {y_2, ȳ_2}, ȳ_2 the common
neighbour of y_2 and y_3. Indeed pick w ≠ w' in I \ N[y_1]; (w, v, y_1, y_2, y_3) and
(w', v, y_1, y_2, y_3) are induced P5's, not extendable at y_3. A vertex t ∈ N(y_3) \ {y_2}
(t ∈ L_2 ∪ L_3) is thus adjacent to one of w, v, y_1, y_2 and to one of w', v, y_1, y_2;
t ≁ v (layers); t ~ y_1 gives the C4 t y_1 y_2 y_3; if t ≁ y_2 then t ~ w and t ~ w', giving the
C4 w v w' t. So t ~ y_2, t = ȳ_2.
(S4) Fix a descending path (v, y_1, y_2, y_3). y_3 is not a leaf: otherwise every path from y_3
leaves through y_2, and a vertex u with d(y_2, u) = ecc(y_2) = 3 has d(y_3,u) = 4 > 3. So
N(y_3) = {y_2, ȳ_2} with y_2 ~ ȳ_2, and ȳ_2 ∈ L_2 ∪ L_3. If ȳ_2 ∈ L_3, (S3) applied to the
descending path (v, y_1, y_2, ȳ_2) gives N(ȳ_2) ⊆ {y_2, y_3}, so y_2 separates {y_3, ȳ_2} from the
rest and again d(y_3, u) = 4 for u with d(y_2,u) = 3, impossible. Hence ȳ_2 ∈ L_2; put
y_1' = π(ȳ_2). Then y_1' ≠ y_1 (else y_1 y_2 y_3 ȳ_2 is a C4), and (v, y_1', ȳ_2, y_3) is a
descending path.
(S5) Choose w ∈ I \ (N[y_1] ∪ N[y_1']) (possible: |I| = 3, each of the two sets meets I in <= 1
vertex). By (S2) for both descending paths, each child c' of w is adjacent to (y_2 or y_3) and to
(ȳ_2 or y_3). c' ~ y_3 would mean c' ∈ {y_2, ȳ_2}, impossible since their parents are y_1, y_1' ≠ w.
So c' ~ y_2 and c' ~ ȳ_2, hence c' is a common neighbour of the adjacent vertices y_2, ȳ_2 other
than y_3 — impossible by F1/F2. So w has no child: N(w) ⊆ {v} ∪ L_1.
(S6) d(w, y_3) <= ecc(w) = 3, and d(w,y_3) ≠ 2 (the neighbours y_2, ȳ_2 of y_3 have parents y_1,
y_1' ≠ w). A path (w, s_1, s_2, y_3) has s_2 ∈ N(y_3) = {y_2, ȳ_2} and s_1 ∈ N(w) ⊆ {v} ∪ L_1, so
s_1 = π(s_2) ∈ {y_1, y_1'}, contradicting w ∉ N(y_1) ∪ N(y_1'). ∎

*Check:* graphs with rad = diam = 3 and p <= 5: only C6 (l ≡ 2); 0 failures.

**Lemma 7.** If rad(G) = 3 and p <= 5 then `L <= 2n` (in fact G = C6 by the data).
*Proof.* Lemma 5 gives diam = 3, so every vertex has eccentricity 3; Lemma 6 gives l <= 2. ∎

## 7. Theorem 1: the conjecture holds whenever lavg <= 3

*Proof.* If lavg <= 2: Corollary 1. Let 2 < lavg <= 3; we show p >= r + 3.
* r = 1 is impossible: a dominating vertex c makes G - c a matching plus isolated vertices
  (F2), so l(x) = 1 for x ≠ c and l(c) <= n - 1, giving L <= 2n - 2.
* r = 2: if p <= 4 then L <= 2n by Lemma 4, contradicting lavg > 2; so p >= 5 = r + 3.
* r = 3: if p <= 5 then L <= 2n by Lemma 7; so p >= 6 = r + 3.
* r >= 4: p >= 2r - 1 >= r + 3 by Lemma 2. ∎

Together with Corollary 2: **the conjecture holds whenever lavg <= max(3, rad - 1).**

Formalization notes. Everything above uses only: BFS layers, F1 (C4-free ⇒ <= 1 common
neighbour), the identity l(v) = deg(v) - t(v), geodesics are induced, and finite case checks on
explicitly listed small vertex sets. Lemma 2 is a strong induction on |V| over connected induced
subgraphs. Lemma 4 is a double-counting identity plus three explicit P5's. Lemmas 5–6 exhibit
explicit P5/P6's and C4's. No probabilistic or asymptotic arguments.

---------------------------------------------------------------------------------------------

## 8. The open region lavg > max(3, r − 1): reduction, candidate lemmas, obstruction

### 8.1 Level reformulation
Write q = p. The conjecture is equivalent to the family
 **S(r, q):  rad(G) = r and path(G) = q  ⇒  L <= n (q − r)**,  over q >= 2r − 1 (Lemma 2).
Proved here: S(1, q) for all q (r = 1 forces L <= 2n − 2), S(2, 4) (Lemma 4), S(3, 5) (Lemma 7),
and S(r, q) whenever its conclusion is implied by Theorems 1–2. Maximum of lavg per (r, q) over
the database (n <= 13):

| r \ q | 2r−1 | 2r | 2r+1 | 2r+2 |
|---|---|---|---|---|
| 2 | – (p=3 impossible) | 2.000 (C5) | 3.000 (Petersen) | 2.909 |
| 3 | 2.000 (C6) | 2.600 (θ_k → 3) | 3.000 | 3.077 |
| 4 | 2.000 (C8, C6∘K1) | 2.769 | 2.615 | 2.615 |

So the near-Chung levels q ∈ {2r−1, 2r} have room except S(2,4), S(3,5) (proved) and the theta
family at S(3,6).

### 8.2 Candidate lemmas that SURVIVED exhaustive testing (n <= 13, 0 failures)
* **(CE) "Chung + excess":** rad r >= 3 and X(G) > 0 ⇒ p >= 2r. (Equality structures C_{2r},
  C_{2r−2}∘K1 have X = 0.) CE + Lemma 2 + Corollary 1 ⇒ the conjecture for all lavg <= r
  (if r−1 < lavg <= r then lavg > 2, so p >= 2r >= r + lavg). Lemma 7 is CE for r = 3.
  A natural first step, also surviving the tests: rad r >= 3 and diam >= 2r − 2 ⇒ p >= 2r
  (Lemma 5 is the case r = 3).
* **(E)** p >= 2r + lavg − 3 (tight at every C_{2r}); for r >= 3 it implies the conjecture.
* **(D)** p >= r + 2·lavg − 3 (tight at Petersen); implies the conjecture when lavg >= 3.
* **(A)** (lead's) 2L <= n(p+1). (A) + Lemma 2 give, by averaging the two bounds,
  **p >= r + lavg − 1** ("conjecture minus one").
* **(T2c)** For some centre c there are two non-touching descending paths from c (F5) with
  1 + |W| + |Y| >= r + lavg (holds for all n <= 13!). It cannot hold in general in the dense
  regime: descending paths from a centre have length <= r, so it would force lavg <= r + 1
  (it must fail e.g. for polarity graphs, r = 2, lavg ≈ √n). It is the right certificate in the
  sparse regime lavg <= r + 1.
* **(W) radius-free weak form:** L <= n (p − 1) for every C4-free graph (disconnected allowed);
  a consequence of the conjecture (r >= 1), asymptotically tight at stars.

### 8.3 Why the dense regime is hard (the factor-2 obstruction)
Every path-construction we could prove is "greedy-like": appending a vertex to an induced path of
k vertices costs <= k − 2 blocked independent neighbours (Lemma 3), so it needs *minimum* local
independence ≈ length. The conjecture involves the *average*. Passing from average to minimum by
peeling (Cor. 3) loses a factor 2 (min l_H >= lavg/2). Moreover:
* Degeneracy-type induction cannot work for (A), (W) or the conjecture: in the Petersen graph
  (tight for (A), (D) and the conjecture) every vertex has removal cost 2deg − 3t = 6 > p − r = 3,
  and it is vertex-transitive. Any proof must be exact on Petersen, C5, C6, K2, K3.
* Vertex-deletion induction (Chung style) breaks because deleting a cheap non-cut vertex v can
  lower the radius; we proved that in a minimal counterexample every non-cut vertex v with
  2deg(v) − 3t(v) <= p − r (in particular every leaf) is the *unique* vertex at distance r from
  some centre c_v, and G − v has the same path number — but the radius drop costs n − 1 in the
  bound, which cannot be recovered.
* For rad 2 the conjecture reduces (via the identity in Lemma 4) to
  `2k − 3T_B <= n(p − 4) + 2 + s + |M|` for the cross-edge graph inside B = L_2(c); i.e. to a
  coloured version of (W) inside the second neighbourhood (classes = parent classes, each vertex
  has <= 1 neighbour in every other class). For Petersen the cross-edge graph is C6 and the
  inequality is tight.

### 8.4 Dead ends (each refuted by a database graph; graph6 given)
* Per-vertex bound p >= ecc(v) + l(v): false (star centre).
* Orient each edge (weight 2 − [triangle]) to its lower-degree endpoint, split ties; claim load
  <= p − r: false for the caterpillar a–b–c with two leaves at a and two at c (n=7, p−r=3, load
  of b is 4).
* p >= ecc(v*) + lavg for a vertex v* of maximum l (or max degree): false, `I??G`@Fm?`,
  `K???GOOGAFv_` (theta θ_4 with a pendant at each hub).
* p >= diam + lavg − 1: false, `K???GOOGAFv_` (diam 5, p 6, lavg 7/3).
* p >= 2r + 2·lavg − 5: false, `LW???SKCgiGoe?` (r=4, p=8, lavg=36/13).
* Local lemma "deg(v) >= 3 and ecc(v) >= 3 ⇒ p >= ecc(v) + 3": false (`E@po`, a spider);
  same with l(v) >= 3 (`E?NO`).
* Replacing rad by the hereditary radius max{rad(H): H connected induced}: false (Petersen has an
  induced C6, hereditary radius 3, and 30 > 10·(5 − 3)).
* p >= 2r for all C4-free graphs: false only for C_{2r} and the four r=4 graphs listed in §3.

### 8.5 Further partial findings (not needed for Theorems 1–2)
* **Minimal counterexample structure (proved).** If G is a counterexample with n minimal and v is
  a non-cut vertex with c(v) := 2deg(v) − 3t(v) <= p − r (the drop of L when v is deleted; e.g.
  every leaf), then rad(G − v) = r − 1, v is the unique vertex at distance r from some centre
  c_v of G, and p(G − v) = p(G). (If rad(G−v) >= r, or p(G−v) <= p − 1, minimality gives
  L(G) = L(G−v) + c(v) <= (n−1)(p−r) + c(v) <= n(p−r).) The map v ↦ c_v is injective.
* **Rotation for induced paths (lead's suggestion; trivial to verify).** If Q = (x_1,…,x_p) is an
  induced path and y ∉ Q has N(y) ∩ Q = {x_1, x_i} with i >= 4, then
  (x_{i−2},…,x_1,y,x_i,…,x_p) is an induced path on p vertices with new end x_{i−2}. Candidate
  "Dirac" lemma: min_v l(v) >= λ >= 2 ⇒ p >= 2λ − 1 (tight at Petersen; 0 failures, but the
  database has only 8 graphs with min l >= 3, so this is weak evidence).
* **Loss accounting for "core + min-degree" proofs.** In a minimal counterexample, peel all
  vertices with c(v) <= k := p − r (ignoring the radius issue). The core H has
  sum l_H > k|H| and min c_H >= k + 1, hence only min l_H >= (k+1)/2. Even the strongest
  plausible min-version, p >= r + 2·min l − 3 (the min-form of (D), tight at Petersen), then yields
  only p >= p − 2. Regular cores (min l ≈ avg l > k) do give a contradiction; the obstruction is
  exactly the *irregular* cores (hubs of large l joined through vertices of l ≈ k/2, as in theta
  graphs), which are handled instead by two-descending-path arguments (F5, T2c). A proof will
  have to combine the two mechanisms (presumably by discharging).
* **Generalised Lemma 5 (rad r, diam >= 2r−2 ⇒ p >= 2r), partial analysis.** With a geodesic
  y_0…y_{2r−2}, middle m = r−1 and a geodesic q_0 = y_m,…,q_r = x branching to a vertex at
  distance r, the left/right candidate paths have 2r vertices. A left conflict q_i ≃ y_j
  (equal/adjacent, j < m) forces i ∈ [a−1, a+1], a = m − j; a right conflict at offset b forces
  i' ∈ [b−1, b+1]; simultaneous conflicts force a + b <= 2 + |i − i'|, so min(a,b) <= 2. For r = 3
  the remaining offset-2 conflicts sit at the endpoints, whose neighbourhoods are tiny (that is
  Lemma 5); for r >= 4 the offset-2 conflicts at interior y_{m∓2} remain to be excluded.
* **Searches.** Random radius-2 C4-free graphs built from a centre (`r2search.c`, n <= 26) and
  structured dense families (`fam.c`: incidence graphs of PG(2,2), PG(2,3); generalised Petersen
  graphs; thetas; Petersen corona/subdivision) — minimum slack p − r − lavg is 0 (Petersen) and
  dense graphs have large slack (e.g. Inc PG(2,3): n=26, lavg=4, p−r=8). No counterexample.

### 8.6 What would finish the proof
1. Prove (CE) for all r (sparse regime lavg <= r) — template: Lemmas 5–6 (generalised Lemma 5
   for diam >= 2r−2, then a Lemma-6-type analysis for diam < 2r−2; note that for r >= 4 central
   vertices with l = 3 do occur in Chung-extremal graphs, e.g. C6∘K1, so a counting/charging step
   is unavoidable there).
2. Prove the dense regime lavg > max(3, r): e.g. via (D), or (A) plus a +1 improvement when
   |lavg − r| < 1. Any proof must beat the factor-2 loss of §8.3 (average versus minimum of l);
   (W) is the cleanest test case, and for rad 2 the problem is a coloured form of (W) inside
   L_2(c).
