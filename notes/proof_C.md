# WOWII Conjecture 133 — theorist C (dense regime)

Status: **partial result.** No counterexample; the dense regime is **not** fully proved.

What is new here (all statements checked on the complete database of connected C4-free graphs with
3..13 vertices, 1,075,387 graphs, plus larger structured/random graphs; code in
`search/c133/theoristC/`, index in Appendix A):

1. **Theorem C1 (rad 2, no induced P6).** If G is connected, C4-free, `rad(G) = 2` and `p <= 5`,
   then `L <= 3n`, with equality only for the Petersen graph. (Full proof, §3.)
   * **Corollary C2 (Q5).** *Every* C4-free graph (any radius, connected or not) with `p <= 5`
     has `L <= 3n`.
   * **Corollary C3.** The conjecture holds for every graph of radius 2 with `lavg <= 4`.
     Together with proof_B: the conjecture holds for all G with `lavg <= 4`, except possibly
     `r = 3` (needs S(3,6), §6) and `r = 4` (needs CE at r = 4, the sparse team's lemma).
2. **Level structure of the dense regime (§2, rigorous, elementary).** The conjecture is
   equivalent to the family `S(r,q)`: "rad r and p <= q ⇒ L <= (q-r) n". A counterexample
   with `lavg > max(3, r)` violates some S(r,q) with `q - r >= 3` and `q >= 2r - 1`; the levels
   `q = 2r - 1` are CE (sparse team), the others (`q - r >= max(3, r)`) are the dense levels.
3. **A radius-free, hereditary sufficient condition (§4).**
   **(A♭)** `lavg <= max(3, ⌈p/2⌉)` for every C4-free graph.
   (A♭) + proof_B + CE ⇒ the full conjecture. (A♭) differs from the lead's (A)
   `lavg <= (p+1)/2` only for even p (it asks for p/2 there). Because (A♭) is about
   `p <= q`, it is closed under deleting vertices, so a minimal counterexample is a **core**:
   every vertex has removal cost `2l(v) - t(v) > max(3, ⌈p/2⌉)` (Lemma C6). Checked:
   0 failures on all 1,075,387 graphs; tight only at Petersen (p = 5) and asymptotically at the
   theta graphs (p = 6).
4. **Why the induction must keep the radius (§5, Prop. C8).** The closed-neighbourhood
   peeling of proof_A (Lemma A2/A3) is exact on the Petersen graph for the conjecture, but the
   same peeling provably cannot prove any radius-free bound `L <= n·f(p)` with `f(5) < 4.5`
   (W, W2, A, A♭) — the Petersen graph minus a closed neighbourhood is a C6 with the same path
   number. So radius-free statements need the vertex-peeling/core route of item 3, and
   radius-dependent ones the N[c] route.
5. **Radius 2, all levels: reduction to "closed" components (§5, Lemma C9, rigorous).**
   For rad 2, p >= 6 and a centre c, every component H of G − N[c] that has a longest induced
   path with a *private* endpoint satisfies `k(H) <= p - 4` (k = path − rad), i.e. it is harmless
   for the inductive inequality. What remains for radius 2 is a quantitative bound on the
   "closed" components (precise statement and data in §5).
6. **Data on the dense regime (§7).** Only 25 graphs with n <= 13 lie in the dense regime
   (`lavg > max(3, r-1)`), minimum slack `p - r - lavg = 1.92`. Larger dense graphs have huge
   slack: polarity graph ER_5 (n=31, lavg 3.87, r=2) has p = 15; the odd graph O_4 = K(7,3)
   (n=35, 4-regular, r=3) has p = 20; random maximal C4-free graphs (n = 19..22, lavg ≈ 3.1–3.3)
   have p = 12..14. The difficulty is purely one of proof technique (average versus minimum).

### Status table (what is PROVED vs CONJECTURAL)

PROVED (complete, elementary proofs in this file; each also checked on all graphs n <= 13):
* Prop. C0 (level reformulation), Theorem C1 + Lemmas C1.1–C1.3 (rad 2, p <= 5 ⇒ L <= 3n,
  equality only Petersen), Cor. C2 (Q5: any C4-free graph with p <= 5 has L <= 3n),
  **Cor. C3: the conjecture holds for every graph with rad 2 and lavg <= 4 — COMPLETE.**
  Lemma list for C3: proof_B F1–F5, Lemma 4 (S(2,4)), Cor. 1 / Theorem 1 (lavg <= 3);
  this file: facts (X1)–(X4), Lemmas C1.1, C1.2, C1.3 and the case analysis of Theorem C1.
* Lemma C6 (core reduction for hereditary statements Q(q,f)); Prop. C5 (implications only:
  (A♭) + proof_B + CE ⇒ conjecture; Q(6,3) & Q(q,q−3) for q >= 7 ⇒ radius <= 3);
  Prop. C8 (closed-neighbourhood induction cannot prove radius-free bounds); Lemma C9 and
  Cor. C10 (radius-2 reduction to closed components, assuming the conjecture for smaller
  graphs); the 3-arm lemma; Lemma C11 (structure of a minimal counterexample to Q(6,3)).

NOT PROVED (conjectural; supported by data only):
* (A♭) `lavg <= max(3, ⌈p/2⌉)` — open, no complete proof.
* CE — not addressed here (sparse team).
* S(3,6) / Q(6,3) and Conjecture C12 — open.
* The closed-component bound needed in Cor. C10 (radius 2, lavg > 4) — open.
* Hence the dense regime is open except for radius 2 with lavg <= 4 (and the levels already
  covered by proof_B).

Notation follows proof_B §0–1 (F1–F5) and proof_A (Lemma A2). In particular `p = path(G)`,
`r = rad(G)`, `k = k(G) = p - r`, `l(v) = deg(v) - t(v)`, `L = sum_v l(v) = sum_e w(e)`,
`w(e) = 2 - [e in a triangle]`, and `c(v) := L(G) - L(G - v) = 2 l(v) - t(v)` (removal cost).

---------------------------------------------------------------------------------------------

## 1. Setting and what is already known

From proof_B: the conjecture holds when `lavg <= max(3, r - 1)` (Theorems 1, 2), via
S(2,4) (Lemma 4), S(3,5) (Lemma 7), Chung's bound `p >= 2r - 1` (Lemma 2) and Lemma 1
(`l(v) >= 2 ⇒ p >= ecc(v) + 2`). From proof_A: the neighbourhood identity (Lemma A2): for any
vertex c, with `A = N(c)`, `B = V \ N[c]`, `D_2 = B ∩ N(A)`, `μ_A` = #edges inside A,
`μ_C` = #sibling edges (edges of G[B] whose ends have a common neighbour in A),

    L(G) = 2|A| + 2|D_2| − μ_A − 3μ_C + L(G[B]).                                   (A2)

For r = 2 and c a centre this is B's identity `L = 2(n-1) - |M| - s + L_X` (Lemma 4 of B),
where X is the *cross graph* (edges of G[B] between different parent classes), s = μ_C,
|M| = μ_A, and `L_X = 2k - 3T_B = sum_{y in B} l_X(y)` (X is C4-free).

## 2. The level structure of the dense regime (rigorous)

**Proposition C0.** Let S(r, q) denote: "every connected C4-free G with rad(G) = r and
path(G) <= q satisfies L <= (q - r) n". The conjecture (C4-free case) is equivalent to
"S(r, q) for all r >= 1, q >= r". Moreover:
(a) S(r, q) is vacuous for q < 2r - 1 (Chung, B Lemma 2);
(b) S(1, q) holds (B: r = 1 gives L <= 2n - 2 and p >= 3 unless G in {K2, K3});
(c) S(r, q) with q - r <= 2 holds (B, Theorem 1);
(d) the levels q = 2r - 1 (rad r, lavg > r - 1 ⇒ p >= 2r) are covered by CE;
(e) if lavg(G) > max(3, r) and G violates the conjecture, then G violates S(r, p(G)) with
    p − r >= 3 and p − r >= r − 1; if p − r = r − 1 this is a CE level, otherwise
    p − r >= max(3, r) ("dense level").

*Proof.* p and r are integers, so `p >= r + lavg` ⇔ `p >= r + ⌈lavg⌉` ⇔ (for every integer
k >= 0: `lavg > k ⇒ p >= r + k + 1`) ⇔ (for every k: `p <= r + k ⇒ L <= k n`). (a)–(c) are
quoted. (d): q = 2r − 1, k = r − 1. (e): a violation means p − r < lavg, i.e. S(r, p) fails;
p − r >= 3 because lavg > 2 forces p >= r + 3 (B, proof of Theorem 1), and p − r >= r − 1 by
Chung. ∎

So the dense regime proper consists of the statements S(r, r + k) with `k >= max(3, r)`:
level k = 3: S(2,5), S(3,6); level 4: S(2,6), S(3,7), S(4,8); level 5: S(2,7), S(3,8), S(4,9),
S(5,10); and so on. The **band** levels are S(k, 2k) (r = k), tight-ish at the theta graphs
for k = 3. (S(4,7) is a CE level, needed for lavg in (3,4] at r = 4.)

## 3. Theorem C1: rad 2 and p <= 5 imply L <= 3n

**Theorem C1.** Let G be connected and C4-free with rad(G) = 2 and p <= 5. Then L <= 3n, with
equality only if G is the Petersen graph.

Fix a centre c (ecc(c) = 2). A = N(c), B = V \ N[c] ≠ ∅. Each y ∈ B has a unique neighbour
π(y) ∈ A (F4); B_a = {y ∈ B : π(y) = a}. G[A] is a matching M (F2 at c). Edges inside B are
*sibling* edges (same parent; each y has at most one sibling, F2 at π(y)) or *cross* edges
(different parents). X = cross-edge graph on B. Basic facts (all from F1):

* (X1) every y ∈ B has at most one neighbour in each class B_a (two would form a C4 with a);
* (X2) if xy is a cross edge with x ∈ B_a, y ∈ B_b then a ≁ b (else a x y b is a C4);
* (X3) |A| >= 2: if A = {a} then every vertex is within distance 1 of a, so rad(G) = 1;
* (X4) identity (B, Lemma 4): `L = 2(n − 1) − |M| − s + L_X`, `L_X = sum_{y∈B} l_X(y)`,
  where s is the number of sibling edges and `l_X(y) = d_X(y) − t_X(y)`.

So it suffices to show `L_X <= |B| + |A| + 3 + |M| + s` (since n = 1 + |A| + |B|), and in all
cases below we in fact get `L_X <= |B| + 3`, except for Petersen.

**Lemma C1.1 (the P6 obstruction).** Let xy be a cross edge, x ∈ B_a, y ∈ B_b, and let
e ∈ A \ {a, b} with e ≁ a. Then (i) y has no sibling; (ii) every X-neighbour z ≠ x of y lies in
B_e or is adjacent to x.

*Proof.* (e, c, a, x, y) is an induced path: e ≁ a by assumption; e ≁ x, e ≁ y because the only
neighbours of x, y in A are a, b ≠ e; c ≁ x, y (they are in B); a ≁ y (π(y) = b ≠ a). Since
p <= 5, no z ∈ N(y) \ {x} is non-adjacent to all of e, c, a, x (and different from them).
(i) A sibling ȳ of y is not adjacent to e, c, a (its only A-neighbour is b) and not adjacent to
x (else x y b ȳ is a C4). (ii) An X-neighbour z ∈ B_f, f ≠ b, of y is not adjacent to c; it is
not in B_a (y has only one neighbour in B_a, (X1)); so z must be adjacent to e (f = e) or to x. ∎

**Lemma C1.2 (|A| >= 4).** If |A| >= 4 then l_X(y) <= 1 for every y ∈ B.

*Proof.* Suppose y ∈ B_b has non-adjacent X-neighbours x ∈ B_a, z ∈ B_{a'} (a, a', b distinct by
(X1)). By (X2) a ≁ b. Apply Lemma C1.1(ii) to the edge xy: every e ∈ A \ ({a, b} ∪ N(a)) has
z ∈ B_e, so A \ ({a, b} ∪ N(a)) ⊆ {a'}. Symmetrically (edge zy), A \ ({a', b} ∪ N(a')) ⊆ {a}.
As |A| >= 4 there is e ∈ A \ {a, a', b}; then e ∈ N(a) ∩ N(a'), so e has two neighbours in A,
contradicting that G[A] is a matching. ∎

Hence for |A| >= 4: `L_X <= #{y : d_X(y) >= 1} <= |B|` and `L <= 2(n-1) + |B| < 3n`.

**Case |A| = 2.** A = {a1, a2}. If a1 ~ a2 there are no cross edges (X2), so L_X = 0.
Otherwise X lies between B_1 and B_2 and has maximum degree 1 (X1), so L_X = 2|E(X)| <= |B|.

**Case |A| = 3, M = {a1 a2}.** By (X2) every cross edge joins B_3 to B_1 ∪ B_2; vertices of
B_1 ∪ B_2 have X-degree <= 1, vertices of B_3 X-degree <= 2 (X1), and X is bipartite, so
`L_X = 2|E(X)| <= |B| + |Y_2|`, Y_2 = {y ∈ B_3 : d_X(y) = 2}. We show |Y_2| <= 1.
Let y ∈ Y_2 with neighbours x ∈ B_1, z ∈ B_2 (x ≁ z, since a1 ~ a2 forbids B_1–B_2 edges).
* (c, a1, x, y, z) is an induced P5; a sibling z̄ of z is non-adjacent to c, a1, x (X2) and y (X1),
  so z has no sibling; symmetrically (c, a2, z, y, x) shows x has no sibling.
* Let y' ∈ Y_2 \ {y} with neighbours x' ∈ B_1, z' ∈ B_2 (x' ≠ x, z' ≠ z by (X1)). If y ~ y',
  then (x, y, y', z', a2, c) is an induced P6 (each non-adjacency follows from (X1), (X2) and
  the parents), a contradiction. So y ≁ y', and (x, y, z, a2, z', y', x') is an induced P7
  (siblings are excluded by the previous bullet), a contradiction.
So L_X <= |B| + 1.

**Case |A| = 3, M = ∅ (A independent).** Now every class is joined to the other two, X has
maximum degree <= 2 (X1), and along any X-path the classes of three consecutive vertices are
distinct. Hence X-cycles have length divisible by 3.

**Lemma C1.3.** Let (u, v, w) be an X-path with classes i, j, k (distinct). Then
B_i ⊆ {u, w⁺}, where w⁺ is the X-neighbour of w in class i (if any), and w has no sibling.

*Proof.* (a_i, c, a_j, v, w) is an induced P5 (A independent; v ∈ B_j, w ∈ B_k). A vertex
t ∈ B_i \ {u, w⁺} is non-adjacent to c, a_j, to v (v's neighbour in B_i is u, (X1)) and to w
(w's neighbour in B_i is w⁺), so it would extend the path to a P6. A sibling of w is
non-adjacent to a_i, c, a_j and to v (X1), so it would also extend it. ∎

* An X-path with 6 vertices, or an X-cycle of length >= 9, contains an induced P6 of G: the only
  possible chords are sibling edges between vertices of the same class, which lie at X-distance 3
  and would close a C4. So X-components are isolated vertices, paths with <= 5 vertices,
  triangles and hexagons.
* **Hexagon ⇒ Petersen.** If (y1,…,y6) is an X-hexagon (classes 1,2,3,1,2,3), Lemma C1.3 for
  (y1,y2,y3) and (y4,y5,y6) gives B_1 = {y1, y4}; likewise B_2 = {y2, y5}, B_3 = {y3, y6}, and
  there are no siblings (y_i ~ y_{i+3} would be a C4). G is then cubic with 10 vertices,
  triangle-free (A independent) and C4-free, i.e. the Petersen graph; L = 30 = 3n.
* **No hexagon.** Write `L_X - |B| = sum over X-components C of ex(C)`, with ex = −1 for an
  isolated vertex, ex(P_t) = t − 2, ex(triangle) = 0. If some component C has >= 3 vertices,
  apply Lemma C1.3 to its 3-vertex subpaths: if |C| = 3 (a P3 or a triangle u v w with classes
  i, j, k) then B_i = {u}, B_k = {w}, so every other vertex lies in B_j and is X-isolated, and
  `sum ex <= 1`; if C is a P4 or P5 then using subpaths with each class in the middle we get
  B = V(C), and `sum ex = ex(C) <= 3`. Otherwise all components have <= 2 vertices and
  `sum ex <= 0`. Hence L_X <= |B| + 3.

In every case except Petersen, `L <= 2(n − 1) − |M| − s + |B| + 3 <= 2n − 2 + (n − 3) + 3 < 3n`
(|B| = n − 1 − |A| <= n − 3). ∎

*Computational check (`s25.c`, all 5,201 graphs with rad 2 and p <= 5, n <= 13, every centre):*
Lemma C1.2 (and "no sibling" for vertices with a cross edge when |A| >= 4), the bound
|Y_2| <= 1, the bound sum ex <= 3 (non-Petersen, A independent), and L <= 3n: 0 failures;
equality only for `I?LRCecq?` (Petersen).

**Corollary C2 (Q5).** Every C4-free graph G (not necessarily connected) with p <= 5 has
L <= 3n. *Proof.* Componentwise: r = 1 gives L <= 2n − 2 (B); r = 2 is Theorem C1; r = 3 is
B's Lemma 7 (L <= 2n); r >= 4 would give p >= 2r − 1 >= 7. ∎

**Corollary C3.** The conjecture holds for rad(G) = 2 and lavg <= 4; and for all G with
lavg <= 4 unless r ∈ {3, 4}. *Proof.* If 3 < lavg <= 4 and r = 2, then p <= 4 is excluded by
B's Lemma 4 and p = 5 by Theorem C1, so p >= 6 >= 2 + lavg. r = 1 cannot have lavg > 2;
r >= 5 gives p >= 2r − 1 >= r + 4. (r = 3 needs S(3,6), r = 4 needs CE(4) = S(4,7).) ∎

## 4. A radius-free hereditary sufficient condition and the core reduction

For an integer q and a real f let **Q(q, f)** be: "every C4-free graph (connected or not) with
p <= q has L <= f n". Q is *hereditary*: an induced subgraph of a graph with p <= q has p <= q.

**Lemma C6 (core reduction).** If Q(q, f) fails, a smallest counterexample G is connected and
every vertex has removal cost `c(v) = 2 l(v) − t(v) > f` ("f-core"). In an f-core,
`l(v) > f/2` for all v.

*Proof.* Disconnected: some component is a smaller counterexample. If c(v) <= f, then G − v has
p <= q and fewer vertices, so L(G) = L(G − v) + c(v) <= f(n − 1) + f. (`c(v) = 2l(v) − t(v)` is
the decrease of `sum_e w(e)` when v is deleted: proof_B Cor. 3 / proof_A.) `t(v) <= l(v)`. ∎

**Proposition C5.** (a) (A♭) `lavg <= max(3, ⌈p/2⌉)` for all C4-free graphs, together with
proof_B and CE (lavg <= r ⇒ conjecture), implies the conjecture.
(b) Q(6, 3) together with Q(q, q − 3) for all q >= 7 implies the conjecture for all graphs of
radius <= 3; Q(q, q − 2) for all q >= 6 implies it for radius 2.
(c) (A) `2L <= n(p + 1)` implies Q(q, q − 2) and Q(q, q − 3) for q >= 7, and (A♭) for odd p.

*Proof.* (a) Let lavg > max(3, r) and k = ⌈lavg⌉ − 1 >= max(3, r). If p <= r + k then by (A♭)
lavg <= max(3, ⌈(r + k)/2⌉) <= k (as r <= k), contradiction; so p >= r + k + 1 >= r + lavg.
The case lavg <= max(3, r − 1) is proof_B; r − 1 < lavg <= r is CE.
(b) The conjecture for rad r and p = q is S(r, q), which follows from Q(q, q − r). For r = 2:
q = 4 is B's Lemma 4, q = 5 is Q5 (Cor. C2). For r = 3: q = 5 is B's Lemma 7.
(c) (q + 1)/2 <= q − 3 for q >= 7. ∎

*Checks:* (A♭) holds on all 1,075,387 graphs (`aflat.c`), tight only at Petersen.
Maximum lavg by path number over n <= 13 (`fstar.c`): p=4: 2.000, p=5: 3.000 (Petersen),
p=6: 2.909, p=7: 3.077, p=8: 3.231, p=9: 3.077, p=10: 2.923. The theta graphs θ_k (p = 6)
have lavg = 3 − 3/(k+1) → 3, so Q(6, 3) is asymptotically tight. f-cores are rare: among all
graphs with n <= 13 there are exactly 20 connected 3-cores (c(v) >= 4) with p <= 6 (`cores6.c`):
cycles C5–C7, theta-like graphs (hubs joined by threads of degree-2 vertices), Petersen − v and
Petersen; all have L − 3n <= 0, with equality only for Petersen.

Meaning: the dense regime is reduced to an Erdős–Gallai-type statement for induced paths that is
hereditary, so it may be proved for cores only. For Q(6, 3) a core has minimum degree 2, every
degree-2 or degree-3 vertex lies in no triangle, and L <= 3n is equivalent to
`#{v : deg v = 2} >= sum_{l(v) >= 4} (l(v) − 3)` ("hubs are paid by thread vertices"). §6 has
the partial analysis.

## 5. Peeling a closed neighbourhood: what it can and cannot do

**Proposition C8.** No inequality `L <= n·f(p)` with f(5) < 4.5 (in particular W: f = p − 1,
W2: f = p − 2, (A), (A♭)) can be proved by the closed-neighbourhood induction of proof_A (bound
`L(G) <= 2|A| + 2|D_2| − μ_A − 3μ_C + sum_H |H| f(p(H))` over components H of G − N[c]).
The conjecture itself is exact under this induction at Petersen.

*Proof.* In the Petersen graph P, for every c: |A| = 3, |D_2| = 6, μ_A = μ_C = 0, and
P − N[c] = C6 with p(C6) = 5 = p(P), r(C6) = 3. The induction bound is 18 + 6 f(5) which exceeds
10 f(5) when f(5) < 4.5; with the actual value L(C6) = 12 it is 30. For the conjecture
the bound is 18 + 6·(5 − 3) = 30 = 10·(5 − 2). ∎

(The inductive step at G = Petersen only knows `L(C6) <= 6 f(5)`, so it needs
`18 + 6 f(5) <= 10 f(5)`. The point: removing N[c] does not shorten the induced paths of the
Petersen graph, it only raises the radius; radius-free statements must use the core route of
§4 instead.)

**Lemma C9 (open components, radius 2).** Let rad(G) = 2, p >= 6, c a centre, H a component of
G − N[c] with |H| >= 2. Call H *open* if some longest induced path P of H has an endpoint x
whose parent a = π(x) has no other neighbour on P. Then for open H: p >= p(H) + 2 and
k(H) = p(H) − r(H) <= p − 4.

*Proof.* (c, a, P) is an induced path (c has no neighbour in B; a's only neighbour on P is x),
so p >= p(H) + 2 and k(H) <= p − 2 − r(H). If r(H) >= 2 we are done. If r(H) = 1, H has a
dominating vertex, so (C4-free) H minus it is a matching plus isolated vertices and
p(H) <= 3, k(H) <= 2 <= p − 4. ∎

**Corollary C10 (radius-2 reduction).** Let rad(G) = 2, p >= 6, and assume the conjecture for
all graphs with fewer vertices. Then the conjecture holds for G as soon as, for some centre c,

    sum over closed components H of G − N[c] of |H| (k(H) − p + 4)^+  <=  (|A| + 1)(p − 4) + 2 + μ_A + 3μ_C.

*Proof.* For rad 2, D_2 = B and n = 1 + |A| + |B|, so (A2) reads
`L(G) = 2|A| + 2|B| − μ_A − 3μ_C + sum_H L(H)`, and `L(G) <= n(p − 2)` is equivalent to
`sum_H L(H) <= |B|(p − 4) + (|A| + 1)(p − 4) + 2 + μ_A + 3μ_C`. Use `L(K1) = 0`,
`L(H) <= |H| k(H)` for |H| >= 2 (induction), and `k(H) <= p − 4` for open H (Lemma C9). ∎

*Checks (`openchk.c`, `closed.c`, `closed2.c`, rad 2, p >= 6, n <= 12, every centre):*
33,642 open components, all with p >= p(H) + 2 and k(H) <= p − 4. Closed components: 13,283;
only 479 have k(H) > p − 4, and only 2 have k(H) > p − 3. Closed components with p(H) = p
have r(H) >= 3 except in 2 cases. The full inequality of Cor. C10 (equivalently proof_A's
reduction) holds for every radius-2 graph with n <= 13 for some centre (`ri2.c`).
**Open:** a structural bound on closed components (every longest induced path has both end
parents touching it again) giving the inequality of Cor. C10.

(Related observation, `ri.c`/`ri2.c`: proof_A's reduction with the plain induction hypothesis
works for every graph n <= 13 except C6, `I@CaIQDa_`, `K???gWhSlCWH`; choosing c among the
maximum-degree vertices is always as good as any c. All three exceptions have lavg <= 3, so
inside the dense regime the reduction never failed; on random dense graphs (n = 14..22,
`rdense.c`) even the strong form "k(H) <= k(G) − 2 for all components, for some c" always held.)

## 6. The band level S(3,6) / Q(6,3): partial analysis

S(3,6) (rad 3, p <= 6 ⇒ L <= 3n) is the only missing piece for "conjecture for lavg <= 4"
apart from CE(4). Q(6,3) (radius-free) implies it. Facts established/checked:

* **3-arm lemma (rigorous).** In a 3-core with p <= 6 (every vertex has c(v) >= 4, so l(v) >= 2,
  and degree-2/degree-3 vertices are triangle-free), let v have independent neighbours u ≠ u'.
  Every u has a child z (z ∈ N(u) \ N[v]) and every child z has a neighbour w ∉ N[u]; such w is
  not adjacent to v (else v u z w is a C4). Two "arms" (u, z, w), (u', z', w') through
  different independent neighbours must touch (some vertex of one equals or is adjacent to some
  vertex of the other), otherwise (w, z, u, v, u', z', w') is an induced P7. In the theta graphs
  all arms of a hub meet in the other hub.
* **Local discharging D2** (each v with l(v) >= 4 sends `(l(v) − 3)/#{u ~ v : l(u) <= 2}` to each
  neighbour with l <= 2): final charge <= 3 for all 16,801 graphs with rad 3, p <= 6, n <= 13
  (`d36.c`), and every vertex with l >= 4 has at least l − 3 neighbours with l <= 2. **But D2
  fails at n = 15** (`sa36.c`): the tree-like graph
  `0-1 0-3 0-5 0-12 1-4 1-10 2-12 3-13 3-14 4-8 5-6 5-7 5-11 6-7 9-12` (rad 3, p = 6, lavg 1.8)
  has a vertex with l = 4 all of whose neighbours have l = 3. That graph is not a core; on cores
  D2 is untested beyond the 20 database cores (too few to be evidence).
* **Distribution (rad 3, p <= 6, n <= 13, `s36d.c`):** at most 4 vertices with l >= 4; a vertex
  with l >= 4 has at most 3 neighbours with l >= 3; a vertex with l <= 2 has at most 2
  neighbours with l >= 4. Max lavg is 2.600 (n = 10); thetas → 3.
* proof_A's reduction with c = a maximum-degree vertex proves L <= 3n for all rad-3, p <= 6
  graphs with n <= 13 except the two exceptional graphs above (`s36e.c`).

* **Lemma C11 (minimal counterexample to Q(6,3), rigorous).** Let G be a counterexample to
  Q(6,3) with n minimal. Then G is connected, p(G) = 6 (by Q5), 2 <= rad(G) <= 3, and
  (a) `c(v) = 2l(v) − t(v) >= 4` for all v (Lemma C6), so deg v >= 2, l(v) >= 2, l(v) = 2 iff
      deg v = 2, and vertices of degree 2 or 3 lie in no triangle;
  (b) no two vertices of degree 2 are adjacent;
  (c) every v of degree >= 3 has at most `c(v) − 4` neighbours of degree 2 (a cubic vertex at
      most 2).
  *Proof.* (b) For adjacent degree-2 vertices x, y put S = {x, y}. The three edges meeting S
  are distinct (a common outer neighbour would give a triangle at x), lie in no triangle (a),
  and no triangle of G − S uses S; so L(G) − L(G − S) = 6 = 3|S|, and minimality applied to
  G − S (which has p <= 6) gives L(G) <= 3n. (c) Put S = {v} ∪ N_2(v), N_2(v) the degree-2
  neighbours, d_2 = |N_2(v)|. Deleting v costs c(v); afterwards each x ∈ N_2(v) is a pendant
  vertex whose other neighbour has degree >= 3 by (b) (and two of them cannot share it: C4
  through v), so deleting it costs 2. Thus L(G) − L(G − S) = c(v) + 2 d_2, and if
  d_2 >= c(v) − 3 minimality gives L(G) <= 3n. r = 1 forces L <= 2n − 2. ∎
  *Observation (`mincx6.c`, `sastruct.c`).* Among all connected C4-free graphs with n <= 13,
  those satisfying (a)–(c) with p <= 6 are exactly `G?LTMO`, Petersen − v (`H@HIcUS`) and
  Petersen — all with p = 5; with p = 7 there are 33 (one of them, `L?CP@@DQcKPG{?`, has
  L = 3n + 1, so the "p <= 6" hypothesis is essential). Simulated annealing (`sastruct.c`, 30–40 restarts per n, n = 12..18 and 20) found no graph
  satisfying (a)–(c) with p <= 6 other than Petersen (n = 10); as a calibration, the same search
  with target p <= 7 (`sastruct7.c`) finds such graphs at once (20/20 restarts at n = 12, 2/15 at
  n = 16). **Conjecture C12:** no connected
  C4-free graph satisfies (a)–(c) and has p = 6. C12 implies Q(6,3), hence S(3,6), hence (with
  CE(4)) the conjecture for lavg <= 4. A natural attack: (a)–(c) make G a once-subdivided graph
  of minimum degree 3 with only isolated subdivision vertices; show that two non-touching
  descending paths of length 3 always exist from a centre when r = 3 (giving P7), and run the
  X-graph analysis of §3 when r = 2.

## 7. Data on the dense regime

* n <= 13: 25 graphs with lavg > max(3, r − 1), all at n = 13; min p − r − lavg = 1.923
  (`L??G\`CcQQ\`V?p_`, r=3, p=8, lavg=3.077) (`dense.c`).
* Polarity graphs (`ri_er.c`): ER_3 (n=13, r=2, lavg 2.77) p = 8; ER_5 (n=31, r=2, lavg 3.87)
  p = 15.  Odd graphs (`odd.c`): O_3 = Petersen p = 5; O_4 = K(7,3) (n=35, r=3, lavg 4) p = 20.
* Random maximal C4-free graphs, n = 19..22, lavg 3.05–3.33 (`rdense.c`): p = 12..14, k = 9..12.
* Simulated annealing for p − r − lavg in the dense regime (`sad.c`, n = 14..30): best slack 1.6.
  SA for L − 3n under p <= 6 (`saq.c`, `saq2.c`, n <= 32): best −2 (n = 12), no Q(6,3)
  counterexample.

## 8. Refuted / dead ends (do not repeat)

* Per-vertex bound in the cross graph for radius 2 ("l_X(y) <= p − 4 when deg(c) is large"):
  false; at p = 6, |A| = 6 a vertex of B can have l_X = 5 (`lx.c`). Averaging inside X is needed.
* Local discharging D1 (heavy vertex sends 1 to each neighbour with l <= 2) for S(3,6): fails on
  842 graphs n <= 13 (`d36.c`, e.g. `I???GKxq_`). D2: see §6 (fails at n = 15).
* Proving W, W2, (A) or (A♭) by closed-neighbourhood induction: impossible (Prop. C8).
  Proving them by vertex peeling alone: impossible (Petersen is a core).
* Odd graphs and polarity graphs are not near-extremal (huge slack) — the only tight dense-ish
  structures known are Petersen (p = 5) and thetas (p = 6).

## 9. What remains (precise)

1. **S(3,6)**: rad 3, p <= 6 ⇒ L <= 3n (or the stronger, hereditary Q(6,3)). With Cor. C3 and
   CE(4) this gives the conjecture for lavg <= 4. By Lemma C11 it suffices to prove
   Conjecture C12 (graphs with the minimal-counterexample structure never have p = 6).
2. **Dense regime proper (lavg > max(3, r))**: it suffices to prove (A♭) `lavg <= max(3, ⌈p/2⌉)`
   (Prop. C5a) — by Lemma C6 only for connected cores (c(v) > max(3, ⌈q/2⌉) for all v, p <= q).
   For radius <= 3 it suffices to prove Q(6,3) and Q(q, q − 3), q >= 7 (C5b), which have very
   large slack for q >= 7 (true maximum lavg at p = 7, 8 is about 3.1–3.3 versus 4, 5).
3. **Radius 2 (all levels)**: Cor. C10 reduces it (inductively) to bounding closed components
   of G − N[c].
4. The CE levels (lavg in (r − 1, r]) belong to the sparse regime.

---------------------------------------------------------------------------------------------

## Appendix A. Code (in `search/c133/theoristC/`, all use `lib.h` = B's helper)

* `s25.c` — checks every lemma of Theorem C1 on all rad-2, p <= 5 graphs.
* `dense.c` — dense-regime statistics, (A), (D) slack.  `aflat.c` — (A♭).  `fstar.c` — max lavg
  per path number, and for cores.  `cores6.c` — all 3-cores with p <= 6.
* `ri.c`, `ri2.c` — proof_A's N[c] reduction, by choice of c.  `bad2.c`, `bad3.c`, `closed.c`,
  `closed2.c`, `openchk.c` — radius-2 components, open/closed classification, Lemma C9.
* `lx.c` — cross-graph local independence vs p − 4.  `s36a–e.c`, `d36.c` — S(3,6) statistics and
  discharging tests.  `sa36.c`, `saq.c`, `saq2.c`, `sad.c` — simulated annealing searches.
* `ri_er.c` (polarity graphs), `odd.c` (Kneser/odd graphs), `rdense.c` (random dense graphs).
* `mincx6.c`, `sastruct.c`, `sastruct7.c` — structure of a minimal counterexample to Q(6,3)
  (Lemma C11) and the search behind Conjecture C12.
