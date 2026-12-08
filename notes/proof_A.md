# WOWII Conjecture 133 — theorist A (discharging / charging approach)

Status: **deliverable type (c): partial results.** No complete proof, no counterexample.

This file is complementary to `proof_B.md` (theorist B), which already proves the conjecture for
all connected C4-free graphs with `lavg <= max(3, rad - 1)` (including a full proof of Chung's
bound `path >= 2 rad - 1`). I do not repeat those proofs. My contribution is the discharging
angle:

1. **Rigorous lemmas** (Section 2): an alternative one-paragraph proof that `path - rad >= 2`
   except for K1, K2, K3 (Lemma A1); an exact *neighbourhood-removal identity* for `sum l`
   (Lemma A2); a *reduction lemma* that proves the conjecture for G from the conjecture for the
   components of `G - N[c]` whenever those components have `path - rad <= k(G) - 2` (Lemma A3),
   hence a structural property of a minimal counterexample (Corollary A4); the equivalence of the
   conjecture's hereditary form with a fractional edge-orientation (Lemma A5); and a proof that
   **no edge-splitting rule that only looks at (deg, l) of the two endpoints can work**
   (Proposition A6).
2. **Candidate lemmas that survived exhaustive testing** on all 1,075,387 connected C4-free graphs
   with 3..13 vertices, plus structured families up to n = 39 (Section 3). The most useful ones
   replace the global quantity `path(G)` by **per-vertex budgets**, which is what a discharging
   proof needs: (E) `sum_v l(v) <= n (1 + E*)` and (S_a) `sum_v l(v) <= sum_v (a(v) - rad)`, where
   `a(v)` is the longest induced path ending at v. I also checked the hereditary
   (fractional-orientation) form for n <= 13.
3. **Dead ends with explicit counterexamples** (Section 4), in particular every *local* charging
   rule I tried, and vertex-deletion induction.
4. **Diagnosis** (Section 5): a discharging proof exists in principle (Lemma A5 plus the data),
   but its rule must be non-local (Proposition A6). Every route I found, like B's, needs an
   "average-type" induced-path lemma, at least as strong as (W) `sum l <= n (path - 1)`, which
   greedy arguments cannot give (factor-2 loss). I suggest an Erdős–Gallai/Pósa-type rotation
   argument for induced paths as the missing tool.

All code is in `search/c133/theoristA/` (index in the Appendix). "Checked n<=13"
below means: run on every graph in `search/db/c4free_conn_nXX.g6`, XX = 03..13, with 0 failures.

---------------------------------------------------------------------------------------------

## 1. Notation

G is connected, C4-free, n = |V| >= 2. `p = path(G)`, `r = rad(G)`, **`k = k(G) = p - r`**.
`l(v) = alpha(G[N(v)])`, `t(v)` = number of triangles at v, `L(G) = sum_v l(v)`.
`w(e) = 2 - [e lies in a triangle]` (edge weight). Facts from proof_B.md §1 (used freely):
F1 (two vertices have <= 1 common neighbour), F2 (`G[N(v)]` is a matching plus isolated
vertices, `l(v) = deg(v) - t(v)`), F3 (`L(G) = sum_e w(e) = 2m - 3T`). Also
`sum_{u in N(v)} w(uv) = 2 l(v)` (each triangle at v has two edges at v).
Conjecture (C4-free case): `L(G) <= n k(G)`.

## 2. Rigorous results

### Lemma A1. If `p = r + 1` then G is K1, K2 or K3. Hence `k >= 2` unless G ∈ {K2, K3}.

*Proof.* `diam + 1 <= p = r + 1 <= diam + 1` (a geodesic between two vertices at distance diam
is an induced path), so `diam = r` and every vertex has eccentricity r. Fix x, pick y with
`d(x,y) = r` and a geodesic `Γ = (x = h_0, h_1, ..., h_r = y)`. Γ is an induced path with
`r + 1 = p` vertices, so it cannot be extended at x. Let `z ∈ N(x) \ {h_1}`. Then z ∉ Γ (only h_1
is adjacent to x on Γ), so z is adjacent to some h_i with i >= 1. `i >= 3` is impossible because
`d(x,h_i) = i`. `i = 2` gives two common neighbours h_1, z of x and h_2, so x z h_2 h_1 is a C4.
So `z ~ h_1`: z is a common neighbour of x and h_1, and by F1 there is at most one such z.
Hence `deg(x) <= 2` for every x. A connected graph of maximum degree <= 2 is a path or a cycle.
For `P_n`, `p = n` and `r = ⌊n/2⌋`, so `n = ⌊n/2⌋ + 1` forces n <= 2. For `C_n` (n ≠ 4), n = 3
gives K3; for n >= 5, `p = n - 1` and `r = ⌊n/2⌋`, which forces n <= 4, a contradiction. ∎

Consequence (same as B's Corollary 1): the conjecture holds whenever `L <= 2n`. K2 and K3 are
equality cases (`L = n`, `k = 1`). *Check:* `stats.c` (min k = 2 for every n = 4..13).

### Lemma A2 (neighbourhood-removal identity). Let c be **any** vertex, `A = N(c)`,
`B = V \ N[c]`, `D_2 = B ∩ N(A)`, `μ_A` = number of edges inside A, and `μ_C` = number of
*sibling edges* (edges yz inside B with a common neighbour in A). Then

    L(G) = 2|A| + 2|D_2| - μ_A - 3 μ_C + L(G[B]),     L(G[B]) = sum over components H of G[B] of L(H).

*Proof.* Use `L = sum_e w_G(e)` (F3) and split the edges.
* Edges ca, a ∈ A: ca is in a triangle iff a has a neighbour in A (the third vertex must lie in A),
  and G[A] is a matching (F2). Contribution: `2|A| - 2μ_A`.
* Edges inside A: each is in the triangle with c. Contribution: `μ_A`.
* Edges ay, a ∈ A, y ∈ B: then y ∈ D_2, and y has exactly one neighbour π(y) in A (two would form a
  C4 with c). The edge ay is in a triangle iff its third vertex z lies in B with `z ~ a`, `z ~ y`.
  (z = c is impossible because c ≁ y, and z ∈ A is impossible because y has only one neighbour
  in A.) So yz is a sibling edge. Each y has at most one sibling neighbour (F2 at a).
  Contribution: `2|D_2| - 2μ_C`.
* Edges e inside B: if e lies in a triangle whose third vertex is in B, then `w_G(e) = w_{G[B]}(e)`.
  If the third vertex is in A, then e is a sibling edge, so `w_G(e) = 1`. In G[B] a sibling edge yz
  lies in no triangle, because a vertex u ∈ B adjacent to y and z would be a second common
  neighbour of y, z besides π(y), a C4. So `w_{G[B]}(e) = 2`. Contribution:
  `L(G[B]) - μ_C`, using F3 inside the C4-free graph G[B].
The four contributions add up to the identity. ∎

*Check:* `identity.c`, every vertex c of every graph n = 5, 8, 10, 12: 0 mismatches
(1,442,652 checks at n = 12).

(For c a centre this generalises the radius-2 identity in B's Lemma 4. The vertex-deletion
identity `L(G) - L(G - v) = 2 l(v) - t(v)` is the analogue for `{v}` instead of `N[v]`.)

### Lemma A3 (reduction to the components of G - N[c]).
Let `k = k(G) >= 2` and c ∈ V. Suppose every component H of `G[B]` with |H| >= 2 satisfies
`L(H) <= |H| (k - 2)`. Then `L(G) <= n k - 2`.

*Proof.* Isolated vertices of G[B] have l = 0. By Lemma A2 and `|D_2| <= |B|`,
`L(G) <= 2|A| + 2|B| + (k-2)|B| = 2|A| + k|B| = nk - (k + (k-2)|A|) <= nk - 2`. ∎

**Corollary A3'.** If every component H of `G - N[c]` with |H| >= 2 satisfies the conjecture and
`k(H) <= k(G) - 2`, then `L(G) <= n k(G) - 2`. (Apply A3 with `L(H) <= |H| k(H)`; note
`k(G) >= 2` by Lemma A1 unless G ∈ {K2, K3}, where `G - N[c]` is empty.)

**Corollary A4 (minimal counterexample).** Let G be a counterexample with the fewest vertices.
Then `k(G) >= 2`. For **every** vertex c, `G - N[c]` has a component H with |H| >= 2 and
`k(H) >= k(G) - 1`, and in particular an induced path on >= `k(H) + r(H) >= k(G)` vertices that
avoids `N[c]`. More precisely, by Lemma A2, for every c:

    sum over components H with |H|>=2 of |H|·(k(H) - k + 2)  >  k + (k-2)|A| + 2(|B| - |D_2|) + μ_A + 3μ_C .

*Proof.* The components of `G - N[c]` are connected C4-free graphs with fewer vertices, so they
satisfy the conjecture. Then apply Lemma A2 and rearrange `L(G) > nk`. ∎

Remark (how close this is to a proof, from data). Strengthen the inductive hypothesis to
**(SIH)** `L(H) <= |H| k(H) - 2` unless H ∈ {K2, K3, C5, C6, Petersen} (true for n <= 14 by the
lead's search). Then compute the exact right-hand side of Lemma A2 with `L(H)` replaced by its
SIH bound and minimise over c. The resulting inequality `... <= n k(G) - 2[G not tight]` holds for
**every** graph with n <= 13 **except two**:
`n=10: 0-8 0-9 1-6 1-7 2-3 2-5 3-4 4-7 4-9 5-6 5-8 6-9 7-8` and
`n=12: 0-10 0-11 1-9 1-11 2-8 2-10 3-6 3-9 4-7 4-8 5-6 5-7 6-9 6-10 7-8 7-11 8-9 10-11`
(both have k = 3, r = 3, p = 6, and the inequality fails there by 1). The cause is a component
H with `k(H) = k(G)` but `L(H)` far below `|H| k(H)`. So the decomposition is nearly
self-sufficient. A proof along these lines needs (i) a slightly finer inductive invariant and
(ii) a general path/radius comparison between G and the components of G - N[c]. I could not
prove (ii). *Code:* `recur.c` (centres only, plain IH: fails on C6), `recur2.c` (centres, SIH),
`recur3.c` (any c, SIH; n = 13: 0 failures), `recur4.c` (slack 3 for k >= 3; still fails on the
same two graphs; slack 4 is false: `H@HIcUS` = Petersen minus a vertex has slack 3).

### Lemma A5 (fractional-orientation form; standard).
For a C4-free G and an integer K, the following are equivalent:
(a) every vertex set S satisfies `W(S) := sum_{e ⊆ S} w(e) <= K |S|`;
(b) each edge weight w(e) can be split into nonnegative parts assigned to its two endpoints so
that every vertex receives at most K.
(Hakimi's theorem, fractional version; proof by max-flow/min-cut on the edge–vertex incidence
network.) With `K = k(G)` and S = V, (a) contains the conjecture. **Check (`dens.c`): (a) holds
with K = k(G) for every S of every graph with n <= 13** (the lead found the same for n <= 11).
A tight set (`W(S) = k|S|`) occurs only in C5, C6 and Petersen for 5 <= n <= 13 (`dens_eq.c`),
plus K2 and K3. In those graphs S = V. So a discharging proof in the edge-splitting
form exists in principle for all n <= 13.

### Proposition A6 (no endpoint-statistic splitting rule).
No rule that gives each endpoint u of a triangle-free edge uv a share
`φ(s(u), s(v), k) ∈ [0,2]`, where `s(x) = (deg x, l(x))` (and v gets `2 - φ`), keeps every load
<= k(G) on all connected C4-free graphs.

*Proof.* Take m >= 7. In the theta graph θ_m (two hubs joined by m internally disjoint paths of
length 3), `p = 6`, `r = 3`, k = 3. The hub a has `s(a) = (m,m)` and its m neighbours x have
`s(x) = (2,2)`. Write `f = φ((2,2),(m,m),3)`. The hub's load is `m(2 - f) <= 3`, so
`f >= 2 - 3/m`. In the double broom D(m-1, m-1) (path a–x–b, with m-1 leaves on each of a and b),
`p = 5`, `r = 2`, k = 3, `s(a) = s(b) = (m,m)` and `s(x) = (2,2)`. The load of x is
`2f >= 4 - 6/m > 3`. ∎

So any correct rule must look further than the endpoints: in θ_m the hub-neighbour's other
neighbour has degree 2, while in the broom it is again a hub. This explains the failures of
the local rules in Section 4.

---------------------------------------------------------------------------------------------

## 3. Candidate lemmas that survived testing (0 failures on all graphs n <= 13)

The following quantities turn the global `p` into per-vertex information.
* `a(v)` = maximum number of vertices of an induced path **with endpoint v** (`a(v) <= p`).
* For a vertex w, a vertex z with `d(z,w) = ecc(w)` and a geodesic Γ from z to w: `ext(w;Γ)` =
  maximum t such that Γ followed by `(y_1,...,y_t)` beyond w is an induced path.
  `ext(w) = max over z, Γ`, and `E* = max_w ext(w)`. Let `Λ(w) = ecc(w) + 1 + ext(w) <= a(w) <= p`.

Trivial facts: `k >= Λ(w) - r >= 1 + ext(w)` for every w, so `k >= 1 + E*`; also
`k >= a(v) - r` for every v.

**(E) Extension lemma.** `L(G) <= n (1 + E*)`. This is radius-free and implies the
conjecture. 1 + E* = k in about 74% of graphs (n = 13: 689,122 / 932,260). Tight exactly for
C5, C6, Petersen, and for "Petersen with Δ-replacement" (n = 12, see below), where k = 4 but
1 + E* = 3. Also holds on θ_m (m <= 12), θ_m plus pendants, 3-hub thetas, θ with longer paths,
"star-thetas", Petersen with pendants or tails, double brooms, coronas of C5..C8, Heawood,
Möbius–Kantor, GP(6,2), GP(7,2), GP(9,2), dodecahedron, Desargues, and Petersen with 1–3
Δ-replacements (`famtest.c`, `famtest2.c`; n up to 39). *Code:* `estar.c`, `estar_eq.c`.
*Why it is attractive for discharging:* (E) asks for **one** vertex w with a long
"far-geodesic + extension" path, which can be built locally around w. The theta graph shows
which w to choose: not the hub (ext = 1) but a neighbour of the hub, whose far geodesic comes
from the other side, so that the extension runs through the hub into another branch (ext = 2).
Heavy vertices thus create long extensions for their neighbours unless all far geodesics of the
neighbours pass through the heavy vertex (as in stars).

**(S_a) Endpoint-budget lemma.** `sum_v l(v) <= sum_v (a(v) - r)`, i.e. the average of `a(v)` is
at least `r + lavg`. This is a sum of per-vertex budgets `a(v) - r >= 1`, the natural input
for discharging. It implies the conjecture. Tight for **every double star** (hubs have
`a = 3`, leaves `a = 4`, r = 2), for C5, C6, Petersen, and for 18 graphs at n = 13 (all
double-star-like with pendant triangles). Holds on all the families above (slack 4 on every θ_m).
I did not compute `a(v)` for the dodecahedron, Desargues or GP(9,2).
*Code:* `sa_test.c`, `famtest*.c`.
Variant **(S_Λ)** `sum_v l(v) <= sum_v (Λ(v) - r)`: also 0 failures for n <= 13, but tight on
the n = 12 graph `0-10 0-11 1-9 1-11 2-9 2-10 3-6 3-8 3-11 4-5 4-7 4-11 5-8 5-10 6-7 6-10 7-9 8-9`.
That is Petersen with one vertex c replaced by three degree-2 vertices joining the pairs of c's
neighbours ("Δ-replacement"; it keeps C4-freeness and keeps `lavg = 3`). The conjecture has slack
12 there. Because S_Λ is tight on a non-symmetric graph, it is a riskier lemma than S_a.
*Code:* `lambda.c`, `lambda_eq.c`.

Discharging reformulation of (S_a): give v the charge `l(v) - (a(v) - r)`. Show the total is
<= 0. Known local facts: `a(v) >= ecc(v) + 1 >= r + 1`, and for every v all but at most two
neighbours u (the far-geodesic neighbour of v and its triangle partner) have
`a(u) >= ecc(v) + 2` (the far geodesic to v extended by u; proof as in B's Lemma 1). In the
spider below (Section 4, item 1) the charge has to travel distance 2: from the leaves through
the children to the centre.

**(Hered) Hereditary form** (Lemma A5(a) with K = k(G)): n <= 13, `dens.c`.

**(C\*-mid) A strengthening of Chung's bound:** there is an induced path `q_1..q_p` and an index
m with `m - 1 >= ecc(q_m) - 1` and `p - m >= ecc(q_m) - 1` (both arms of the path at q_m have at
least `ecc(q_m) - 1` vertices). Checked n <= 12 (`chung3.c`). It implies `p >= 2 r - 1`. (B has
since proved Chung's bound itself, so this is only of independent interest.)

---------------------------------------------------------------------------------------------

## 4. Dead ends (each refuted by an explicit graph; edge lists, vertices 0..n-1)

1. **Distance-1 slack transfer (rule R1).** Each vertex u with `s(u) = k - l(u) > 0` sends
   `s(u)/h(u)` to each of its h(u) heavy neighbours (heavy means `l > k`). It works for every
   graph with n <= 12 but fails on the spider (n = 13, k = 3, p = 5, r = 2)
   `0-11 1-11 2-10 3-10 4-9 5-9 6-8 7-8 8-12 9-12 10-12 11-12`. The centre has `l = 4 > k`, while
   all its neighbours have `l = 3 = k`. The same graph refutes "a heavy v has at least
   `l(v) - k` neighbours with `l < k`" (`rule1.c`, `heavy.c`).
2. **Edge goes to its lower-degree endpoint (ties split).** Refuted by θ(2,3,3) (n = 7, k = 3):
   `0-5 0-6 1-4 1-6 2-3 2-6 3-5 4-5`, where vertex 0 gets 4. The same graph refutes the
   lower-l rule, and `0-5 0-6 1-4 1-6 2-3 2-6 3-4 3-5 4-5` refutes the rule
   "higher eccentricity takes all, then lower degree". All such rules die by Proposition A6
   (`orient.c`, `orient2.c`).
3. **Averaged BFS / Szeged-type split.** Each edge uv is split in proportion to
   `n_v + n_0/2 : n_u + n_0/2` (the numbers of vertices closer to v, resp. u, resp. equidistant).
   This is the average over all roots of the BFS orientation. It is exact on vertex-transitive
   graphs and gives every vertex of θ_m exactly `lavg`. It still fails on 9 of 18,502 graphs at
   n = 11, e.g. `0-10 1-10 2-9 3-8 3-9 4-7 4-9 5-6 5-10 6-9 7-8 7-10 8-10` (k = 3, vertex 9 gets
   34/11). Root weightings by ecc, 1/ecc, deg, 1/deg, ecc², peripheral-only, or centres-only all
   fail too (`szeged.c`, `szeged2.c`).
4. **Vertex-deletion induction.** Ask for a non-cut x with
   `L(G) - L(G-x) <= k(G) + (n-1)(k(G) - k(G-x))`. No such x exists in C5, C6, C7, θ_3 (three
   paths of length 3, n = 8), C8, the Petersen graph minus a vertex, and 9 graphs at n = 10
   (`induct.c`; counts of such graphs: 1, 1, 1, 4, 4, 9 for n = 5..10). A local count cannot
   handle the vertex-transitive tight cases. B §8.3 has the same conclusion.
5. **Removing N[c] with the plain inductive hypothesis.** Fails already on C6: `G - N[c]` is a
   P3 with k = 2 = k(C6) (`recur.c`). With SIH and a free choice of c it fails only on the two
   graphs listed after Corollary A4.
6. **Strengthenings of Chung's bound that would allow an easy induction:**
   "for every centre c and every z with `d(c,z) = r` there is an induced path on 2r - 1 vertices
   ending at z" (fails, e.g. n = 9, r = 3: `0-8 1-7 2-5 2-8 3-4 3-6 4-6 4-8 5-7 5-8 6-7`);
   "every vertex / every centre lies on an induced path with 2r - 1 vertices" (fails at n = 7);
   "every centre is the middle of such a path" (fails at n = 5: `0-4 1-3 2-3 2-4 3-4`)
   (`chung.c`, `chung2.c`).

---------------------------------------------------------------------------------------------

## 5. Assessment and what would finish the proof

* **Discharging is not dead, but it cannot be local.** Lemma A5 and the data show that an
  edge-splitting certificate with loads <= k exists for every graph with n <= 13.
  Proposition A6 shows that it cannot depend only on the endpoints. The natural candidates
  (averaged BFS, depth-2 transfer) almost work but fail on sporadic small graphs.
* **Per-vertex budgets.** (S_a) and (E) are the right targets for a charging proof: they replace
  the global `p` by `a(v)` or `1 + ext(w)`, which can be bounded below by explicit local
  constructions (far geodesic + extension). In the sparse regime the excess eccentricity
  `ecc(v) - r` supplies the budget, as in trees and double stars. In the dense regime the
  extensions must supply it.
* **The common obstruction.** Every charging or induction scheme I tried reduces, in the dense
  regime, to an "average-type" induced-path statement. The cleanest is (W)
  `L(G) <= n (p - 1)`, which is implied by the conjecture. Greedy extension only gives
  `p >= min l + 2`, and peeling only gives `min l >= lavg/2`. In the minimal violating set of the
  hereditary form one only gets min w-degree >= k + 1 against an average > 2k. This is the same
  factor-2 obstruction as in B §8.3.
  For ordinary (non-induced) paths, Erdős–Gallai recovers exactly this factor 2 with a
  longest-path rotation argument (Pósa/Dirac): min degree δ in a connected graph gives a path of
  length min(n - 1, 2δ). **An analogue for induced paths in C4-free graphs** would be: if
  `l_H >= δ` on an induced subgraph H, then G has an induced path on about 2δ vertices (Petersen
  shows 2δ - 1 is the most one can ask). With the average-to-minimum peeling (B's Corollary 3),
  this would give (A) `2L <= n(p+1)`, and with B's results the dense regime. I could not find
  the rotation step. The endpoint lemma (an endpoint of a longest induced path has degree
  <= p - 1) is the analogue of "all neighbours of the endpoint lie on the path". What is
  missing is the analogue of the crossing-chord rotation.
* **The recursion of Lemma A2/A3** is a promising, exactly computable alternative to
  vertex-deletion induction. It removes a whole closed neighbourhood, so each vertex of N(c)
  pays 2 and earns k, and it fails on only two graphs up to n = 13 once the inductive
  hypothesis keeps the slack 2 of non-tight graphs. What is missing is a general inequality
  between `k(H)` for the components H of G - N[c] and k(G). Corollary A4 records the resulting
  structure of a minimal counterexample: for every vertex c, `G - N[c]` contains an induced path
  on >= k(G) vertices.

---------------------------------------------------------------------------------------------

## Appendix: code (all in search/c133/theoristA, C, using search/graffiti/inv.h, g6.h)

| file | purpose |
|---|---|
| common.h | eccentricities, distances, l(v) for C4-free graphs, g6 loop macro |
| dens.c | hereditary form W(S) <= k\|S\| over all S (Lemma A5), n <= 13 |
| identity.c | Lemma A2 identity, all c |
| recur.c, recur2.c, recur3.c, recur4.c, recdetail.c | N[c]-recursion accounting (Cor. A3/A4 remark) |
| estar.c, estar1.c, estar_eq.c, estar_list.c | (E): E*, tight cases, E* = 1 class |
| sa_test.c, lambda.c, lambda_eq.c | (S_a), (S_Λ) |
| famtest.c, famtest2.c, bigtest.c | structured families up to n = 39, random C4-free graphs n = 18, 22 |
| rule1.c, heavy.c | distance-1 charging, heavy-vertex statistics (dead end 1) |
| orient.c, orient2.c | endpoint orientation rules (dead end 2) |
| szeged.c, szeged2.c, szdetail.c | averaged-BFS rules (dead end 3) |
| induct.c | vertex-deletion induction (dead end 4) |
| chung.c, chung2.c, chung3.c | Chung strengthenings (C*-mid, dead end 6) |
| stats.c, slack.c, listrp.c, toprp.c | max lavg per (r,p), minimum slack per k, listings |
