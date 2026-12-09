# Finite weak central groupoids: partial results

Status: **open** in general; proved when the minimum degree is 1 (Theorem 9). These notes record what
I proved and what I checked by computer while working on
the question below. They do not settle it.

## The question

A *weak central groupoid* is a magma satisfying

    E1485:   x = (y·x)·(x·(z·y)).

Bolan et al., *The Equational Theories Project* (arXiv:2512.07087), §14, future direction (7):

> Are all finite weak central groupoids, namely magmas obeying x ≃ (y⋄x)⋄(x⋄(z⋄y)) (E1485),
> necessarily of size n² or 2n²?

Knuth (1970) proved that every finite *central* groupoid ((xy)(yz) = y) has square order. The
2-element model T (0·0 = 1, all other products 0) and its powers show that 2n² occurs.

## Notation

Fix a finite model M with N = |M|.

- O(x) = xM is the out-neighbourhood of x, and I(x) = Mx is its in-neighbourhood.
- x → y means y ∈ O(x).
- L_x(t) = xt and R_x(t) = tx are left and right multiplication.

## Proved results

**Lemma 0 (dual law).** E1485 implies x = ((y·z)·x)·(x·y) (E2162).
*Proof.* Every z is a product, z = (b z)(z(a b)) = Z·Y with Z = bz and Y = z(ab). Hence
y = (Y y)(y(ZY)) = (Yy)(yz), so y ∈ M·(yz). Pick w with w(yz) = y and apply E1485 with
(x, y, z) := (x, yz, w). ∎

**Lemma 1 (Lemma 12.2 of the blueprint).** x → y if and only if x ∈ I(y).

**Lemma 2 (fibres of L).** L_{yx}⁻¹(x) = x·I(y). Dually, R_{yx}⁻¹(y) = O(x)·y.
*Proof.*
- (⊇) is E1485.
- (⊆) Let (yx)t = x. By Lemma 1, y ∈ I(yx), so there is Z with Z(yx) = y.
- E1485 with (x, y, z) := (t, yx, Z) gives t = ((yx)t)(t(Z(yx))) = x(ty) ∈ x·I(y). ∎

This also gives the *rotation identity*: (yv)b = v ⟺ v(by) = b.

**Lemma 3 (common neighbour).** If a, a′ ∈ I(m), then there is b with ab = a′b = m.
*Proof.*
- Write a = ym and choose x₀ with a′x₀ = m. Put t = x₀y and b = mt.
- Then ab = (ym)(m(x₀y)) = m by E1485.
- Since t ∈ O(x₀), E2162 gives (ta′)(a′x₀) = a′, that is, a′ = (ta′)m with ta′ ∈ O(t).
- E2162 again gives ((ta′)m)(mt) = m, that is, a′b = m. ∎

**Theorem 4 (degree uniformity).** For every m ∈ M we have |O(m)| = |I(m)| =: d(m). Every fibre
of L_m over O(m), and every fibre of R_m over I(m), has exactly N/d(m) elements. In particular
d(m) divides N.

*Proof.*
- For an edge e = (u, v), let α(e) = |L_u⁻¹(v)| and β(e) = |R_v⁻¹(u)|.
- If ab = m, Lemma 2 identifies L_m⁻¹(b) with b·I(a′) for any a′ with a′b = m. The maps
  t ↦ ta′ and s ↦ bs are mutually inverse bijections between b·I(a′) and O(b)·a′ (Bhavik
  Mehta's observation, which follows from Lemma 2 and its dual). Hence β(a, m) = α(m, b) whenever
  ab = m.
- By Lemma 3 any two a, a′ ∈ I(m) have a common b. So all β(·, m) are equal, and so are all
  α(m, ·); call the common value c(m).
- Finally, N = Σ_{b ∈ O(m)} α(m, b) = c(m)·|O(m)| and N = Σ_{a ∈ I(m)} β(a, m) = c(m)·|I(m)|. ∎

**Corollary 5.** For every edge u → v we have L_u⁻¹(v) ⊆ O(v), hence d(u)·d(v) ≥ N. Equality
holds exactly when every 2-path u → v → w is the good path from u to w ("tight" edges).

**Proposition 6 (a family of models).** Let B be a finite Boolean algebra and β an automorphism.
The operation x·y = ¬(β⁻¹x ∧ βy) satisfies E1485 if and only if β⁵ = 1.
- β = 1 gives the powers of T.
- β a 5-cycle on 5 atoms gives the 32-element twisted model of the blueprint (ch. 12).

*Proof sketch.* Substituting z = 0 and y = 0, and then y = 1, forces αβ = βα = 1 for α = β⁻¹.
The identity then reduces to x ∧ (α²y ∨ ¬βz ∨ ¬β³y) = x, which holds for all y, z exactly when
β³ = α², that is, β⁵ = 1. ∎

**Observation 7.** On the ETP Zulip (thread "1485"), Tao asked whether every weak central groupoid
is either central or has a homomorphism onto T, and said he expected the answer to be no. The
32-element twisted model settles this for finite models. It is non-central and has **no**
homomorphism onto T, checked exhaustively in `search/wcg/twist.py`. So structure theory for finite
models cannot go through homomorphisms onto T.

**Lemma 8 (intersection of fibres).** For a, a′ ∈ I(v) and any y with y·v = a,
L_a⁻¹(v) ∩ L_{a′}⁻¹(v) = v·(L_{a′}⁻¹(v)·y).
*Proof.*
- (⊆) If ab = a′b = v, the rotation identity gives v(by) = b, with b ∈ L_{a′}⁻¹(v).
- (⊇) Let a′x₀ = v and b = v(x₀y). Then ab = (yv)(v(x₀y)) = v by E1485.
- With t = x₀y, E2162 gives a′ = (ta′)v and then v = ((ta′)v)(vt) = a′b. ∎

## The case of minimum degree 1

**Theorem 9.** If a finite weak central groupoid M has an element u with |uM| = 1, then |M| is a
power of 2.

Write h for the unique element of uM.
- By Theorem 4, |Mu| = 1 as well, and u·x = x·u = h for all x.
- Put σ(x) = x·h and a ∨ b = (h·a)·(b·h).

*Step 1 (equational lemmas).* From E1485, u·x = h and x·u = h alone, the following identities
follow. They were found with the completion prover `search/wcg/kb/kb.cpp`; the derivations are in
`search/wcg/kb/*.out`.
- hh = u, h(xh) = x and (hx)h = x, so σ is a bijection with inverse x ↦ hx.
- KS: (h(xy))((xh)z) = xy.
- T1: h(h(xy)) = (h(hx))(h(hy)), so σ² is an automorphism.
- T4: (h(x((xy)z)))y = xy.
- T6: (xy)(((xh)h)h) = (xh)h.
- J1: (a ∨ t) ∨ a = a ∨ t.
- J2: a ∨ (c ∨ a) = c ∨ a.

*Step 2 (the graph is σ²-symmetric).* T6 says x → w implies w → σ²x, so O(x) ⊆ I(σ²x).
- The edge y → σy is tight: y·w = σy for every w ∈ O(σy).
- So d(y)·d(σy) = N, hence d(σ²x) = d(x).
- By Theorem 4 both sets have d(x) elements, so O(x) = I(σ²x).

*Step 3 (twisted commutativity: x·σ²y = y·σ²x).* Put m = x·σ²y and m′ = y·σ²x.
- m′ ∈ I(σ²x) = O(x), so m′ = xs for some s.
- T6 gives m′·σ³y = σ²y, and then T4 gives (hm)s = m′.
- J1 now yields (hm′)(mh) = m′, and symmetrically (hm)(m′h) = m.
- J2 with (m, m′) turns the first equation into m = m′.

Since σ² is a bijection, Step 3 says exactly that ∨ is commutative.

*Step 4.* Given Step 3, the prover derives associativity of ∨ (`kb/ASSOC.out`). Together with
idempotence (a ∨ a = a, from E1485 with y = h, z = u), ∨ is a semilattice with bottom u and top h.

*Step 5 (counting).* y ↦ c ∨ y is L_{hc}∘σ. By Theorem 4 its fibres over its image ↑c all have the
same size. A finite join-semilattice with bottom in which every translation has equal fibres has
2^a elements. To see this, take an atom a. Then ↓a = {u, a}, so |↑a| = |M|/2, and ↑a inherits the
property. ∎

The theorem is sharp: the twisted 32-element model has minimum degree 1 and no homomorphism
onto T.

## The general case: what is proved

Let k be the minimum degree, D the maximum degree, K the vertices of degree k and H those of
degree D. A tight edge is an edge x → y with d(x)d(y) = N, equivalently L_x⁻¹(y) = O(y).

**Lemma 10 (midpoint minimality).** If a → v → z and v ≠ az, then d(v) > d(az).
- *(RC)* (a((as)w))w = (as)w. This is an E1485 identity, prover-checked in `kb/RC.out`. Writing
  v = as, it says that R_v(z) ⊆ R_{az}(z).
- *Strictness.* Put w = z((sa)a). Then (az)w = z by E1485. If also vw = z, the prover derives
  v = az (`kb/ST_sa.out`).
- Hence |R_v(z)| < |R_{az}(z)|, and |R_x(z)| = N/d(x) by Theorem 4.

**Corollary 11.**
1. Every vertex has a tight out-edge. Its tight out-neighbours are exactly its out-neighbours of
   minimal degree. *Proof:* if y has minimal degree in O(x), Lemma 10 forces xz = y for every
   z ∈ O(y).
2. kD = N.
3. For u ∈ K, every edge at u is tight, and M = ⊔_{w∈O(u)} O(w).
4. K·K = H, and the multiplication K × K → H has fibres (I(w)∩K) × (O(w)∩K).
5. Any two elements of K are joined by exactly one 2-path, and it runs through H.
6. |H| ≥ |K|.
7. Any congruence θ that preserves degrees satisfies (RL): a 2-path whose image in M/θ is good is
   good.

**Theorem 12 (reduction).** Suppose a congruence θ satisfies (RL) and M/θ has an element of
out-degree 1. Then |M| = d(u)²·|M/θ|, where u is any element of that class. By Theorem 9,
|M/θ| = 2^a, so |M| is n² or 2n².
- *Proof sketch.* (RL) makes rows lift from the quotient.
- Every vertex then has exactly d(u) out-neighbours in its "tight" class.
- Tight 2-paths from x hit each element of the class σ²q(x) exactly once.
- So every class has d(u)² elements.
- For the base case |Q| = 2, Tao's block identities AB = BC = CA = CB = J give B·J = J·B. That
  forces constant row and column sums, so |M| = 2β².

**What is missing.** A congruence that preserves degrees and has an out-degree-1 quotient.
θ = Cg(K × K) always has such a quotient, because H = K·K becomes one class. It preserves degrees
as soon as
  (SQ) ww ∈ K for every w ∈ H,
which is equivalent to |H| ≤ |K|, using trace(X) = |K| for X(w,w′) = [ww′ ∈ K]. (SQ), H·H ⊆ K,
|K| = |H| = k², and x·H = T(x) all hold in every model checked. The checked models include products
with the non-natural central groupoids of order 9 (`cg9.c`).

**Further facts (general case).** Let θ = Cg(K×K), Q = M/θ (so |Q| = 2^a by Theorem 9). Let U ⊇ K
and V ⊇ H be the classes over u_Q and h_Q.
- |U| = |V| =: c. Use the partition M = ⊔_{w∈O(u)} O(w): for w ∈ H, L_w has fibres of size k
  that lie inside single classes.
- c ≥ k², by counting the edges between U and V: Σ_U d = (c/N)·Σ_V d. Equality holds iff U = K
  and V = H. So the conjecture reduces to U = K, that is, the class of K contains only vertices
  of minimum degree.
- *Grid.* For u ∈ K, M = ⊔ G(w,w′) over w ∈ O(u), w′ ∈ I(u), where G(w,w′) = O(w) ∩ I(w′) is the
  set of 2-path midpoints of (w,w′). Each cell contains at most one element of K and at least one
  element of U, namely ww′. Also |K| equals the number of cells whose good midpoint lies in K.
- *Good 4-cycles.* u → w → ww′ → w′ → u has all four consecutive triples good. So U = K iff these
  4-cycles close up inside K. The analogous degree statement fails for general good 4-cycles in
  the twisted model, so a proof must use that u has minimum degree.
- All of the above was checked against the exotic order-8 and order-16 models, the twisted
  models, and products with non-natural central groupoids. A SAT search (`search/wcg/sat/`) found
  no 16-element model with k = 2 and only two minimum-degree elements.

**More proved facts.**
- *Products versus midpoints.* For every 2-path a → v → z, d(az) ≤ d(v), with equality only if
  v = az (Lemma 10). In particular d((xx)(xx)) ≤ d(x), with equality iff (xx)(xx) = x.
- *Squares of K.* For u ∈ K, (uu)(uu) = u. Here u is a midpoint of (uu, uu) of the absolute
  minimum degree. So squaring is injective on K, and sq(K) ⊆ H.
- *Squares in H.* {w ∈ H : ww ∈ K} = sq(K). Indeed X := B·C, with X(w,w′) = [ww′ ∈ K], has
  trace X = trace(CB) = trace J_K = |K|.
- *(SQ) and its equivalents.* The following are equivalent:
  - (SQ): every w ∈ H is the square of an element of K;
  - |H| = |K|;
  - H·H ⊆ K.
- *Rectangles.* K × K is partitioned into the rectangles T⁻(w) × T(w), w ∈ H, and
  |T(w) ∩ T⁻(w′)| ≤ 1. Hence |T(w)| ≤ k, and |K| = k² follows from
  (II): w, w′ ∈ I(z) with z ∈ K implies ww′ ∈ K.
- *Two-degree base case M = K ⊔ H.* With A (H→H), B (H→K) and C (K→H), we have
  AB = CA = CB = J and X := BC ≤ J. Moreover X² = βγᵀ, AX = 1γᵀ and XA = β1ᵀ, where β_w = |T(w)|
  and γ_w = |T⁻(w)|. The conjecture there is exactly X = J. All the identities listed are
  consistent with X ≠ J (|K| = kb, |H| = k², D = k + b, b < k), so (SQ) needs more of E1485
  than path counting.

(II), (SQ), (TR) and H·H ⊆ K hold in every model checked. They are the single remaining gap
between the results above and the full conjecture.

**Tightness, rows, and a product formula.**
- *Tight second edge.* If v → z is tight, then every 2-path w → v → z is good. Indeed, if
  wz ≠ v, Lemma 10 gives d(wz) < d(v). But wz → z is an edge, so d(wz) ≥ N/d(z) = d(v).
- *T(v) is the intersection of the rows.* Let S(a,v) = L_a⁻¹(v) for a ∈ I(v), and let T(v) be the
  set of tight out-neighbours of v. Then T(v) = ⋂_{a∈I(v)} S(a,v).
  - ⊆ is the previous item.
  - ⊇: if z lies in every row, then R_z⁻¹(v) = I(v). So N/d(z) = d(v).
- *K-rows.* For every x and every u ∈ K, the set x·I(u) is the fibre L_{ux}⁻¹(x) (Lemma 2), and it has
  N/d(ux) = k elements. So L_x is injective on I(u), and T(x) ⊆ x·I(u). In particular |T(x)| ≤ k
  for every x.
- *Pentagon bijections.* Let u ∈ K, w ∈ O(u) and w′ ∈ I(u). Then R_{w′} : O(w) → I(w′) and
  L_w : I(w′) → O(w) are mutually inverse bijections.
  - E1485 with y = u gives w(xw′) = x for x ∈ O(w).
  - E2162 with y = u gives (wx)w′ = x for x ∈ I(w′), using xu = w′ (tight second edge).
- *Product formula.* ∏_x d(x) ≥ N^{N/2}. Equality holds if and only if
  (TR) d(x)·d(xw) = N for all x ∈ M and w ∈ H.
  - *Proof.* Fix u ∈ K. Each pentagon bijection pairs x ∈ O(w) with xw′ ∈ I(w′), and
    d(x)·d(xw′) ≥ N on each pair.
  - Sum log d over the k² pairs (w, w′) ∈ O(u) × I(u). Since M = ⊔_{w∈O(u)} O(w) =
    ⊔_{w′∈I(u)} I(w′), this gives 2·Σ_x log d(x) ≥ N log N.
  - Equality forces every pentagon edge to be tight, and H = ⋃_{u∈K} I(u).
- *Consequence.* (TR) applied to x ∈ H gives H·H ⊆ K, hence the conjecture by the reduction above.
  **So the conjecture follows from the inequality ∏_x d(x) ≤ N^{N/2}**: the geometric mean degree
  is at most √N. Every model checked has equality.
- *Two-degree base case.* Suppose every degree is k or D and Cg(K×K) has two classes U ⊇ K and
  V ⊇ H. Then N = 2k².
  - Here V ⊆ H. Each v ∈ V has exactly c/k out-neighbours in U, where c = |U| = |V| = N/2.
  - Counting the edges into U gives k|K| + D(c − |K|) = c²/k, that is,
    c² − 2c|K| + k²|K| = 0.
  - A real root needs |K| ≥ k². Together with |K| ≤ k² this gives |K| = c = k².
- *SAT (`sat/base3.py`, `sat/homT.py`).*
  - Two-degree models with |K| = kb, |H| = k² and b < k do not exist for (k,b) = (3,1), (3,2)
    and (4,1). These have orders 12, 15 and 20.
  - No weak central groupoid of order 12 has a homomorphism onto T.
- *Band observation (computer, not proved).* Fix u ∈ K, put w = uu and a ∗ b = (wa)(bw).
  - In every model, ∗ is idempotent on all of M.
  - Each class of Cg(K×K) is closed under ∗, and on each class ∗ is a rectangular band with k
    rows and k columns.
  - ∗ is associative on M in the product and twisted models, but not in most exotic order-8 and
    order-16 models.
  - On K, rows and columns are indexed by X = O(w) ∩ H and Y = I(w) ∩ H, and a ↦ (wa, aw) is
    injective (proved, by the central law at a ∈ K). So |K| ≤ |X|·|Y|. Equality, which would give
    |K| = k² if |X| = |Y| = k, is equivalent to H-pairs (x, y) ∈ X × Y having K-midpoints.
- *Max/min structure (proved).* For u ∈ K, the graph x ~ x·w′ (w′ ∈ I(u)) is k-regular in both
  directions and contains every tight edge. On it d(x)·d(y) ≥ N. Every vertex has an edge with
  equality, so with f = log(d/√N):
  - −f(x) is the minimum of f over the out-neighbours of x;
  - −f(y) is the minimum of f over the in-neighbours of y.
  - Hall's theorem then gives #{f ≥ s} ≥ #{f ≤ −s} for all s.
  - The conjecture needs the reverse inequality, which no pairing found so far provides.
- *Reformulations of U = K (proved equivalences).* Let U ⊇ K and V ⊇ H be the classes of
  Cg(K×K) over u_Q and h_Q.
  - U = K ⟺ V = H. If V ⊆ H, every x ∈ U has a tight out-neighbour of degree N/d(x) = D in V,
    so d(x) = k.
  - For u ∈ K, the map π_u(x) = (ux)(xu) sends every x to the good midpoint of its u-cell.
    Every good midpoint lies in U, since π_u(x) ∈ V·V ⊆ U. Hence F_u := O(u)·I(u) is a
    k²-element subset of U containing K.
  - Therefore U = K ⟺ U = F_u ⟺ π_u fixes U pointwise ⟺ each u-cell meets U exactly once.
- *Exhaustive SAT checks (`sat/homT_hh.py`, `sat/homQ2.py`, `sat/gen_deg.py`).*
  - Order 16 with a homomorphism onto T: every degree pattern allowed by the proved constraints
    has H·H ⊆ K.
  - No weak central groupoid maps onto T×T with class sizes (4,4,6,6) (order 20) or (9,9,3,3)
    (order 24).
  - **No weak central groupoid of order 10, 12 or 14 exists.**
    - Order 12: the general search `sat/gen_deg2.py` assumes no quotient. It uses per-element
      degrees, the proved tightness, Cor 5 and midpoint-minimality constraints, and
      L_0-symmetry breaking. It returns UNSAT for k = 2 (966 s) and k = 3 (119 s). The case k = 1
      would force order 2^a.
    - Order 10: the same search gives UNSAT.
    - Orders 10 and 14, by hand: only degrees {2, N/2} occur. The two-degree identities
      Σβ = k|K| and Σβ² = |K|², with 1 ≤ β ≤ 2, admit only |K| + |H| ∈ {6, 8}.
    - Order 15: the general search gives UNSAT (1211 s). By the β identities only
      |K| ∈ {5, 6} were possible.
    - Order 21 (k = 3, degrees {3, 7}), by hand: the β identities force
      n₂ = −K² + 15K − 63 < 0.
    - Orders 2p and prime orders, by hand: for prime N, kD = N forces k = 1. For N = 2p, only
      degrees {2, p} occur, and the β identities give |K| + |H| ∈ {6, 8}.
  - **Consequence: every finite weak central groupoid of order ≤ 23 has order n² or 2n².**
    - Orders 3, 5, 6 and 7 come from the exhaustive enumeration.
    - Orders 10–15, 17, 19, 21, 22 and 23 are covered above.
    - Order 20, k = 4: the β identities force (|K|,|H|) = (4,16) with β ≡ 1, which the
      two-degree search (4,1) excludes.
    - Order 20, k = 2: the tiling inequalities force |H| = 4 and |K| ∈ {2, 3}. The general search
      `sat/gen_deg5.py` assumes no quotient structure. It fixes the degrees of K and H and runs
      each forced K×K table: one table for |K| = 2 and three for |K| = 3 (`sat/ktables.py`).
      All four are UNSAT, in 55, 9, 5 and 4 s.
- *Counting lemmas (proved).* For every x ∈ M:
  - K·x = I(x) ∩ H, and u ↦ ux has fibres T⁻(w). Hence Σ_{w∈I(x)∩H} γ_w = |K|.
  - Dually, x·K = O(x) ∩ H and Σ_{w∈O(x)∩H} β_w = |K|.
  - Further, |H| ≤ k|K| (every β_w ≥ 1 and Σβ = k|K|), |H| ≤ |K|² (H = K·K), and
    |K|k² ≤ |H|².
- *Base case, structure.* Suppose Cg(K×K) has exactly two classes U ⊇ K and V ⊇ H.
  - V-degrees are even, and tight edges alternate between U and V.
  - So every degree in U is N/δ for some degree δ in V.
  - Together with Σ_U d = ½ Σ_V d and the lemmas above, this leaves only finitely many degree
    patterns for each N (`sat/basepats2.py`).
  - For N = 20 and N = 28 no pattern survives, so the base case is impossible by counting alone.
    At N = 20 the identity forces |H| = 10 − |K|, which contradicts |H| ≤ min(2|K|, |K|²)
    unless |K| = 4 = k², and that forces U = K.
  - For N = 24 the surviving patterns were checked by SAT with all proved constraints
    (`sat/homT_abl.py`).
    - k = 2: all 178 patterns have no model.
    - k = 3: all 14 patterns have no model. The two hard ones need extra structure.
      - (|K|,|H|) = (3,9): |H| = k|K| = |K|² forces β ≡ γ ≡ 1, so K×K → H is a bijection.
        Fixing that table (without loss of generality) gives UNSAT in 5 s.
      - (|K|,|H|) = (4,8): Σγβ = 16, Σγ = Σβ = 12 over 8 rectangles give Σ(γ−1)(β−1) = 0.
        So every rectangle T⁻(w)×T(w) is a domino: one horizontal domino per row and one
        vertical domino per column. Up to relabelling K there is a single such table
        (`sat/dominoes.py`), and fixing it gives UNSAT in 0.8 s.
    - So the base case is impossible at N = 20, 24 and 28.
  - *Order 24 over T×T with class sizes (8,8,4,4).* Divisibility forces V-degrees in {6, 12}. The
    edge identity then forces |K| = 3 and |H| = 5, and SAT gives UNSAT. The other class-size
    patterns over T×T are excluded by divisibility: (10,10,2,2) forces V ⊆ H, hence U = K.
    For (6,6,6,6) the submagma U ∪ V would have order 12.
  - *Divisibility lemma (proved).* For v ∈ V (the class of H), the fibres of L_v lie in
    classes. Hence N/d(v) divides every class size.
- *Tiling inequalities (proved).* The rectangles T⁻(w)×T(w), w ∈ H, tile K×K. Each row and
  each column of K×K meets exactly k of them, and Σγ = Σβ = k|K|. Hence
  Σ(γ−1)(β−1) = |K|² − 2k|K| + |H|. This sum lies between 0 and (k−1)(k|K| − |H|). So
  - |K|(2k − |K|) ≤ |H| ≤ |K|(k+1) − |K|²/k.
  - With |H| ≤ |K|² this gives |K| ≥ k.
  - For k = 2 the only bad configurations are (|K|,|H|) = (2,4) and (3,4), both with |H| = k².
- *Minimal counterexample (proved reduction).* Let M be a smallest weak central groupoid with
  |K| < k², and let S = ⟨K⟩.
  - Every x ∈ S has |x·S| ≥ |x·I(u)| = k, so S has minimum degree k.
  - If S ≠ M, then S satisfies the full structure theorem by minimality.
  - Since S is generated by K_S ⊇ K, the structure theorem makes S central or S = K_S ⊔ H_S
    with |K_S| = |H_S| = k².
  - Then K_S = O(u)·I(u) for every u ∈ K (the set of good midpoints of the M-cells), and K_S ⊋ K.
  - Every x ∈ K_S ∖ K has all its tight out-neighbours in H_S ∖ H, by T(x) ⊆ x·I(u) = O_S(x).
  - There are no S-edges between K and H_S ∖ H.
  - For x ∈ K_S ∖ K, every row of x coming from an in-neighbour in S contains O_S(x). So the
    rows that cut O_S(x) down to T(x) come from in-neighbours outside S.
  - So a minimal counterexample is either generated by K (then |Q| ≤ 2, the base case) or has
    this form, with K ⊊ K_S and rows from outside S.
  - *If S ≠ M and |H| = k², this is impossible.* K ⊆ K_S gives H = K·K ⊆ H_S, and
    |H_S| = k² then forces H = H_S. For x ∈ K_S, every tight out-neighbour lies in
    x·I(u) ⊆ O_S(x) ⊆ H_S = H, so d(x) = N/D = k. Hence K_S ⊆ K and |K| = k².
  - **Consequence: a minimal counterexample satisfies M = ⟨K⟩ or |H| < k².**
  - For k = 2 the tiling inequalities force |H| = 4 = k². So a minimal k = 2 counterexample is
    generated by K, with |K| ∈ {2, 3} and |H| = 4.
    - When |K| = 2, M is generated by two elements and K×K → H is a bijection.
    - When |K| = 3 there are three possible K×K tables (`sat/ktables.py`).
    - These base cases are excluded up to order 28, but SAT times out at order 32.
    - *Order 24, k = 2, no structural assumption.* `sat/gen_deg7.py` is `gen_deg5.py` with a
      compact midpoint-minimality encoding (auxiliary variables gt(v, g) for d(v) > d(g)); it
      needs about 2.5 GB at order 24. With the degrees of K and H and each forced K×K table
      fixed, all four k = 2 configurations at order 24 are UNSAT (168, 24, 71 and 75 s).
    - *Ablation at order 20, |K| = 2.* Keeping only the E1485 instances x = (yx)(x(zy)) with
      y ∈ K ∪ H (`sat/gen_deg6.py`, FILT = "y<6") still gives UNSAT (20 s). With y ∈ K alone the
      solver times out after 25 minutes.

## Reformulations of the missing step, and the chain lemma

Write P(x) for "x → xw is tight for every w ∈ H" (property (TR) at x), and P*(x) for the dual
"wx → x is tight for every w ∈ H". The conjecture follows from P(x) for all x (product formula).

- *P(x) ⟺ |T(x)| = k.* For u ∈ K, the k-set x·I(u) contains T(x) (K-row lemma). If t ∈ T(x)
  then x·(tu) = t, because L_x⁻¹(t) = O(t). Hence t ↦ tu is injective on T(x), with image inside
  I(u). Consequently P(x) holds iff T(x) is a transversal of the partition
  {I(w′) : w′ ∈ I(u)} of M for every u ∈ K, iff |T(x)| = k.
- *TL (the H-rows of Γ_x agree).* Let Γ_x = {(p, r) : pr = x} ⊆ I(x) × O(x). Its row at p = ux
  (u ∈ K) is x·I(u) (Lemma 2). TL(x) means x·I(u) = x·I(u′) for all u, u′ ∈ K. The following are
  equivalent:
  - TL(x);
  - (ux)(xw) = x for all u ∈ K and w ∈ H;
  - x·((xw)u) = xw for all u ∈ K and w ∈ H, by the rotation identity;
  - w″ ↦ (xw″)·u is injective on I(u′) for all u, u′ ∈ K. That is, x·I(u′) is a transversal
    of {I(w′) : w′ ∈ I(u)}, because |x·I(u) ∩ x·I(u′)| = |(x·I(u′))·u| by Lemma 8.
  P(x) implies TL(x).
- *HP (observed, not proved).* For all p, w ∈ H, R_w maps O(p) bijectively onto I(w). The
  pentagon bijections are the special case p ∈ O(u), w ∈ I(u) with the same u ∈ K. HP holds in
  every model checked, including the twisted ones. By the dual of the TL analysis, HP is
  equivalent to the dual statement "O(u)·s = O(u′)·s for all s and u, u′ ∈ K".
- **Dual RC (proved).** For every 2-path x → r → z, R_r⁻¹(x) ⊆ R_{xz}⁻¹(x). In equational
  form this is q·((qr)(rt)) = qr. By the rotation identity (v(by) = b ⟺ (yv)b = v) it is
  equivalent to ((rt)q)(qr) = q, which is E2162. Together with RC, the rows of Γ_x are ordered
  along in-edges (a → p ⟹ row(p) ⊆ row(ax)), and its columns along out-edges
  (r → z ⟹ col(r) ⊆ col(xz)). Both versions also hold in every model checked.
  - A single RC step does not connect the H-rows of Γ_x. In most models there is no a with
    a → ux and ax = u′x. So TL does not follow from RC alone.
- **TL duality in the base case (proved).** In the H-rows × V-columns block of the table, each
  x ∈ U appears in row ux at columns x·I(u), one row for each u ∈ K. In the rows O(u), each
  column r ∈ V carries the labels O(u)·r. Matching column-sets per label is the same as matching
  label-sets per column. So TL holds on all of U iff dual-TL
  (O(u)·r = O(u′)·r) holds on all of V. Symmetrically, dual-TL on U holds iff TL on V does.
- **Chain lemma (proved).** Suppose P(y) holds for every y with d(y) < d(x), and TL fails at x,
  say p = ux and s = xw with p·s ≠ x.
  1. Put x′ = p·s. It is the good midpoint of p → x → s, so d(x′) < d(x) (Lemma 10), and
     ux′ = p.
  2. P(x′) gives T(x′) = x′·I(u) = L_p⁻¹(x′) ∋ s. So x′ → s is tight and d(s) = N/d(x′).
  3. x′w ∈ T(x′) has degree d(s), and s is a midpoint of x′ → s → w. So x′w = s = xw.
  4. Hence R_w is not injective on O(p): **HP together with P below degree d(x) implies TL at x.**
  5. Dually, the same configuration forces a failure of dual-TL at s. If P* holds below d(s),
     it yields s′ = x·(su) ∈ T(x) with t·s′ = t·s = x for t = u′x, u′ ∈ T(w).
  The chain does not close by itself: the configuration it produces is consistent with TL
  failing at x.

## The Degree-3 Lemma (k = 2, |K| = 2): proved for every order

**Lemma.** Let M be a finite weak central groupoid with minimum degree k = 2 and exactly two
minimum-degree elements, K = {a, b}. Write A = aa, B = ab, C = ba, E = bb, so H = {A, B, C, E}.
Then no element of M has degree 3.

*Setup (all proved earlier).*
- K×K → H is a bijection, β ≡ γ ≡ 1, and T(A) = T(C) = {a}, T(B) = T(E) = {b}.
- For every y: ay ∈ {A, B}, by ∈ {C, E}, ya ∈ {A, C} and yb ∈ {B, E}.
- O(A) = {y : ay = A}, and similarly for B, C, E. I(A) = {y : ya = A}, and similarly.
- Rows of H have fibres of size 2. Lemma 2 gives |w·I(y)| = N/d(yw) exactly.
- The table bits: L_a is a bijection I(a) = {A, C} → {A, B}, giving a bit α with
  (aA, aC) = (A, B) when α = 0 and (B, A) when α = 1. Likewise α′ for a on I(b), β for b on
  I(a), and β′ for b on I(b).
- Tightness then fixes the H×K values. For example (aw)·a = w for w ∈ I(a).

*Step 1: shape.*
- Let d(x) = 3. Then O(x) ∩ H = x·K has 2 elements. T(x) ≠ ∅ and T(x) ∩ H = ∅, so
  O(x) = {xa, xb, v} with v tight and d(v) = N/3. Dually I(x) = {ax, bx, v′}.
- In Γ_x the H-rows ax and bx each have exactly 2 x-cells, one of them in column v. The H-columns
  xa and xb each have 2 x-cells, one of them in row v′. Every other cell carries a label of
  degree < 3, so a label in K.
- So the 2×2 block (K·x) × (x·K) has a permutation of x-cells. An x-cell needs T(p) ≠ T⁻(r), and
  a K-cell needs T(p) = T⁻(r). This leaves four types for (ax, bx, xa, xb):
  - (A, E, C, B), with x = AC = EB;
  - (B, C, A, E), with x = BA = CE;
  - (A, E, A, E), with x = AE = EA;
  - (B, C, C, B), with x = BB = CC.

*Step 2: quadrants.*
- RC and dual RC (rows ordered along in-edges, columns along out-edges) give
  L_x⁻¹(xa) ⊆ O(xa) ∖ O(xb) and L_x⁻¹(xb) ⊆ O(xb) ∖ O(xa).
- Hence O(v) = L_x⁻¹(v) ⊇ Q_AE ∪ Q_BC, where Q_PQ = {y : ay = P, by = Q}. Dually
  I(v′) ⊇ {y : (ya, yb) ∈ {(A, E), (C, B)}}.
- O(v) contains exactly one element of {A, C} and one of {B, E}. So α = β and α′ = β′.
  Dually α = α′. Write ε for the common bit.
- In every type, x itself lies in Q_AE ∪ Q_BC and in the dual set. So v → x and x → v′, which
  forces v′ = v. Hence I(x) = K·x ∪ {v}, O(x) = x·K ∪ {v}, and x → v → x are both tight.

*Step 3: contradictions.*
- For fixed type and ε, every value x·w (w ∈ H) is forced by L_x⁻¹(xa) ⊆ O(xa) ∖ O(xb). Hence
  va and vb are forced too.
- Lemma 2 for the pairs (w, x) with w ∈ K·x then gives |w·I(x)| = N/d(xw) ∈ {2, 3}. The other
  inputs are T(v) ⊆ v·I(u), and uniqueness of the minimum-degree midpoint of (v, x), which forces
  vx = v whenever O(v) ∩ I(x) ∩ H has 0 or 2 elements.
- The eight cases:
  - AC=EB, ε=0: L_C⁻¹(A) ⊇ {a, AE, x}, three distinct elements in a fibre of size 2.
  - AC=EB, ε=1: vx = v, but L_v⁻¹(A) = A·I(x) ∋ x forces vx = A.
  - AE=EA, ε=0: A·I(x) = {a, x} must have N/d(v) = 3 elements.
  - AE=EA, ε=1: x ∈ T(v) ⊆ {vA, vC} forces vA = x. But L_v⁻¹(v) = v·I(x) = {vA, vE, x} has 3
    distinct elements.
  - BB=CC, ε=0: v·I(x) = {x} must have 3 elements.
  - BB=CC, ε=1: B·I(x) = {x, b} must have 3 elements.
  - BA=CE, ε=0: L_v⁻¹(B) = B·I(x) ∋ x forces vx = B ≠ v.
  - BA=CE, ε=1: B·I(x) = {BB, b, x} has 3 elements, but L_E⁻¹(B) has 2. ∎

**Degree-3 Lemma for |K| = 3 (proved, short).** Let k = 2 and |K| = 3, with K = {a, b, c}. The
K×K table is one of the three in `sat/kt_3_4.txt`, with H = {h₀, h₁, h₂, h₃}. Then no element has
degree 3.

*Shape.* As in Step 1 above, |x·K| = |K·x| = 2, and O(x) = x·K ∪ {v}, I(x) = K·x ∪ {v′}. The
2×2 block (K·x) × (x·K) of I(x) × O(x) has exactly one x-cell in each row and each column. A
cell (p, r) is an x-cell exactly when T(p) ∩ T⁻(r) = ∅. So the two rows must have different
"T-patterns", and so must the two columns.

*The three tables.*
- **Table 1** (rows 001/223/001): L_a = L_c and R_a = R_b. Only rows with T = {c} (h₁, h₃) and
  columns with T⁻ = {b} (h₂, h₃) can carry x-cells. That forces K·x = {h₁, h₃} and
  x·K = {h₂, h₃}. But then T(p) ∩ T⁻(r) = ∅ for all four cells, so no K-cell exists.
- **Table 2** (001/223/003): R_a = R_b, and Σ_{w∈K·x} γ_w = 3 forces K·x = {h₀, h₂} or
  {h₁, h₃}. In both cases the two rows have the same T-set ({a, b} or {c}). So each column is
  all x-cells or all K-cells.
- **Table 3** (001/232/232): L_b = L_c, and Σ_{w∈x·K} β_w = 3 forces x·K = {h₀, h₁} or
  {h₂, h₃}. In both cases the two columns have the same T⁻-set ({a} or {b, c}).
∎

So for k = 2 and |K| < 4 no element has degree 3.

*Consequence for |K| = 3.* |x·K| = 3 would need three H-elements with β = 1. Each table has only
two (h₁ and h₃), so |x·K| = 2 for every x. Hence every degree-4 element is painter-minimal, with
|T(x)| = |T⁻(x)| = 2 = k and an all-K-labelled H-block. This is the same clone-like structure as
for |K| = 2. **So for k = 2 the whole question reduces to excluding degree-4 clone-like elements**
(in the base case they are the minimal elements of U ∖ K).

**Corollary (degree-4 elements are clones; proved).** In the same setting, let d(x) = 4.
- Degree 3 does not occur, so every label in I(x) × O(x) other than x has degree 2, i.e. lies
  in K.
- Hence T(x) = O(x) ∖ H and T⁻(x) = I(x) ∖ H, both of size 2 = k, so P(x) holds.
- Also K·x = K·t and x·K = t·K for a single t ∈ K. So x is a *clone* of t: say
  (ax, bx, xa, xb) = (A, C, A, B) when t = a.
- Then O(x) = {A, B, v₁, v₂} and I(x) = {A, C, w₁, w₂}, where v₁ = xA, v₂ = xC, w₁ = Ax and
  w₂ = Bx all have degree N/4.
- L_A⁻¹(x) = L_C⁻¹(x) = {v₁, v₂} and R_A⁻¹(x) = R_B⁻¹(x) = {w₁, w₂}.
- Lemma 2 gives L_{v₁}⁻¹(A) = {a, AC, Aw₁, Aw₂} and R_{w₁}⁻¹(A) = {a, BA, v₁A, v₂A}, each with 4
  distinct elements.
- If {v₁, v₂} ∩ {w₁, w₂} = ∅, then xx = A, and x·wᵢ = σ(wᵢ), σ(wᵢ)·x = wᵢ for a bijection
  σ : {w₁, w₂} → {v₁, v₂}.
- If both vᵢ coincide with wⱼ's, then (x, x) has two minimum-degree midpoints, a contradiction.

- *Refinement (proved).* R_x⁻¹(A) ⊆ R_a⁻¹(A) and L_x⁻¹(A) ⊆ L_a⁻¹(A), and likewise for the other
  H-values. So y·x ∈ H implies y·x = y·a, and x·y ∈ H implies x·y = a·y. The remaining fibres
  are the tight sets I(wᵢ) and O(vⱼ).
- *The sets Y and Z (proved in the disjoint case).* Put Y = {y : yx ∈ H} and
  Z = {z : xz ∈ H}, each of size N/2.
  - If {v₁, v₂} ∩ {w₁, w₂} = ∅, there are no edges from Z to Y: by Lemma 2, x·I(y) = T(x) for
    y ∈ Y.
  - a, b and x lie in Y ∩ Z, and H lies outside Y ∪ Z.
- *Observed in every model.* For clones of degree 2k:
  - Y and Z are unions of Cg(K×K)-classes, and Y = Z except in the twisted model;
  - z ↦ [z ∈ Z] is a homomorphism onto T, except in the twisted model;
  - xx is the unique common tight neighbour (case (b)). Only the twisted model has xx ∈ H.
  In the base case, "Z is a union of classes" would give Z = U, hence O(v₁) ⊆ V. That is
  impossible, since every element of V has out-neighbours in U. But that statement is
  equivalent to "no clone lies in U", so it is not an independent route.

- *Case (b) local structure (proved).* If {v₁, v₂} ∩ {w₁, w₂} = {c}, then:
  - xx = c, cc = x and xc = cx = A;
  - xA = Ax = c and Ac = cA = x;
  - the other tight neighbours satisfy xC = v₂, Bx = w₂, x·w₂ = B and v₂·x = C.
  This is exactly how degree-2k clones behave in genuine models.
- *SAT cores.* At order 24 the clone configuration is UNSAT in 5–12 s. Even after trimming, its
  unsatisfiable core has 234 (x, y)-instance groups, 167 of which involve unnamed elements. So
  unlike degree 3, the clone contradiction is global.
- *Equivalent forms of the crux.* All of the following are equivalent, in the base case, to "no
  clone-like element lies in U":
  - "Z is a union of Cg(K×K)-classes";
  - "U ⊆ Z";
  - "w·U ⊆ H for w = uu". With the band injectivity a ↦ (wa, aw), this would give
    |U| ≤ |w·K|·|K·w| ≤ |K|².
  None of them is an independent route. For clones in genuine models, Cg(a, x) has no uniform
  shape.
- *Number theory.* Degree 3 is excluded, so in the base case the minimal degree in U ∖ K is 4.
  Its tight partners have even degree N/4, so 8 | N.
  - If every element of U ∖ K had degree 4, the edge identity would give c² − 12c + 16 = 0,
    which has no integer root. So a counterexample also needs elements of degree > 4 in U ∖ K.
  - Counting with all the Hall-type constraints still leaves every order N ≥ 32 with 8 | N
    (`k2count/pats3.py`).

Clones do occur in genuine models (C4 × T × T has twelve, of degrees 4 and 8). So excluding them
must use |K| = 2; SAT does so at orders 16, 24 and 32.

This is the first piece of an order-independent treatment of k = 2. In the base case, the
minimal degree in U ∖ K is 3 or 4. The degree-4 case (a "clone" x of an element of K, with
|T(x)| = 2) and the |K| = 3 configurations remain. By SAT they die at every order tried.

## Faster SAT encoding and order-independence experiments

- **No weak central groupoid of order 24 (now complete).** Every smaller order is excluded, so
  a model of order 24 would be a minimal counterexample. It would then either be generated by K
  (the base case, already excluded at order 24 for every k) or have |H| < k².
  - k = 2: all four configurations are UNSAT with no structural assumption (`gen_deg8`: 7.9,
    4.2, 2.6 and 4.4 s).
  - k = 3 with |H| < 9:
    - (|K|,|H|) = (5,7) admits no K×K table at all (`ktables2.py`).
    - (4,8) is UNSAT with its unique table (17 s).
    - (5,8), (6,8) and (7,8) are UNSAT with the table left free for the solver (229, 191 and
      179 s).
    - For the record, (3,9) and (4,10) are also UNSAT (112 s and 2 s).
  - k = 4: degrees are {4, 6}, so M = K ⊔ H is a two-degree model.
    - *β = γ in two-degree models (proved).* For w ∈ H, count the K-labelled cells of
      (I(w) ∩ H) × (O(w) ∩ H) in two ways. Each such cell carries a label of degree < D, so a
      label in K. Each H-row of I(w) × O(w) contains exactly D − k of them, and so does each
      H-column. Hence (D − γ_w)(D − k) = (D − β_w)(D − k), so β_w = γ_w.
    - Then Σβ² = Σβγ = |K|² and Σβ = k|K|. Cauchy–Schwarz gives |H| ≥ k² for every two-degree
      model.
    - So a minimal counterexample of this kind is the base case, which forces N = 2k² = 32 ≠ 24.
- **Order 27** is excluded by tiling alone. Its only possible k is 3, with degrees {3, 9}, and
  |K| + |H| = 27 contradicts |H| ≤ |K|(k+1) − |K|²/k.
- **Consequence: every finite weak central groupoid of order ≤ 27 has order n² or 2n².**
  Orders 25 = 5² and 26 = 2·13 (the 2p argument) are covered by earlier results.
- **k = 2 at larger orders.** With `gen_deg8` and no structural assumption, all four k = 2
  configurations ((|K|,|H|) = (2,4) and the three (3,4) tables) are UNSAT at every even order
  24–48 (`sat/k2_n4.out`, `sat/k2_n4b.out`). The slowest run is 414 s, at order 48 with
  |K| = 2. Together with the orders ≤ 23 above: **a weak central groupoid with minimum degree 2
  and order < 50 has exactly k² = 4 minimum-degree elements, so its order is 4·2^a.**
  - A base-case-restricted encoding (`sat/gen_deg9.py`, BASE=1) saves only about 30% of the
    clauses, so order 56 would need about 6 GB.
  - Minimal k = 2 counterexamples need 8 | N, so the next open orders are 56, 72, 80, …
- *Forcing a degree.* In the |K| = 2 configuration, an element of degree 3 is refuted almost
  instantly (0.0 / 0.5 / 1.3 s at orders 12 / 24 / 36). An element of degree 4 is refuted more
  slowly (0.2 / 9 / 84 s). By hand, a degree-3 element x has one of four H-signatures
  (ax, bx, xa, xb). In the signature (aa, bb, aa, bb), x = (aa)(bb) = (bb)(aa).

- `sat/gen_deg8.py` encodes E1485 with O(N⁴) clauses instead of O(N⁵). An auxiliary variable
  B(x, y, s) is forced true when q → y and xq = s, and B(x, y, s) ∧ yx = p forces ps = x. This
  is equisatisfiable. Order 20, |K| = 2 now takes 3.7 s (0.7 M clauses) instead of 55 s (8 M).
  Order 32 needs about 4 M clauses.
- *Ablation.* At order 20 the |K| = 2 configuration stays UNSAT (10.6 s) with midpoint
  minimality, the tight-path rules and Cor. 5 all switched off. Only E1485, uniform fibres
  (Theorem 4), the degree range, and the K/H configuration are needed. The contradiction is
  therefore algebra plus counting.
- *First-order relaxation.* Stated as universal first-order axioms with Skolem functions, the
  |K| = 2 configuration has an 8-element model if "only a and b have degree 2" is omitted. With
  that axiom, and with the homomorphism onto T added, z3 returns unknown. This fits the
  completion property of the ETP blueprint (Prop. 12.5): infinite models are very flexible, so a
  proof must use finiteness.
- *Counting alone, |K| = 2 base case.* With U′ = U ∖ K, the painter analysis of a
  minimal-degree x ∈ U′ shows the following. Every cell of I(x) × O(x) is labelled x or an
  element of K, and T(x) = O(x) ∖ H, so d(x) ∈ {3, 4}. With tight alternation, parity and the
  edge identity this kills orders 16, 20, 28, 44, 52, …, but not all orders (`k2count/pats.py`).
- *Painter structure without E1485.* That is: uniform fibres, plus "pr is the unique
  minimum-degree midpoint". It has models at orders 6 and 12 with k = 1, and at order 12 with
  k = 3. So E1485 is genuinely needed (`sonly/sonly.py`).

## Lean

- `lean/Wcg/Basic.lean` is checked with Lean 4.33.1 and Mathlib. It contains:
  - the dual law;
  - y ∈ xG ⟺ x ∈ Gy;
  - the rotation identity and its mirror;
  - the common-neighbour lemma and its mirror;
  - Mehta's fibre bijection;
  - Theorem 4 (`WCG.degree_uniform`).
- `lean/Wcg/K1Eq.lean` checks every equational lemma used in Theorem 9: KS, T1, T4, T5, T6, J1,
  J2, and ASSOC from twisted commutativity. Each step replays one step of the completion prover's
  derivation, with the parent instances written out explicitly.
- `lean/Wcg/Count.lean` proves the counting lemma: a finite join-semilattice with bottom, in
  which every translation has equal-size fibres, has 2^m elements.
- `lean/Wcg/K1Theorem.lean` proves **Theorem 9**:
  `WCG.card_eq_two_pow_of_outdeg_one : (outN u).card = 1 → ∃ m, Fintype.card G = 2 ^ m`. It
  depends only on `propext`, `Classical.choice` and `Quot.sound`.

## Computer checks

The models checked are the following.
- All models of size ≤ 8, up to the least-number heuristic, from `search/wcg/enum.c`; there are
  none of sizes 3, 5, 6 or 7.
- Random models of size 16 that have a homomorphism onto T (`enum3.c`, fibre option).
- The 32-element twisted model.

In every one of them, with k = min d and D = max d, the following hold:

| property | holds |
|---|---|
| Theorem 4 (in = out degree, uniform fibres) | yes (proved) |
| k·D = N, and the vertices of degree k number exactly k² | yes |
| every degree is k·2^j, and d(u)d(v)/N is a power of 2 on every edge | yes |
| every vertex has exactly k out- and k in-neighbours of degree D | yes |
| the rows {L_a⁻¹(v) : a ∈ I(v)} are closed under intersection, so every vertex has a tight out-edge and a tight in-edge | yes |
| x is determined by (O(x), I(x)) | yes |
| M has a homomorphism onto T | yes, except the twisted 32-element model |
| each vertex has exactly k tight out-neighbours (d(x)d(y) = N); the tight 2-step images partition M into blocks of size k² | yes (`tight2.py`) |
| these blocks form a congruence whose quotient has minimum degree 1 | yes (`tquot.py`) |
| for k = 1: O(x) ∩ I(y) = O(h·(xy)) | yes (`m1.py`) |

The last two rows reduce the conjecture to Theorem 9: if the tight blocks always form such a
congruence, then N = k²·|M/∼| = k²·2^a.

Together these say N = 2^a·k², which is n² or 2n². The missing step is a proof that the "levels"
d(x)/k always form a Boolean pattern. In the twisted model they do so without any homomorphism
onto T.

## Files

- `search/wcg/enum.c` and `search/wcg/enum3.c`: model enumerators. `enum3.c` has an optional
  constraint forcing a homomorphism onto T.
- `search/wcg/*.py`: the structural checks above.
- `search/wcg/models8.txt` and `search/wcg/models16_sample.txt`: model tables, one row-major
  table per line, row a and column b holding a·b.
