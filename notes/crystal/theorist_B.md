# Crystal uniqueness: theorist B report (angle: structure of the families)

## 0. Status

**I did not find a full proof.** No counterexample either; the lead's search shows none for n+1 <= 10^36.

What this file gives, all with complete elementary proofs:

1. **Structure of the families (Part I).** Every crystal pair sits in a chain built from one integer sequence e_k. Its partial quotients alternate 1, w (a continued-fraction convergent sequence). The sequence gives exact factorizations of a+1, a-1, b+1, b-1 and of n+1. It also proves R2 (the lead's (a+b) | (ab+1)) directly. The proof shows that **the hypothesis "n odd" is redundant**: every pair with (a+1)(b+1) | (a+b)^2 and a, b > 1 has a and b odd.
2. **Theorem A (Part II).** Two crystal decompositions of the same n whose parameters w, w' have the **same squarefree part** (that is, ww' is a perfect square) are equal. The proof is short: an algebraic identity, the gap between consecutive squares, and the bound w <= T/2+1. It formalizes easily.
3. **Shape of a hypothetical collision (Part III).** Label it so that w > w'. Then T < T', a < c < d < b, i < i', i' >= 2, w' >= 4, and sqf(w) != sqf(w').
4. **Equivalent formulations (Part IV)** that may be easier to formalize, among them: (Y,Z) -> X(X^2-1)(2XY-1)/Z is injective on the pairs with YZ | Y^2+Z^2-1.
5. **Why the remaining case looks out of reach for elementary methods (Part V).** This part has proofs, numerical evidence, and a parametrization of all "pronic coincidences" w T(T-1) = w' T'(T'-1).
6. **Small extra results (Part VI).** Facts about the w = 4 family, and one infinite sub-case removed by a congruence on a Pell sequence. They show what congruences can and cannot do.

**Notation.** A crystal pair is (a,b) with 1 < a < b and (a+1)(b+1) | (a+b)^2 (a = b is impossible, see Lemma 4). The parameter is w = (a+b)^2/((a+1)(b+1)). We write n = ab, m = n+1, u = m/(a+b) and T = u+1. The lead's T = t_{i+1} is the same T.

---

## Part I. Structure of the families

Fix an integer w >= 3. Put omega_k = w for even k and omega_k = 1 for odd k. So omega_k * omega_{k+1} = w and omega_{k+2} = omega_k.

- e_0 = 0, e_1 = 1, e_{k+1} = omega_k e_k - e_{k-1}. The values are 0, 1, 1, w-1, w-2, w^2-3w+1, (w-1)(w-3), ...
  (e_{2r} = B_r with B_0 = 0, B_1 = 1, B_{r+1} = (w-2)B_r - B_{r-1}, and e_{2r+1} = B_r + B_{r+1}.)
- c_0 = 1, c_1 = 2w-1, c_{k+1} = (w-2)c_k - c_{k-1} + w (the lead's c).
- p_k = e_k e_{k+1}, so t_k = 2p_k is the lead's t.

**Lemma 1 (two invariants).** For all k >= 0:
 (a) N_k := omega_k e_k^2 - w e_k e_{k+1} + omega_{k+1} e_{k+1}^2 = 1;
 (b) C_k := e_{k+1}e_{k+2} - e_k e_{k+3} = 1.

*Proof.* (a) N_0 = omega_1 = 1. Then
N_{k+1} - N_k = omega_k(e_{k+2}^2 - e_k^2) - w e_{k+1}(e_{k+2} - e_k) = (e_{k+2}-e_k)[omega_k(e_{k+2}+e_k) - w e_{k+1}].
The bracket is omega_k omega_{k+1} e_{k+1} - w e_{k+1} = 0, because e_{k+2} + e_k = omega_{k+1}e_{k+1}.
(b) C_0 = e_1e_2 - e_0e_3 = 1. Substitute e_{k+3} = omega_k e_{k+2} - e_{k+1}. This gives C_k = e_{k+2}(e_{k+1} - omega_k e_k) + e_k e_{k+1} = -e_{k+2}e_{k-1} + e_ke_{k+1} = C_{k-1}. []

**Lemma 2 (components).** For all k >= 0: c_k = 2 omega_{k+1} e_{k+1}^2 - 1 and c_k - 1 = 2 omega_k e_k e_{k+2}.

*Proof.* Use induction. The cases k = 0, 1 give 1 and 2w-1. Assume the formula for k-1 and k. Expand the target 2 omega_k e_{k+2}^2 - 1 with e_{k+2} = omega_{k+1}e_{k+1} - e_k and subtract (w-2)c_k - c_{k-1} + w. The difference is exactly 4(N_k - 1) = 0. For the second formula: c_k - 1 = 2(omega_{k+1}e_{k+1}^2 - 1) = 2(w e_ke_{k+1} - omega_k e_k^2) by Lemma 1(a), and this equals 2 omega_k e_k(omega_{k+1}e_{k+1} - e_k) = 2 omega_k e_k e_{k+2}. []

**Lemma 3 (the data of one crystal).** For i >= 0 put P = p_{i+1} = e_{i+1}e_{i+2} and T = 2P. Then
- c_i + c_{i+1} = wT,
- c_i c_{i+1} + 1 = wT(T-1), so u = T-1 and m = wT(T-1),
- (c_i+1)(c_{i+1}+1) = wT^2,
- (c_i-1)(c_{i+1}-1) = wT(T-2).

In the e-notation, with (E0,E1,E2,E3) = (e_i,...,e_{i+3}), s1 = E0+E2 and s2 = E1+E3:
- a+1 = 2E1 s1, a-1 = 2E0 s2, b+1 = 2E2 s2, b-1 = 2E3 s1,
- E1E2 - E0E3 = 1, E1 | s1, E2 | s2, s1 s2 = w E1E2,
- m = 2 s1 s2 (E1E2 + E0E3).

*Proof.* Lemma 1(a) at index i+1 says omega_{i+1}e_{i+1}^2 + omega_{i+2}e_{i+2}^2 = 1 + wP. With Lemma 2, the sum is 2(1+wP) - 2 = 2wP. The product plus 1 is 4wP^2 - 2(1+wP) + 2 = 2wP(2P-1). The other two identities follow from these, using Lemma 1(b): e_ie_{i+3} = P-1. The e-forms are Lemma 2 rewritten with e_k + e_{k+2} = omega_{k+1}e_{k+1}. []

This re-proves R2: (a+b) | (ab+1), and the quotient u satisfies u+1 = T | a+b. It does not rely on the lead's sigma_i argument.

**Lemma 4 (every crystal pair lies in a family; parity).** Let a, b be integers with 2 <= a <= b and (a+1)(b+1) | (a+b)^2, and put w = (a+b)^2/((a+1)(b+1)). Then w >= 3, a < b, and (a,b) = (c_i, c_{i+1}) for some i >= 1. For w = 3 the only pair is (5,7). **In particular a and b are odd**, so "n odd" is implied by the other hypotheses.

*Proof.* Let Q(z) = (a+z)^2 - w(a+1)(z+1). The roots of Q are b and b* = (w-2)a + w - b, with b·b* = a^2 - w(a+1).
- b* < a, because b·b* < a^2 <= ab.
- b* >= 1. If b* = 0, then (a+1) | a^2, which is impossible. If b* <= -1, then (a+b*)^2 = w(a+1)(b*+1) <= 0. This forces b* = -1 and a = 1, contradicting a >= 2.

So (b*, a) is a solution with the same w and a smaller first entry. Iterate. The first entry reaches 1, and then the pair is (1, 2w-1). Reading the chain upward gives x_{k+1} = (w-2)x_k + w - x_{k-1} from (x_0, x_1) = (1, 2w-1), so x_k = c_k. The chain is strictly increasing. (a = b is impossible: (a+1)^2 | 4a^2 gives a+1 | 2, so a = 1.)
- w = 1 gives c_1 = 1 = c_0, not increasing. w = 2 gives c_2 = 1 < c_1. So w >= 3.
- For w = 3, c_3 = 5 < c_2 = 7, so i = 1.

Parity: c_0 and c_1 are odd. Modulo 2, c_{k+1} ≡ w(c_k+1) + c_{k-1} ≡ c_{k-1}. []

**Lemma 5 (monotonicity).**
- p_0 = 0, p_1 = 1, p_{k+1} = (w-2)p_k - p_{k-1} + 1.
- p_2 = w-1 and p_3 = (w-1)(w-2).
- For w >= 4, p_k is strictly increasing in k.
- For each fixed k >= 2, p_k(w) is strictly increasing in w >= 3.

*Proof.* Recurrence: p_{k+1} + p_{k-1} = e_{k+1}e_{k+2} + e_{k-1}e_k. Substitute e_{k+2} = omega_{k+1}e_{k+1} - e_k and e_{k-1} = omega_k e_k - e_{k+1}. The sum becomes (omega_{k+1}e_{k+1}^2 + omega_k e_k^2) - 2e_ke_{k+1}, which is (w-2)p_k + 1 by Lemma 1(a).

In k: p_{k+1} - p_k = (w-3)p_k - p_{k-1} + 1 >= p_k - p_{k-1} + 1 > 0, by induction.

In w: put D_k = p_k(w+1) - p_k(w). Then D_{k+1} = (w-2)D_k - D_{k-1} + p_k(w+1), with D_0 = D_1 = 0 and D_2 = 1.
- For w >= 4: D_{k+1} - D_k >= D_k - D_{k-1} + p_k(w+1) > 0.
- For w = 3: D_{k+1} - D_k = p_k(4) - D_{k-1} > 0, since 0 <= p(3) and D_{k-1} <= p_{k-1}(4) < p_k(4). []

**Lemma 6 (w is small compared with T).** Every crystal pair satisfies w <= T/2 + 1, with equality iff i = 1. If i >= 2, then T >= 2(w-1)(w-2). In particular **w < 4T**.

*Proof.* {a+1, b+1} = {2X^2, 2wY^2}, where X is the odd-indexed and Y the even-indexed of e_{i+1}, e_{i+2}. By Lemma 1, X^2 - wXY + wY^2 = 1, so wY(X-Y) = X^2 - 1 with 1 <= Y < X (since e_{2r+1} = e_{2r} + e_{2r+2}). Two positive integers with sum X have product at least X-1, so Y(X-Y) >= X-1 and w <= X+1 <= XY + 1 = P + 1 = T/2 + 1. Equality forces Y = 1, which is i = 1. The bound for i >= 2 follows from Lemma 5: P >= p_3. []

(Another route to w < 4T that avoids Lemma 5: (a+b) | a^2-1 gives b <= a^2-a-1, hence (a+b)^3 <= 4a^2b^2, hence w^2 < (a+b)^4/(ab)^2 <= 4(a+b) = 4wT.)

---

## Part II. Theorem A: same square class gives no collision

**Lemma A (pronic coincidences inside one square class).** Let w > w' >= 1 and T, T' >= 2 be integers with wT(T-1) = w'T'(T'-1) =: m, and suppose ww' is a perfect square. Then T < T' and **w >= 4T'**.

*Proof.*
1. T(T-1) = m/w < m/w' = T'(T'-1), so T < T'.
2. Since ww' is a square, w and w' have the same squarefree part kappa: w = kappa s^2 and w' = kappa s'^2 with s > s' >= 1. (Write w = kappa s^2 with kappa squarefree. Then kappa w' is a square. For every prime l | kappa, v_l(w') is odd, so kappa | w', and w'/kappa has even valuations.)
3. **Algebra:** 4m + w = w(2T-1)^2 = kappa A^2 with A = s(2T-1), and 4m + w' = kappa A'^2 with A' = s'(2T'-1). Subtracting gives A^2 - A'^2 = s^2 - s'^2 > 0.
4. **Gap between squares:** A > A' implies A^2 - A'^2 >= 2A' + 1. So s^2 > s^2 - s'^2 >= 2s'(2T'-1) + 1 >= 4T' - 1. Hence s^2 >= 4T', and w = kappa s^2 >= 4T'. []

**Theorem A.** Let n = ab = cd be two crystal decompositions with parameters w = w(a,b) and w' = w(c,d). If ww' is a perfect square (equivalently, sqf(w) = sqf(w')), then {a,b} = {c,d}.

*Proof.* By Lemmas 3 and 4, m = wT(T-1) = w'T'(T'-1).
- If w = w', then T = T', so a+b = wT = c+d. Together with ab = cd this gives {a,b} = {c,d}.
- If w > w', Lemma A gives w >= 4T' > 4T, which contradicts Lemma 6 (w < 4T). []

**Which steps are which.**
- Pure algebra: the identity 4m + w = w(2T-1)^2, and m = wT(T-1) (Lemma 3).
- Divisibility and valuations: the squarefree decomposition.
- Size: the gap between consecutive squares, and w < 4T.

Admissibility (the square condition D) of the second decomposition is never used. Only m = w'T'(T'-1) is needed.

**Corollaries.**
- No collision between two families with square parameter (w, w' in {4, 9, 16, ...}).
- No collision between families w and k^2 w.
- For a given n, the parameters of distinct crystal decompositions have pairwise distinct squarefree parts.

Every crystal decomposition has w(w+4m) = (w(2T-1))^2. So the conjecture is equivalent to: no m carries admissible decompositions in two different square classes.

**How I tried to break it.** I listed all pronic coincidences wT(T-1) = w'T'(T'-1) with ww' a square, w < 400 and T < 3000. There are 17, and all satisfy w >= 4T' (`verify_B.py`). I also checked Lemmas 1–6 on all crystals with n <= 10^15, about 68,000 of them (`verify_B.py`, `verify_B2.py`). Edge cases: w' = 1, 2 or 3 is allowed in Lemma A. T' = 1 means m = 0 and is excluded. s' >= 1 always holds.

---

## Part III. Shape of a hypothetical collision

**Lemma 7.** Let n = ab = cd be two different crystal decompositions with a < b, c < d and w = w(a,b) > w' = w(c,d) (w = w' is impossible by Theorem A). Let i, i' be their indices. Then:

1. T < T', u < u', and a+b > c+d. Also a < c < d < b.
2. i < i'. In particular i' >= 2: the decomposition with the smaller w is never the first member of its family.
3. w' >= 4 and w >= 5.
4. sqf(w) != sqf(w') (Theorem A).
5. g0 := gcd(T(T-1), T'(T'-1)) satisfies T'(T'-1)/g0 | w and T(T-1)/g0 | w'. Hence g0 >= T'(T'-1)/w >= 2T'(T'-1)/(T+2) > T'.

*Proof.*
1. m = wT(T-1) = w'T'(T'-1) gives T < T'. Then a+b = m/u > m/u' = c+d. With equal products, the pair with the larger sum is more spread out.
2. If i >= i', then T = 2p_{i+1}(w) >= 2p_{i'+1}(w) > 2p_{i'+1}(w') = T' by Lemma 5. This contradicts (1).
3. w' = 3 gives only n = 35 = 5·7, which has no other decomposition.
5. T'(T'-1) divides wT(T-1). Its cofactor T'(T'-1)/g0 is coprime to T(T-1)/g0, so it divides w. Then use Lemma 6. []

---

## Part IV. Equivalent formulations

**(F1) Norm form.** Crystal pairs correspond bijectively to triples (w, X, Y) with w >= 3, X > Y >= 1 and X^2 - wXY + wY^2 = 1, via {a,b} = {2X^2-1, 2wY^2-1}. Then
**m = n+1 = 2wXY(2XY-1)**, a+b = 2wXY, and b-a = ±2(X^2 - wY^2).
The conjecture says this value is injective on the norm-1 points of all the forms x^2 - wxy + wy^2.

*Proof.* "Every crystal pair gives a triple" is Lemma 2 together with Lemma 1(a).
The converse is direct. Given a triple, put a = 2X^2-1 and b = 2wY^2-1. Then (a+1)(b+1) = 4wX^2Y^2 and a+b = 2(X^2+wY^2-1) = 2wXY, so (a+b)^2 = w(a+1)(b+1).
Injectivity of the correspondence: a pair determines w. Swapping the two types would need X^2 = wY'^2 and X'^2 = wY^2, which forces w to be a square s^2. Then the norm equation gives s^2(Y'^2 - sYY' + Y^2) = 1, so s = 1, which is excluded.

**(F2) Markov-type pairs.** Put Z = X - Y >= 1. Then the norm equation reads w·YZ = (Y+Z)^2 - 1, that is, YZ | Y^2+Z^2-1. Crystal pairs correspond bijectively to ordered pairs (Y,Z) of positive integers with YZ | Y^2+Z^2-1; then w >= 3 is automatic. The value is

  **M(Y,Z) = m/2 = X(X-1)(X+1)(2XY-1)/Z, with X = Y+Z.**

The conjecture says M is injective on these pairs. (Such pairs are the consecutive pairs (B_r, B_{r+1}) and (B_{r+1}, B_r) of the sequence B for j = w-2. The pair (1,1) gives 35. Y = 1 gives the family i = 1, with M = w(w-1)(2w-3).)

**(F3) SL2 / Farey form.** Take quadruples (E0,E1,E2,E3) of positive integers with E1E2 - E0E3 = 1, E1 | E0+E2 and E2 | E1+E3. Each one gives the crystal pair a = 2E1(E0+E2) - 1, b = 2E2(E1+E3) - 1. (Direct check: a+b = 2s1s2 and (a+1)(b+1) = 4E1E2 s1s2, so w = s1s2/(E1E2).) Conversely, every crystal pair arises from (e_i,...,e_{i+3}) (Lemmas 3 and 4). Reversing the quadruple swaps a and b. The value is

  M = (E0+E2)(E1+E3)(E1E2+E0E3).

The conjecture says: equal M forces the same unordered pair {a,b}. E0/E1 and E2/E3 are Farey neighbours, and (s1, s2) = gamma·(1,1) for gamma = [[E2,E0],[E3,E1]] in SL2(Z).

**(F4) u-form.** For even m, the crystal decompositions of m-1 correspond bijectively to integers u >= 1 with u | m, (u+1) | m, and (m/u)^2 - 4(m-1) = R^2 for an integer R with m/u - R >= 4.

*Proof.* Given such u, put S = m/u and {a,b} = (S ∓ R)/2. Then S ≡ R (mod 2), ab = m-1 and a+b = S | m. Also m = Su ≡ -S (mod u+1), so (u+1) | S, and R3 shows the pair is a crystal. Conversely, Lemma 3 gives u = T-1 and R = b-a. []

**(F5) Lead's Pell form, re-derived.** Re-derived here. With P = T/2, V = (w-4)P + 1 and R = (b-a)/2 = |X^2 - wY^2|, we have **wV^2 - (w-4)R^2 = 4**. Proof: multiply D_P := w(w-4)P^2 + 2wP + 1 = R^2 by (w-4). Checked on all crystals with n <= 10^15.

---

## Part V. Why the remaining case (different square classes) is hard

1. **Pronic coincidences are a generalized Pell equation.** For fixed (w, w'), wT(T-1) = w'T'(T'-1) is equivalent to w(2T-1)^2 - w'(2T'-1)^2 = w - w'.
   - When ww' is a square, the left side factors, and Lemma A kills it.
   - Otherwise this is a Pell-type conic with the trivial point (1,1). It usually has infinitely many solutions, coming from the units of Z[sqrt(ww')].

   **Parametrization (proved, and checked on 84 cases).** Let p/q be (T-1)/(w'T') in lowest terms, and E = q^2 - ww'p^2. Then
   - E > 0,
   - T = q(q+w'p)/E and T' = q(q+wp)/E,
   - m = ww'pq(q+wp)(q+w'p)/E^2.

   (Proof: (T-1)/(w'T') = (T'-1)/(wT) = rho. Solve the linear system T - 1 = rho w'T', T' - 1 = rho wT.)
2. **Admissibility makes each sequence sparse.** Admissibility of (w, T) means T = t_k(w). This sequence grows like lambda^k with lambda + 1/lambda = w-2, a unit of Q(sqrt(w(w-4))). So for fixed (w, w'), a collision is a common solution of three exponential conditions, attached to Q(sqrt(ww')), Q(sqrt(w(w-4))) and Q(sqrt(w'(w'-4))). That is the setting of linear forms in logarithms. On top of this, (w, w') ranges over infinitely many pairs.
3. **No uniform local obstruction.** For crystals with n <= 10^14 there are 167 pronic coincidences m = w'T'(T'-1) with T' > T and w' >= 4 (`cand.py`). In every one, (w', T') fails admissibility. Among the first 60, five candidates (n = 11339, 158839163, 282120299, 512603279, 1130061023) have D' = w'(w'-4)T'^2 + 4w'T' + 4 a quadratic residue modulo every odd prime dividing m (`cand2.py`). So the failure is not explained by primes of m. Where an obstruction prime exists, it always divides u' = T'-1, through the necessary condition "w'^2+4 is a square mod u'". That condition is internal to (w', T').
4. **Where candidates come from.** Up to 10^15, every pronic coincidence with T0 > T (the side a collision would need) comes from an i = 1 crystal (218 cases). There are none from i >= 2 crystals (`cand3.py`). The reason is that m = 2w(w-1)(2w-3) is a product of three nearly coprime linear factors, which yields many pronic divisors.
5. **Heuristic.** Members with i = 1 have density about x^{-2/3} near x. Members with i >= 2 number about x^{1/5} up to x. So the expected number of collisions in [x, 2x] is about x^{-7/15}, which is summable. The conjecture is "true for Diophantine reasons", not because of a visible algebraic mechanism. Theorem A is exactly the degenerate case where such a mechanism (a factorization) exists.

**Assessment.** A complete proof would need either a new structural idea or non-elementary tools (Baker-type bounds, then a finite search). I see no elementary route for different square classes.

---

## Part VI. Small extra results (what congruences can do)

**Prop B1 (the w = 4 family).** A crystal with w = 4 has n + 2 = (4P-1)^2 and n ≡ 7 (mod 8). Every prime factor of n is ≡ ±1 (mod 8): 2 is a square modulo every prime factor of 2X^2-1 and of 8Y^2-1.

Consequences:
- A crystal (w, X, Y) with w ≡ 2 or 3 (mod 4) and Y odd never collides with the w = 4 family. Its component W = 2wY^2 - 1 ≡ 2w-1 ≡ 3 or 5 (mod 8), so W has a prime factor ≡ ±3 (mod 8).
- With Theorem A, square w never collides with the w = 4 family.

**Prop B2 (an infinite sub-case killed by a Pell congruence).** For even w >= 8, the i = 1 crystal of family w, with m = 2w(w-1)(2w-3), never collides with family w/2. In fact m is not even of the form (w/2)T'(T'-1).

*Proof.* Put w' = w/2. Then 4m + w' = w'U'^2 reduces to U'^2 - 2V^2 = -1 with V = 4w - 5 ≡ 3 (mod 8). Every positive solution of U^2 - 2V^2 = -1 is reached from (1,1) by (U,V) -> (3U+4V, 2U+3V) (descent through the inverse map). Modulo 8 the orbit is (1,1) -> (7,5) -> (1,5) -> (7,1) -> (1,1). So V ≡ 1 or 5 (mod 8), never 3. []

The analogous ratio w/w' = 3 is **not** killed this way: w = 144, w' = 48 is a genuine pronic coincidence. That case fails only through admissibility.

---

## Part VII. How I checked (scripts in `search/crystal/theoristB/`, small ranges)

- `common.py`: helpers (family enumeration, factoring).
- `check_xy.py`: the (Y,Z) parametrization against the families and against brute force.
- `verify_B.py`: Lemmas 1–3 and 5 for w < 60; Lemma A on all pronic coincidences with ww' a square (w < 400, T < 3000).
- `verify_B2.py`: Lemma 6, the Pell form (F5) and Prop B1 on all crystals with n <= 10^15.
- `evencheck.py`: no even n has a crystal pair, n <= 2·10^6 (Lemma 4 proves this in general).
- `cand.py`, `cand2.py`, `cand3.py`: pronic coincidences and their local behaviour.
- `epar.py`: the (p,q,E) parametrization.
- `propB2.py`: Prop B2 for even w <= 2·10^6 (no pronic coincidence).
- `np2.c`: n+2 = square is often solvable for non-admissible P, so Prop B1 needs admissibility in general.
- `weakcol.py`: congruence relations alpha | Kgh-1 and gamma | Kgh+1 on weak collisions (K = m(gamma^2-alpha^2)/((a+b)(c+d)), an integer). Not used in the proofs.

## Part VIII. Most promising unexplored directions

1. **Show that a collision forces ww' to be a square.** Theorem A would then finish the conjecture. I found no mechanism for this, but any contradiction-producing argument would do.
2. **Uniform congruence sieves along Pell orbits for families of ratios w/w'**, as in Prop B2. Each fixed ratio may admit a sieve, but this cannot be uniform in general (ratio 3 already needs admissibility).
3. **The i = 1 family against everything.** All observed pronic coincidences come from i = 1. For fixed w', the condition 4m + w' = w'U'^2 with m = 2w(w-1)(2w-3) is an elliptic curve in (w, U'). Integral points there have no elementary general method, but specific w' may succeed.
4. **A non-elementary fallback.** Bound n by Baker's method, then rely on the lead's computation to 10^36. That is useless for a Lean proof unless the bound is tiny.
