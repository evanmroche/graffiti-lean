# Linear models x<>y = A x + B y (+ c) over F_p^k for E23357: x = ((y<>x)<>y)<>(x<>(y<>z)).
# Coefficients: z: B^3 = 0; x: A^2 B + B A = I; y: A^3 + A B + B^2 A = 0.
import sys, itertools
import numpy as np
p, k = int(sys.argv[1]), int(sys.argv[2])
I = np.eye(k, dtype=np.int64)
mm = lambda X, Y: (X @ Y) % p
cnt = 0
mats = [np.array(e, dtype=np.int64).reshape(k, k) for e in itertools.product(range(p), repeat=k * k)]
nil = [B for B in mats if not mm(mm(B, B), B).any()]
print('nilpotent B count', len(nil), flush=True)
for B in nil:
    for A in mats:
        if ((mm(mm(A, A), B) + mm(B, A) - I) % p).any(): continue
        if ((mm(mm(A, A), A) + mm(A, B) + mm(mm(B, B), A)) % p).any(): continue
        cnt += 1
        if cnt <= 3: print('MODEL A', A.tolist(), 'B', B.tolist(), flush=True)
print('p', p, 'k', k, 'solutions', cnt)
