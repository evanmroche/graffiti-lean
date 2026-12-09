"""The 32-element twisted model x*y = (1 - x_{i+1} y_{i-1})_i on F_2^5 (ETP blueprint, ch. 12).

Running this file checks that it satisfies E1485, is not a central groupoid, and admits no
homomorphism onto the 2-element model T (0*0 = 1, all other products 0).
"""
import sys
from collections import Counter

sys.setrecursionlimit(10000)

n = 5
els = list(range(32))


def op(x, y):
    r = 0
    for i in range(n):
        xi = (x >> ((i + 1) % n)) & 1
        yi = (y >> ((i - 1) % n)) & 1
        if 1 - xi * yi:
            r |= 1 << i
    return r


M = [[op(x, y) for y in els] for x in els]

if __name__ == "__main__":
    from phi import homs
    e1485 = all(M[M[y][x]][M[x][M[z][y]]] == x for x in els for y in els for z in els)
    central = all(M[M[x][y]][M[y][z]] == y for x in els for y in els for z in els)
    degrees = sorted(Counter(len(set(M[x])) for x in els).items())
    print("E1485:", e1485)
    print("central groupoid:", central)
    print("out-degree distribution:", degrees)
    print("homomorphisms onto T:", len(homs(M)))
