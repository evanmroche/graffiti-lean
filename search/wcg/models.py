import sys, itertools
import os
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
R = HERE + '/'
def load(path, limit=None):
    out = []
    for line in open(path):
        v = list(map(int, line.split()))
        if not v: continue
        n = int(round(len(v) ** 0.5))
        out.append([v[i*n:(i+1)*n] for i in range(n)])
        if limit and len(out) >= limit: break
    return out
def twisted(n=5, shift=1):
    N = 1 << n
    def op(x, y):
        r = 0
        for i in range(n):
            xi = (x >> ((i + shift) % n)) & 1
            yi = (y >> ((i - shift) % n)) & 1
            if 1 - xi * yi: r |= 1 << i
        return r
    return [[op(x, y) for y in range(N)] for x in range(N)]
def central(n):
    # natural central groupoid on S x S: (a,b)(c,d) = (b,c)
    N = n*n
    return [[ (x % n) * n + (y // n) for y in range(N)] for x in range(N)]
def product(A, B):
    na, nb = len(A), len(B)
    return [[A[x//nb][y//nb]*nb + B[x%nb][y%nb] for y in range(na*nb)] for x in range(na*nb)]
T = [[1,0],[0,0]]
def is1485(M):
    n = len(M); r = range(n)
    return all(M[M[y][x]][M[x][M[z][y]]] == x for x in r for y in r for z in r)
def allmodels():
    ms = []
    ms += [('m8', m) for m in load(R+'models8.txt')]
    ms += [('m16', m) for m in load(R+'models16_sample.txt')]
    ms += [('tw32', twisted())]
    ms += [('C9xT', product(central(3), T))]
    ms += [('C4xT', product(central(2), T))]
    ms += [('C9', central(3))]
    ms += [('tw32xC4', product(twisted(), central(2)))]
    return ms
