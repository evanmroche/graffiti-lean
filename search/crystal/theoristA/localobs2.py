from localobs import vals
for i,I in [(1,2),(1,3),(2,3)]:
    for M in [2**k for k in range(1,14)]+[3**k for k in range(1,9)]+[5**k for k in range(1,6)]+[7**k for k in range(1,5)]:
        A=vals(i,M); B=vals(I,M)
        print((i,I),M,len(A),len(B),len(A&B))
