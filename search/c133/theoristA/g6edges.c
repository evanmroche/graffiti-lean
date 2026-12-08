#include "common.h"
int main(int argc,char**argv){ Graph G; readg6(argv[1],&G); int n=G.n; int d[64]; for(int v=0;v<n;v++) d[v]=popc(G.adj[v]); printf("n=%d degs:",n); for(int v=0;v<n;v++) printf("%d",d[v]); printf(" edges: "); printg(&G); }
