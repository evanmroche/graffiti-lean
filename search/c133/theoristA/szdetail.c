#include "common.h"
int D[64][64];
int main(int argc,char**argv){
  // read edge list graph from argv: n then edges a-b
  Graph G; memset(&G,0,sizeof G); G.n=atoi(argv[1]); for(int i=2;i<argc;i++){int a,b; sscanf(argv[i],"%d-%d",&a,&b); addE(&G,a,b);}
  int n=G.n; int ecc[64]; int r=eccs(&G,ecc); int P=pathnum(&G); int k=P-r; printf("n=%d r=%d P=%d k=%d\n",n,r,P,k);
  for(int v=0;v<n;v++) distrow(&G,v,D[v]);
  int S=0;
  for(int u=0;u<n;u++){ double rec=0; printf("u=%d deg=%d l=%d ecc=%d :",u,popc(G.adj[u]),lloc(&G,u),ecc[u]); S+=lloc(&G,u); u64 t=G.adj[u]; while(t){int v=ctz(t);t&=t-1; double w=popc(G.adj[u]&G.adj[v])?1:2;
        int cl=0,eq=0; for(int q=0;q<n;q++){ if(D[q][v]<D[q][u]) cl++; else if(D[q][v]==D[q][u]) eq++;} rec+=w*(cl+eq/2.0)/n; printf(" [%d w%.0f nv=%d n0=%d]",v,w,cl,eq); }
      printf("  rec=%.3f\n",rec); }
  printf("sumL=%d nk=%d\n",S,n*k);
}
