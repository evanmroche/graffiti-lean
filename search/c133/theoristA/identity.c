#include "common.h"
// verify: sumL(G) = 2|A| + 2|D2| - muA - 3 muC + sumL(G[B]) for every vertex c (B = V \ N[c])
static void sub(const Graph*g,u64 S,Graph*h){ int idx[64],k=0; for(int v=0;v<g->n;v++) if(S>>v&1){ idx[v]=k; k++; } memset(h,0,sizeof *h); h->n=k; for(int v=0;v<g->n;v++) if(S>>v&1){ u64 t=g->adj[v]&S; while(t){int u=ctz(t);t&=t-1; h->adj[idx[v]]|=1ULL<<idx[u];} } }
static int sumL(const Graph*g){ int s=0; for(int v=0;v<g->n;v++) s+=lloc(g,v); return s; }
int main(int argc,char**argv){ long cnt=0,bad=0;
  FORG(argv[1])
    int n=G.n; int SG=sumL(&G);
    for(int c=0;c<n;c++){ u64 A=G.adj[c]; u64 all=(1ULL<<n)-1; u64 B=all&~A&~(1ULL<<c);
      u64 D2=0; { u64 t=A; while(t){int a=ctz(t);t&=t-1; D2|=G.adj[a];} D2&=B; }
      int muA=0; { u64 t=A; while(t){int a=ctz(t);t&=t-1; muA+=popc(G.adj[a]&A);} muA/=2; }
      int muC=0; { u64 t=D2; while(t){int y=ctz(t);t&=t-1; u64 q=G.adj[y]&D2; while(q){int z=ctz(q);q&=q-1; if(z>y && popc(G.adj[y]&G.adj[z]&A)) muC++;} } }
      Graph H; sub(&G,B,&H); int rhs=2*popc(A)+2*popc(D2)-muA-3*muC+sumL(&H); cnt++; if(rhs!=SG) bad++; }
  ENDG
  printf("checks=%ld mismatches=%ld\n",cnt,bad); }
