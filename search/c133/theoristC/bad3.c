// r=2, p>=6: centres c and components H of G[B] with k(H) > p-4. Print class sizes in H and RI slack.
#include "lib.h"
static void induce(const Graph*g, u64 S, Graph*h, int*map){ int idx[64]; int k=0; u64 t=S; while(t){int v=ctz(t); t&=t-1; idx[v]=k; map[k]=v; k++;} memset(h,0,sizeof *h); h->n=k; for(int i=0;i<k;i++){ u64 N=g->adj[map[i]]&S; while(N){int u=ctz(N); N&=N-1; h->adj[i]|=1ULL<<idx[u];} } }
int main(int argc,char**argv){ char line[256]; int shown=0, maxshow=atoi(argv[1]);
  while(fgets(line,256,stdin)){ line[strcspn(line,"\n")]=0; Graph g; readg6(line,&g); int n=g.n; Info I; info(&g,&I,1); if(I.rad!=2||I.p<6) continue; int p=I.p;
    for(int c=0;c<n;c++){ if(I.ecc[c]!=2) continue; u64 all=(1ULL<<n)-1; u64 A=g.adj[c]; u64 B=all&~A&~(1ULL<<c);
      u64 rem=B; while(rem){ int v=ctz(rem); u64 comp=1ULL<<v, fr=comp; while(fr){u64 nx=0,f=fr; while(f){int u=ctz(f); f&=f-1; nx|=g.adj[u];} nx&=B&~comp; comp|=nx; fr=nx;} rem&=~comp;
        if(popc(comp)<2) continue; Graph h; int map[64]; induce(&g,comp,&h,map); int pk=pathnum(&h), rk=radius(&h); if(pk-rk<=p-4) continue;
        if(shown++<maxshow){ printf("%s n=%d p=%d L=%ld c=%d deg(c)=%d  H(size %d): p=%d r=%d  classes:",line,n,p,I.L,c,popc(A),popc(comp),pk,rk);
          u64 t=A; while(t){int a=ctz(t); t&=t-1; int k=popc(g.adj[a]&comp); printf(" %d",k);} printf("  |B|=%d\n",popc(B)); printg(&g); }
      } } }
}
