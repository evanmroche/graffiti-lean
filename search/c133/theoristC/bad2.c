// r=2 graphs: for each centre c, components K of G[B] with p_K - r_K > p - 4 ("bad"). Stats.
#include "lib.h"
static void induce(const Graph*g, u64 S, Graph*h, int*map){ int idx[64]; int k=0; u64 t=S; while(t){int v=ctz(t); t&=t-1; idx[v]=k; map[k]=v; k++;} memset(h,0,sizeof *h); h->n=k; for(int i=0;i<k;i++){ u64 N=g->adj[map[i]]&S; while(N){int u=ctz(N); N&=N-1; h->adj[i]|=1ULL<<idx[u];} } }
int main(int argc,char**argv){ char line[256]; long cnt=0, withbad_all=0; double minla=atof(argv[1]); long hist[20][20]={{0}};
  while(fgets(line,256,stdin)){ line[strcspn(line,"\n")]=0; Graph g; readg6(line,&g); int n=g.n; Info I; info(&g,&I,1); if(I.rad!=2) continue; if((double)I.L/n<minla) continue; cnt++;
    int p=I.p; int allbad=1;
    for(int c=0;c<n;c++){ if(I.ecc[c]!=2) continue; u64 all=(1ULL<<n)-1; u64 B=all&~g.adj[c]&~(1ULL<<c); int hasbad=0;
      u64 rem=B; while(rem){ int v=ctz(rem); u64 comp=1ULL<<v, fr=comp; while(fr){u64 nx=0,f=fr; while(f){int u=ctz(f); f&=f-1; nx|=g.adj[u];} nx&=B&~comp; comp|=nx; fr=nx;} rem&=~comp;
        if(popc(comp)>=2){ Graph h; int map[64]; induce(&g,comp,&h,map); int pk=pathnum(&h), rk=radius(&h); if(pk-rk>p-4){ hasbad=1; hist[p][pk-rk-(p-4)]++; if(argc>2) printf("%s c=%d deg=%d p=%d K: size=%d p=%d r=%d\n",line,c,I.deg[c],p,popc(comp),pk,rk);} } }
      if(!hasbad) allbad=0; }
    if(allbad) withbad_all++;
  }
  printf("r=2 graphs with lavg>=%.2f: %ld; graphs where every centre has a bad component: %ld\n",minla,cnt,withbad_all);
  for(int p=0;p<20;p++) for(int e=0;e<20;e++) if(hist[p][e]) printf("  p=%d excess=%d : %ld\n",p,e,hist[p][e]);
}
