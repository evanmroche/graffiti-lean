#include "common.h"
static void sub(const Graph*g,u64 S,Graph*h){ int idx[64],k=0; for(int v=0;v<g->n;v++) if(S>>v&1){ idx[v]=k; k++; } memset(h,0,sizeof *h); h->n=k; for(int v=0;v<g->n;v++) if(S>>v&1){ u64 t=g->adj[v]&S; while(t){int u=ctz(t);t&=t-1; h->adj[idx[v]]|=1ULL<<idx[u];} } }
static int sumL(const Graph*g){ int s=0; for(int v=0;v<g->n;v++) s+=lloc(g,v); return s; }
int main(int argc,char**argv){
  Graph G; memset(&G,0,sizeof G); G.n=atoi(argv[1]); for(int i=2;i<argc;i++){int a,b; sscanf(argv[i],"%d-%d",&a,&b); addE(&G,a,b);}
  int n=G.n; int ecc[64]; int r=eccs(&G,ecc); int P=pathnum(&G); int k=P-r; printf("n=%d r=%d P=%d k=%d sumL=%d nk=%d\n",n,r,P,k,sumL(&G),n*k);
  for(int c=0;c<n;c++){ u64 A=G.adj[c]; u64 all=(1ULL<<n)-1; u64 B=all&~A&~(1ULL<<c);
      u64 D2=0; { u64 t=A; while(t){int a=ctz(t);t&=t-1; D2|=G.adj[a];} D2&=B; }
      long L=2*popc(A)+2*popc(D2); printf("c=%d ecc=%d |A|=%d |D2|=%d |B|=%d comps:",c,ecc[c],popc(A),popc(D2),popc(B));
      u64 rem=B; while(rem){ int s=ctz(rem); u64 comp=1ULL<<s, fr=comp; while(fr){u64 nx=0; u64 f=fr; while(f){int v=ctz(f);f&=f-1; nx|=G.adj[v];} nx&=B&~comp; comp|=nx; fr=nx;} rem&=~comp;
        if(popc(comp)>=2){ Graph H; sub(&G,comp,&H); int e2[64]; int rh=eccs(&H,e2); int ph=pathnum(&H); printf(" [h=%d P=%d r=%d sumL=%d]",H.n,ph,rh,sumL(&H)); L+=(long)H.n*(ph-rh)-((sumL(&H)==H.n*(ph-rh))?0:2);} else printf(" [iso]"); }
      printf("  LHS=%ld target=%d\n",L,n*k-2); }
}
