#include "common.h"
// Recursive accounting: for centre c, B = V \ N[c], components H of G[B].
// LHS = 2|A| + 2|D2| - muA - 3 muC + sum_{H, |H|>=2} |H| k(H)  <= n k(G) ?
// report: exists centre with LHS<=nk ; also "all centres".
static void sub(const Graph*g,u64 S,Graph*h,int*map){ int idx[64],k=0; for(int v=0;v<g->n;v++) if(S>>v&1){ idx[v]=k; map[k]=v; k++; } memset(h,0,sizeof *h); h->n=k; for(int v=0;v<g->n;v++) if(S>>v&1){ u64 t=g->adj[v]&S; while(t){int u=ctz(t);t&=t-1; h->adj[idx[v]]|=1ULL<<idx[u];} } }
int main(int argc,char**argv){
  long cnt=0,badany=0,badall=0;
  FORG(argv[1])
    int n=G.n; int ecc[64]; int r=eccs(&G,ecc); int P=pathnum(&G); int k=P-r;
    int okany=0, okall=1;
    for(int c=0;c<n;c++) if(ecc[c]==r){
      u64 A=G.adj[c]; u64 all=(1ULL<<n)-1; u64 B=all&~A&~(1ULL<<c);
      u64 D2=0; { u64 t=A; while(t){int a=ctz(t);t&=t-1; D2|=G.adj[a];} D2&=B; }
      int muA=0; { u64 t=A; while(t){int a=ctz(t);t&=t-1; muA+=popc(G.adj[a]&A);} muA/=2; }
      int muC=0; { u64 t=D2; while(t){int y=ctz(t);t&=t-1; u64 nb=G.adj[y]&D2; u64 q=nb; while(q){int z=ctz(q);q&=q-1; if(z>y && popc(G.adj[y]&G.adj[z]&A)) muC++;} } }
      long L=2*popc(A)+2*popc(D2)-muA-3*muC;
      u64 rem=B; while(rem){ int s=ctz(rem); u64 comp=1ULL<<s, fr=comp; while(fr){u64 nx=0; u64 f=fr; while(f){int v=ctz(f);f&=f-1; nx|=G.adj[v];} nx&=B&~comp; comp|=nx; fr=nx;} rem&=~comp;
        if(popc(comp)>=2){ Graph H; int map[64]; sub(&G,comp,&H,map); int e2[64]; int rh=eccs(&H,e2); int ph=pathnum(&H); L+= (long)popc(comp)*(ph-rh); } }
      if(L<=(long)n*k) okany=1; else okall=0;
    }
    cnt++; if(!okany){ badany++; if(badany<=4){ printf("NOCENTRE k=%d P=%d r=%d: ",k,P,r); printg(&G);} } if(!okall) badall++;
  ENDG
  printf("graphs=%ld fail_anycentre=%ld fail_somecentre=%ld\n",cnt,badany,badall);
}
