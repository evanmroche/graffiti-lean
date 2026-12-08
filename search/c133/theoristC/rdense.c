// random C4-free graphs (random greedy process, optionally partial), dense regime; test (ii): exists c with all comps H of G-N[c] having k(H)<=k(G)-2 ; and RI slack
#include "lib.h"
#include <time.h>
static u64 rs; static inline u64 rnd(){ rs^=rs<<13; rs^=rs>>7; rs^=rs<<17; return rs; }
static int canAdd(const Graph*g,int a,int b){ if(g->adj[a]>>b&1) return 0; u64 Nb=g->adj[b]&~(1ULL<<a), Na=g->adj[a]&~(1ULL<<b); u64 t=Nb; while(t){int c=ctz(t); t&=t-1; if(g->adj[c]&Na&~(1ULL<<c)) return 0;} return 1; }
static void induce(const Graph*g, u64 S, Graph*h, int*map){ int idx[64]; int k=0; u64 t=S; while(t){int v=ctz(t); t&=t-1; idx[v]=k; map[k]=v; k++;} memset(h,0,sizeof *h); h->n=k; for(int i=0;i<k;i++){ u64 N=g->adj[map[i]]&S; while(N){int u=ctz(N); N&=N-1; h->adj[i]|=1ULL<<idx[u];} } }
int main(int argc,char**argv){ int nmin=atoi(argv[1]), nmax=atoi(argv[2]), reps=atoi(argv[3]); rs=atol(argv[4])|1; int tested=0, fail2=0, failRI=0;
  for(int it=0; it<reps; it++){ int n=nmin+rnd()%(nmax-nmin+1); Graph g; memset(&g,0,sizeof g); g.n=n;
    int pairs=n*(n-1)/2; int order[2048][2]; int k=0; for(int a=0;a<n;a++) for(int b=a+1;b<n;b++){order[k][0]=a;order[k][1]=b;k++;}
    for(int i=k-1;i>0;i--){int j=rnd()%(i+1); int t0=order[i][0],t1=order[i][1]; order[i][0]=order[j][0]; order[i][1]=order[j][1]; order[j][0]=t0; order[j][1]=t1;}
    int stop = pairs - (int)(rnd()% (pairs/3+1));
    for(int i=0;i<stop;i++) if(canAdd(&g,order[i][0],order[i][1])) addE(&g,order[i][0],order[i][1]);
    if(radius(&g)<0) continue; Info I; info(&g,&I,0); double la=(double)I.L/n; double th=I.rad-1>3?I.rad-1:3; if(la<=th) continue;
    I.p=pathnum(&g); tested++; int kG=I.p-I.rad; u64 all=(n==64)?~0ULL:((1ULL<<n)-1);
    int any2=0; long bestslack=-1000000;
    for(int c=0;c<n;c++){ u64 A=g.adj[c], N2=0; u64 t=A; while(t){int a=ctz(t); t&=t-1; N2|=g.adj[a];} N2&=~A&~(1ULL<<c); u64 R=all&~A&~(1ULL<<c);
      int M=0; t=A; while(t){int a=ctz(t); t&=t-1; M+=popc(g.adj[a]&A);} M/=2; int s=0; t=N2; while(t){int x=ctz(t); t&=t-1; u64 px=g.adj[x]&A; u64 q=g.adj[x]&N2; while(q){int y=ctz(q); q&=q-1; if(y>x && (g.adj[y]&A)==px) s++;}}
      long sum=2*popc(A)-M+2*popc(N2)-3*s; int ok2=1;
      u64 rem=R; while(rem){ int v=ctz(rem); u64 comp=1ULL<<v, fr=comp; while(fr){u64 nx=0,f=fr; while(f){int u=ctz(f); f&=f-1; nx|=g.adj[u];} nx&=R&~comp; comp|=nx; fr=nx;} rem&=~comp;
        if(popc(comp)>=2){ Graph h; int map[64]; induce(&g,comp,&h,map); int pk=pathnum(&h), rk=radius(&h); sum+=(long)popc(comp)*(pk-rk); if(pk-rk>kG-2) ok2=0; } }
      if(ok2) any2=1; long sl=(long)n*kG-sum; if(sl>bestslack) bestslack=sl; }
    if(!any2) fail2++; if(bestslack<0) failRI++;
    printf("n=%d m=%d r=%d p=%d lavg=%.2f k=%d  (ii)-some-c:%s  best RI slack=%ld\n",n,I.m,I.rad,I.p,la,kG,any2?"yes":"NO",bestslack); fflush(stdout);
  }
  printf("tested %d dense graphs: (ii) fails %d, RI fails %d\n",tested,fail2,failRI);
}
