// Which choices of c satisfy RI?  rules: centre(any/all), maxdeg(any/all), maxl, peripheral, min ecc+max deg
#include "lib.h"
static void induce(const Graph*g, u64 S, Graph*h, int*map){ int idx[64]; int k=0; u64 t=S; while(t){int v=ctz(t); t&=t-1; idx[v]=k; map[k]=v; k++;} memset(h,0,sizeof *h); h->n=k; for(int i=0;i<k;i++){ u64 N=g->adj[map[i]]&S; while(N){int u=ctz(N); N&=N-1; h->adj[i]|=1ULL<<idx[u];} } }
static long ri_sum(const Graph*g,int c){ int n=g->n; u64 all=(n==64)?~0ULL:((1ULL<<n)-1);
  u64 A=g->adj[c], N2=0; u64 t=A; while(t){int a=ctz(t); t&=t-1; N2|=g->adj[a];} N2&=~A&~(1ULL<<c);
  u64 R=all&~A&~(1ULL<<c); int M=0; t=A; while(t){int a=ctz(t); t&=t-1; M+=popc(g->adj[a]&A);} M/=2;
  int s=0; t=N2; while(t){int x=ctz(t); t&=t-1; u64 px=g->adj[x]&A; u64 q=g->adj[x]&N2; while(q){int y=ctz(q); q&=q-1; if(y>x && (g->adj[y]&A)==px) s++;}}
  long sum = 2*popc(A) - M + 2*popc(N2) - 3*s;
  u64 rem=R; while(rem){ int v=ctz(rem); u64 comp=1ULL<<v, fr=comp; while(fr){u64 nx=0,f=fr; while(f){int u=ctz(f); f&=f-1; nx|=g->adj[u];} nx&=R&~comp; comp|=nx; fr=nx;} rem&=~comp;
    if(popc(comp)>=2){ Graph h; int map[64]; induce(g,comp,&h,map); int pk=pathnum(&h), rk=radius(&h); sum += (long)popc(comp)*(pk-rk); } }
  return sum; }
int main(int argc,char**argv){ char line[256]; long cnt=0; long fail[8]={0}; const char*nm[8]={"some c","some centre","all centres","some maxdeg","all maxdeg","some max-l","some centre of max deg among centres","all vertices"};
  while(fgets(line,256,stdin)){ line[strcspn(line,"\n")]=0; Graph g; readg6(line,&g); int n=g.n; Info I; info(&g,&I,1); cnt++;
    long bud=(long)n*(I.p-I.rad); int ok[64]; int maxdeg=0,maxl=0,maxcd=0; for(int v=0;v<n;v++){ ok[v]= ri_sum(&g,v)<=bud; if(I.deg[v]>maxdeg)maxdeg=I.deg[v]; if(I.l[v]>maxl)maxl=I.l[v]; if(I.ecc[v]==I.rad && I.deg[v]>maxcd) maxcd=I.deg[v]; }
    int f[8]={1,1,0,1,0,1,1,0}; // f = "fails" flags: for 'some' start 1 (fail until found), for 'all' start 0
    for(int v=0;v<n;v++){ if(ok[v]) f[0]=0; if(I.ecc[v]==I.rad){ if(ok[v]) f[1]=0; else f[2]=1; } if(I.deg[v]==maxdeg){ if(ok[v]) f[3]=0; else f[4]=1;} if(I.l[v]==maxl && ok[v]) f[5]=0; if(I.ecc[v]==I.rad && I.deg[v]==maxcd && ok[v]) f[6]=0; if(!ok[v]) f[7]=1; }
    for(int k=0;k<8;k++) if(f[k]){ fail[k]++; if(argc>1 && k==atoi(argv[1]) && fail[k]<=10) printf("rule %s fails: %s p=%d r=%d L=%ld\n",nm[k],line,I.p,I.rad,I.L); }
  }
  printf("graphs=%ld\n",cnt); for(int k=0;k<8;k++) printf("  %-40s fails on %ld\n",nm[k],fail[k]);
}
