// SA search for near-counterexamples in the dense regime lavg > max(3, r-1)
#include "lib.h"
#include <math.h>
#include <time.h>
static u64 rs; static inline u64 rnd(){ rs^=rs<<13; rs^=rs>>7; rs^=rs<<17; return rs; }
static inline double urand(){ return (rnd()>>11)*(1.0/9007199254740992.0); }
static int canAdd(const Graph*g,int a,int b){ if(g->adj[a]>>b&1) return 0;
  u64 Nb=g->adj[b]&~(1ULL<<a), Na=g->adj[a]&~(1ULL<<b);
  if(popc(Na&Nb)>=1){ /* common neighbour w: then adding ab creates triangle; C4 a-w-b-? needs another common nbr: already excluded */ }
  u64 t=Nb; while(t){int c=ctz(t); t&=t-1; if(g->adj[c]&Na&~(1ULL<<c)) return 0;} return 1; }
static int L_of(const Graph*g){ int L=0; for(int v=0;v<g->n;v++){ int d=popc(g->adj[v]); int t=0; u64 a=g->adj[v]; while(a){int u=ctz(a); a&=a-1; t+=popc(g->adj[u]&g->adj[v]);} L+=d-t/2; } return L; }
static int RR,PP; static double LA;
static double score(Graph*g, int mode){ int r=radius(g); if(r<0) return -1e9; double la=(double)L_of(g)/g->n; int p=pathnum(g); RR=r;PP=p;LA=la;
  double f;
  if(mode==0){ double th = (r-1>3? r-1:3); f = r + la - p; if(la<th+0.01) f -= 3*(th+0.01-la); }
  else if(mode==1){ f = 2*la - (p+1); }            // (A) violation
  else if(mode==2){ f = r + 2*la - 3 - p; }        // (D) violation
  else { f = la - (p-1); }                          // (W)
  return f; }
int main(int argc,char**argv){
  int nmin=atoi(argv[1]), nmax=atoi(argv[2]); long steps=atol(argv[3]); rs=0x9E3779B97F4A7C15ULL ^ (u64)atol(argv[4])*0x2545F4914F6CDD1DULL; if(!rs) rs=1;
  int mode=atoi(argv[5]); double T0=atof(argv[6]); int reps=argc>7?atoi(argv[7]):1000000;
  double gbest=-1e9;
  for(int rep=0;rep<reps;rep++){
    int n = nmin + rnd()%(nmax-nmin+1);
    Graph g; memset(&g,0,sizeof g); g.n=n;
    for(int v=1;v<n;v++){ for(int tries=0;;tries++){ int u=rnd()%v; if(canAdd(&g,u,v)){ addE(&g,u,v); break;} } }
    for(int k=0;k<n*n;k++){int a=rnd()%n,b=rnd()%n; if(a!=b&&canAdd(&g,a,b)) addE(&g,a,b);} 
    double s=score(&g,mode); double best=s;
    for(long st=0; st<steps; st++){
      double T = T0*(1.0 - (double)st/steps) + 1e-3;
      int a=rnd()%n,b=rnd()%n; if(a==b) continue;
      Graph h=g;
      if(h.adj[a]>>b&1){ h.adj[a]&=~(1ULL<<b); h.adj[b]&=~(1ULL<<a);} else { if(!canAdd(&h,a,b)) continue; addE(&h,a,b);} 
      double s2=score(&h,mode); if(s2<-1e8) continue;
      if(s2>=s || urand()<exp((s2-s)/T)){ g=h; s=s2; }
      if(s>best+1e-12){ best=s; }
      if(s>gbest+1e-9){ gbest=s; score(&g,mode); printf("rep=%d n=%d f=%.4f r=%d lavg=%.4f p=%d :",rep,n,s,RR,LA,PP); for(int x=0;x<n;x++) for(int y=x+1;y<n;y++) if(g.adj[x]>>y&1) printf(" %d-%d",x,y); printf("\n"); fflush(stdout);} 
    }
  }
}
