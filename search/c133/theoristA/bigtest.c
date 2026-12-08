#include "common.h"
// test conjecture, S_a, E-lemma on random C4-free graphs (C4-free process) and structured graphs
static const Graph*GG; static int bestp; static int bestext; static int D[64][64];
static void ext2(int end,u64 inpath,u64 forb,int len){ if(len>bestp) bestp=len; u64 cand=GG->adj[end]&~inpath&~forb; while(cand){int v=ctz(cand);cand&=cand-1; ext2(v,inpath|(1ULL<<v),forb|(GG->adj[end]&~(1ULL<<v)),len+1);} }
static void extdfs(int end,u64 inpath,u64 forb,int len){ if(len>bestext) bestext=len; u64 cand=GG->adj[end]&~inpath&~forb; while(cand){int v=ctz(cand); cand&=cand-1; extdfs(v,inpath|(1ULL<<v), forb|(GG->adj[end]&~(1ULL<<v)), len+1);} }
static int W; static long geocount;
static void geo(int cur,u64 path,u64 forb){ if(geocount>2000) return; if(cur==W){ geocount++; extdfs(W,path,forb,0); return; }
  u64 nx=GG->adj[cur]; while(nx){int y=ctz(nx); nx&=nx-1; if(D[W][y]==D[W][cur]-1) geo(y,path|(1ULL<<y),forb|GG->adj[cur]);} }
static unsigned long long rs=88172645463325252ULL; static unsigned long long rnd(){ rs^=rs<<13; rs^=rs>>7; rs^=rs<<17; return rs; }
static int c4ok(const Graph*g,int a,int b){ // adding ab creates C4? a,b must not have path of length 3: exists x~a, y~b, x~y ; or common nbr count... C4 through ab: a-b-y-x-a with x~a,y~b,x~y
  u64 na=g->adj[a]&~(1ULL<<b), nb=g->adj[b]&~(1ULL<<a); u64 t=na; while(t){int x=ctz(t);t&=t-1; if(g->adj[x]&nb&~(1ULL<<x)) return 0;} return 1; }
static void analyze(const char*name, Graph*g){
  GG=g; int n=g->n; int ecc[64]; int r=eccs(g,ecc); if(r<0){return;} for(int v=0;v<n;v++) distrow(g,v,D[v]);
  int P=pathnum(g); int k=P-r; int S=0; for(int v=0;v<n;v++) S+=lloc(g,v);
  int Ba=0; for(int z=0;z<n;z++){ bestp=0; ext2(z,1ULL<<z,0,1); Ba+=bestp-r; }
  int Es=0; for(int w=0;w<n;w++){ W=w; for(int z=0;z<n;z++) if(D[w][z]==ecc[w]){ bestext=0; geocount=0; geo(z,1ULL<<z,0); if(bestext>Es) Es=bestext; } }
  printf("%-14s n=%2d r=%d P=%2d k=%2d S=%3d nk=%3d | S_a: B=%3d %s | E*=%d n(1+E*)=%3d %s %s\n",name,n,r,P,k,S,n*k,Ba,S<=Ba?"ok":"FAIL",Es,n*(1+Es),S<=n*(1+Es)?"ok":"FAIL", S<=n*k?"":"CONJ-FAIL");
}
int main(int argc,char**argv){
  int N=atoi(argv[1]), trials=atoi(argv[2]); double dens=atof(argv[3]); rs^=atoi(argv[4]);
  int fa=0,fe=0;
  for(int t=0;t<trials;t++){
    Graph g; memset(&g,0,sizeof g); g.n=N;
    // random spanning tree first for connectivity
    for(int v=1;v<N;v++){ int u=rnd()%v; addE(&g,u,v); }
    int target=(int)(dens*N); int tries=0;
    while(target>0 && tries<20000){ tries++; int a=rnd()%N,b=rnd()%N; if(a==b|| (g.adj[a]>>b&1)) continue; if(!c4ok(&g,a,b)) continue; addE(&g,a,b); target--; }
    char nm[32]; snprintf(nm,32,"rand%d",t); analyze(nm,&g);
  }
}
