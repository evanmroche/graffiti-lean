// WOWII 422a / DPW 2011 Conjecture 2.3: i(G) <= alpha(G[V-M]) + 2*floor(m(G[M])/3)   (register form)
// paper form (weaker RHS): i(G) <= alpha(G[V-M]) + (2/3) m(G[M]).  M = max-degree vertices.
#include "g6.h"
static int N; static u64 ALL; static int bestI;
static void idom(const Graph*g,u64 D,u64 avail,u64 cov,int sz){ // independent dominating: D independent, dominates all
  if(sz>=bestI) return; u64 unc=ALL&~cov; if(!unc){ bestI=sz; return; }
  int u=ctz(unc); // u must be dominated by itself or a neighbour, chosen among avail (not adjacent to D)
  u64 cand=(g->adj[u]|(1ULL<<u))&avail;
  while(cand){ int w=ctz(cand); cand&=cand-1; idom(g,D|(1ULL<<w),avail&~(g->adj[w]|(1ULL<<w)),cov|g->adj[w]|(1ULL<<w),sz+1); }
}
static int idomnum(const Graph*g){ N=g->n; ALL=(1ULL<<N)-1; bestI=N+1; idom(g,0,ALL,0,0); return bestI; }
int main(){ char line[256]; long cnt=0,vreg=0,vpap=0,vind=0; double minsl=1e9; char ex[256]="";
  while(fgets(line,256,stdin)){ line[strcspn(line,"\n")]=0; Graph g; readg6(line,&g); int n=g.n; if(n<=3) continue; cnt++;
    int D=0; for(int v=0;v<n;v++) if(popc(g.adj[v])>D) D=popc(g.adj[v]);
    u64 M=0; for(int v=0;v<n;v++) if(popc(g.adj[v])==D) M|=1ULL<<v;
    u64 R=((1ULL<<n)-1)&~M; int a=mis(&g,R); int m=0; u64 t=M; while(t){int v=ctz(t); t&=t-1; m+=popc(g.adj[v]&M);} m/=2;
    int i=idomnum(&g);
    double rhs_reg=a+2*(m/3), rhs_pap=a+2.0*m/3.0;
    if(i>rhs_reg){ vreg++; if(vreg<=5) printf("VIOL(register) %s n=%d i=%d alpha=%d m=%d\n",line,n,i,a,m); }
    if(i>rhs_pap+1e-9){ vpap++; if(vpap<=5) printf("VIOL(paper) %s n=%d i=%d alpha=%d m=%d\n",line,n,i,a,m); }
    if(m==0 && i>a) vind++;
    double sl=rhs_pap-i; if(sl<minsl){minsl=sl; snprintf(ex,255,"%s i=%d a=%d m=%d",line,i,a,m);} }
  printf("graphs=%ld viol_register=%ld viol_paper=%ld viol_Mindependent=%ld minslack(paper)=%.3f [%s]\n",cnt,vreg,vpap,vind,minsl,ex); }
