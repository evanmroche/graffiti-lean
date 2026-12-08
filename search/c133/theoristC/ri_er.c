#include "lib.h"
#include <time.h>
static void induce(const Graph*g, u64 S, Graph*h, int*map){ int idx[64]; int k=0; u64 t=S; while(t){int v=ctz(t); t&=t-1; idx[v]=k; map[k]=v; k++;} memset(h,0,sizeof *h); h->n=k; for(int i=0;i<k;i++){ u64 N=g->adj[map[i]]&S; while(N){int u=ctz(N); N&=N-1; h->adj[i]|=1ULL<<idx[u];} } }
static long Lval(const Graph*g){ Info I; info(g,&I,0); return I.L; }
int main(int argc,char**argv){ int q=atoi(argv[1]);
    int pts[64][3]; int np=0;
    for(int a=0;a<q;a++)for(int b=0;b<q;b++)for(int c=0;c<q;c++){ int v[3]={a,b,c}; int f=-1; for(int k=0;k<3;k++) if(v[k]){f=k;break;} if(f<0) continue; if(v[f]!=1) continue; pts[np][0]=a;pts[np][1]=b;pts[np][2]=c; np++; }
    Graph g; memset(&g,0,sizeof g); g.n=np;
    for(int i=0;i<np;i++) for(int j=i+1;j<np;j++) if((pts[i][0]*pts[j][0]+pts[i][1]*pts[j][1]+pts[i][2]*pts[j][2])%q==0) addE(&g,i,j);
    Info I; info(&g,&I,0); time_t t0=time(0); int p=pathnum(&g); printf("ER_%d n=%d r=%d L=%ld lavg=%.3f p=%d (%lds)\n",q,np,I.rad,I.L,(double)I.L/np,p,time(0)-t0); fflush(stdout);
    int n=np; u64 all=(n==64)?~0ULL:((1ULL<<n)-1);
    for(int c=0;c<n;c++){ int deg=popc(g.adj[c]); if(c>0 && deg==popc(g.adj[0])) continue; // one absolute / one non-absolute
      u64 A=g.adj[c], N2=0; u64 t=A; while(t){int a=ctz(t); t&=t-1; N2|=g.adj[a];} N2&=~A&~(1ULL<<c); u64 R=all&~A&~(1ULL<<c);
      int M=0; t=A; while(t){int a=ctz(t); t&=t-1; M+=popc(g.adj[a]&A);} M/=2;
      int s=0; t=N2; while(t){int x=ctz(t); t&=t-1; u64 px=g.adj[x]&A; u64 qq=g.adj[x]&N2; while(qq){int y=ctz(qq); qq&=qq-1; if(y>x && (g.adj[y]&A)==px) s++;}}
      Graph h; int map[64]; induce(&g,R,&h,map); Info J; info(&h,&J,0); int pk=pathnum(&h);
      long sum = 2*deg - M + 2*popc(N2) - 3*s + (long)popc(R)*(pk-J.rad);
      printf(" c=%d deg=%d |L2|=%d |R|=%d M=%d s=%d  R: p=%d r=%d L=%ld   RI lhs=%ld vs n(p-r)=%ld\n",c,deg,popc(N2),popc(R),M,s,pk,J.rad,J.L,sum,(long)n*(p-I.rad)); fflush(stdout);
    }
}
