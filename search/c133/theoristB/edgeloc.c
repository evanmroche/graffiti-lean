#include "lib.h"
// test per-edge sufficient conditions: K*(alpha(u,v)+alpha(v,u)) >= w(uv) with alpha(v,u)=d_u^beta/sum_{x in N(v)} d_x^beta
// K = p-1 (for (W)) and K = p-r (conjecture)
int main(int argc,char**argv){ double beta=argc>1?atof(argv[1]):1.0; Graph g; Info I; char line[256]; long cnt=0,badW=0,badC=0; double wW=1e9,wC=1e9; char eW[256]="",eC[256]="";
  while(fgets(line,256,stdin)){ line[strcspn(line,"\n")]=0; readg6(line,&g); info(&g,&I,1); cnt++;
    double S[64]; for(int v=0;v<g.n;v++){ S[v]=0; u64 a=g.adj[v]; while(a){int x=ctz(a); a&=a-1; S[v]+=pow(I.deg[x],beta);} }
    double mW=1e9,mC=1e9;
    for(int u=0;u<g.n;u++){ u64 a=g.adj[u]; while(a){int v=ctz(a); a&=a-1; if(v<u) continue; int tri = popc(g.adj[u]&g.adj[v])>0; double w=2-tri;
      double al = pow(I.deg[v],beta)/S[u] + pow(I.deg[u],beta)/S[v];
      double sW=(I.p-1)*al - w, sC=(I.p-I.rad)*al - w; if(sW<mW)mW=sW; if(sC<mC)mC=sC; } }
    if(mW<wW){wW=mW; strcpy(eW,line);} if(mW<-1e-9) badW++;
    if(mC<wC){wC=mC; strcpy(eC,line);} if(mC<-1e-9) badC++; }
  printf("beta=%.2f graphs=%ld  (W)-edge bad=%ld worst=%.3f [%s]   conj-edge bad=%ld worst=%.3f [%s]\n",beta,cnt,badW,wW,eW,badC,wC,eC);
}
