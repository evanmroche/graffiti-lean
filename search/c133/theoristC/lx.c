// r=2: for each centre c, max over y in B of l_X(y) (X = cross graph) compared with p-4. Table by (p, |A|): max of (maxlX - (p-4))
#include "lib.h"
int main(){ char line[256]; int tab[20][40]; for(int i=0;i<20;i++) for(int j=0;j<40;j++) tab[i][j]=-99; char ex[20][40][64]; 
  while(fgets(line,256,stdin)){ line[strcspn(line,"\n")]=0; Graph g; readg6(line,&g); int n=g.n; Info I; info(&g,&I,1); if(I.rad!=2) continue; int p=I.p;
    for(int c=0;c<n;c++){ if(I.ecc[c]!=2) continue; u64 A=g.adj[c]; int na=popc(A); u64 all=(1ULL<<n)-1, B=all&~A&~(1ULL<<c); int par[64]; u64 t=B; while(t){int y=ctz(t); t&=t-1; par[y]=ctz(g.adj[y]&A);} 
      int mx=0; t=B; while(t){int y=ctz(t); t&=t-1; u64 X=0; u64 q=g.adj[y]&B; while(q){int z=ctz(q); q&=q-1; if(par[z]!=par[y]) X|=1ULL<<z;} int dx=popc(X); int tx=0; u64 a=X; while(a){int z=ctz(a); a&=a-1; tx+=popc(g.adj[z]&X);} tx/=2; if(dx-tx>mx) mx=dx-tx; }
      int v=mx-(p-4); if(v>tab[p][na]){ tab[p][na]=v; strncpy(ex[p][na],line,63);} } }
  for(int p=3;p<20;p++){ int any=0; for(int a=0;a<40;a++) if(tab[p][a]>-99) any=1; if(!any) continue; printf("p=%d:",p); for(int a=2;a<14;a++) if(tab[p][a]>-99) printf(" |A|=%d:%+d",a,tab[p][a]); printf("\n"); }
}
