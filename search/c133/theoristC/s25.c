// Check the S(2,5) lemmas: rad 2, p<=5.  For every centre c:
//  S2: |A|>=4 => every y in B has l_X(y)<=1, and y with a cross edge has no sibling
//  S3: |A|=3, M nonempty => |Y2|<=1  (Y2 = vertices of B with two non-adjacent cross nbrs)
//  S4: |A|=3, M empty => G is Petersen (X has a hexagon) or sum_y (l_X(y)-1) <= 3
//  S5: L <= 3n, equality only for Petersen.  Also |A|>=2.
#include "lib.h"
int main(){ char line[256]; long cnt=0, f2=0,f3=0,f4=0,f5=0,fA=0, eqc=0; 
  while(fgets(line,256,stdin)){ line[strcspn(line,"\n")]=0; Graph g; readg6(line,&g); int n=g.n; Info I; info(&g,&I,1); if(I.rad!=2||I.p>5) continue; cnt++;
    if(I.L>3*n) { f5++; printf("S5 FAIL %s\n",line);} if(I.L==3*n){ eqc++; printf("equality: %s n=%d\n",line,n);} 
    for(int c=0;c<n;c++){ if(I.ecc[c]!=2) continue; u64 A=g.adj[c]; int na=popc(A); if(na<2){fA++;}
      u64 all=(1ULL<<n)-1, B=all&~A&~(1ULL<<c); int M=0; u64 t=A; while(t){int a=ctz(t); t&=t-1; M+=popc(g.adj[a]&A);} M/=2;
      int par[64]; t=B; while(t){int y=ctz(t); t&=t-1; par[y]=ctz(g.adj[y]&A);} 
      int sumex=0, nY2=0;
      t=B; while(t){int y=ctz(t); t&=t-1; u64 X=0, sib=0; u64 q=g.adj[y]&B; while(q){int z=ctz(q); q&=q-1; if(par[z]==par[y]) sib|=1ULL<<z; else X|=1ULL<<z;}
        int dx=popc(X); int tx=0; u64 a=X; while(a){int z=ctz(a); a&=a-1; tx+=popc(g.adj[z]&X);} tx/=2; int lx=dx-tx;
        sumex += lx-1; if(lx>=2) nY2++;
        if(na>=4){ if(lx>1){f2++; printf("S2 FAIL l_X %s c=%d\n",line,c);} if(dx>=1 && sib){f2++; printf("S2 FAIL sib %s c=%d\n",line,c);} }
      }
      if(na==3 && M>0 && nY2>1){ f3++; printf("S3 FAIL %s c=%d\n",line,c);} 
      if(na==3 && M==0 && !(n==10 && I.L==30) && sumex>3){ f4++; printf("S4 FAIL %s c=%d sumex=%d\n",line,c,sumex);} 
    }
  }
  printf("r=2,p<=5 graphs: %ld ; equality cases %ld ; failures S2=%ld S3=%ld S4=%ld S5=%ld |A|<2:%ld\n",cnt,eqc,f2,f3,f4,f5,fA);
}
