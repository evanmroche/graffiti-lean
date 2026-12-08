#include "lib.h"
// stats in dense regime: lavg > max(3, r-1). Report min slack of conjecture, (A), (D), and list near-tight.
int main(int argc,char**argv){ char line[256]; long cnt=0,nd=0; double minS=1e9,minA=1e9,minD=1e9; char ws[256]="",wa[256]="",wd[256]="";
  double thr = argc>1? atof(argv[1]) : 0.5;
  while(fgets(line,256,stdin)){ line[strcspn(line,"\n")]=0; Graph g; readg6(line,&g); Info I; info(&g,&I,1); cnt++;
    int n=I.n, r=I.rad, p=I.p; double la=(double)I.L/n;
    double sA = (p+1)/2.0 - la;           // (A) slack
    double sD = p - r - 2*la + 3;         // (D) slack
    if(sA<minA){minA=sA; strcpy(wa,line);} if(sD<minD){minD=sD; strcpy(wd,line);}
    double mx = r-1>3? r-1:3;
    if(la>mx+1e-9){ nd++; double s=p-r-la; if(s<minS){minS=s; sprintf(ws,"%s r=%d p=%d lavg=%.3f",line,r,p,la);} if(s<thr) printf("near %s n=%d r=%d p=%d L=%ld lavg=%.3f slack=%.3f\n",line,n,r,p,I.L,la,s); }
  }
  printf("graphs=%ld dense=%ld minslack(conj,dense)=%.4f [%s]\n minA=%.4f [%s] minD=%.4f [%s]\n",cnt,nd,minS,ws,minA,wa,minD,wd);
}
