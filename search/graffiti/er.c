#include "inv.h"
int main(){
  int qs[]={2,3,5,7};
  for(int qi=0;qi<4;qi++){ int q=qs[qi];
    int pts[64][3]; int np=0;
    for(int a=0;a<q;a++)for(int b=0;b<q;b++)for(int c=0;c<q;c++){
      int v[3]={a,b,c}; int f=-1; for(int k=0;k<3;k++) if(v[k]){f=k;break;} if(f<0) continue; if(v[f]!=1) continue;
      pts[np][0]=a;pts[np][1]=b;pts[np][2]=c; np++; }
    Graph g; memset(&g,0,sizeof g); g.n=np;
    for(int i=0;i<np;i++) for(int j=i+1;j<np;j++) if((pts[i][0]*pts[j][0]+pts[i][1]*pts[j][1]+pts[i][2]*pts[j][2])%q==0) addE(&g,i,j);
    int r=radius(&g),c4=hasC4(&g),p=pathnum(&g); double l=lavg(&g);
    printf("ER_%d n=%d rad=%d C4=%d lavg=%.4f path=%d need>=%.4f %s\n",q,np,r,c4,l,p,r+(c4?1:l),(p<r+(c4?1:l)-1e-9)?"COUNTEREXAMPLE":"ok"); fflush(stdout);
  }
}
