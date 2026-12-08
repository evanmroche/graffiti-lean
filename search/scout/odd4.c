#include "../graffiti/inv.h"
int main(){ Graph g; memset(&g,0,sizeof g); int sets[64], k=0; for(int m=0;m<128;m++) if(popc(m)==3) sets[k++]=m; g.n=k;
 for(int a=0;a<k;a++) for(int b=a+1;b<k;b++) if(!(sets[a]&sets[b])) addE(&g,a,b);
 printf("n=%d C4=%d rad=%d lavg=%.3f\n",g.n,hasC4(&g),radius(&g),lavg(&g)); fflush(stdout); int p=pathnum(&g); printf("path=%d score=%.3f\n",p,radius(&g)+lavg(&g)-p); }
