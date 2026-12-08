// read graph6 line into Graph (n<=62)
#include "inv.h"
static int readg6(const char*s, Graph*g){ memset(g,0,sizeof *g); int n=s[0]-63; g->n=n; int k=1,bit=6,cur=0; 
  for(int j=1;j<n;j++) for(int a=0;a<j;a++){ if(bit==6){ cur=s[k++]-63; bit=0; } if((cur>>(5-bit))&1) addE(g,a,j); bit++; } return n; }
