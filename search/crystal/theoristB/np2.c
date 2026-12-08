// For w in [5,W], find P in [1,PMAX] with 4wP^2-2wP+1 a perfect square (n+2 square <=> collision-type with w'=4 family)
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
typedef unsigned long long u64; typedef unsigned __int128 u128;
static int issq(u128 x){ u64 r=(u64)sqrtl((long double)x); while((u128)r*r>x) r--; while((u128)(r+1)*(r+1)<=x) r++; return (u128)r*r==x; }
int main(int c,char**v){ int W=atoi(v[1]); u64 PM=strtoull(v[2],0,10); int shown=0;
 for(u64 w=5;w<=W;w++){ int cnt=0; u64 first=0;
  for(u64 P=1;P<=PM;P++){ u128 x=(u128)4*w*P*P-(u128)2*w*P+1; if(issq(x)){ if(!cnt) first=P; cnt++; } }
  if(cnt && shown<60){ printf("w=%llu sols=%d first P=%llu\n",w,cnt,first); shown++; }
 }
 return 0; }
