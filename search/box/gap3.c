#include <stdio.h>
#include <stdlib.h>
typedef long long ll;
int main(int argc,char**argv){ ll N=atoll(argv[1]); ll *b1=malloc((N+1)*8),*b2=malloc((N+1)*8); for(ll i=0;i<=N;i++){b1[i]=b2[i]=1LL<<62;}
  for(ll a=1;a*a*a<=N;a++) for(ll b=a;a*b*b<=N;b++){ ll ab=a*b; for(ll c=b;ab*c<=N;c++){ ll n=ab*c, e=ab+c*(a+b); if(e<b1[n]){b2[n]=b1[n];b1[n]=e;} else if(e<b2[n]) b2[n]=e; } }
  ll hist[12]={0}; ll many=0;
  for(ll n=2;n<=N;n++){ if(b2[n]>=(1LL<<62)) continue; ll g=b2[n]-b1[n]; if(g<11) hist[g]++; else many++; if(g==0) printf("TIE n=%lld\n",n);}
  for(int g=0;g<11;g++) printf("gap %d: %lld\n",g,hist[g]); printf("gap>=11: %lld\n",many); }
