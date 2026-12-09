// enumerate 9x9 0/1 matrices A with A^2 = J (row sums 3), output distinct up to simple canonical check later
#include <stdio.h>
#include <string.h>
int n=9, A[9][9], cnt=0;
int P[9][9]; // P[i][j] = number of 2-paths i->?->j so far
int rows[9];
FILE *out;
int ok_row(int i){ // check partial: no P entry >1
  for(int j=0;j<n;j++) if(P[i][j]>1) return 0; return 1;}
// choose row i as 3-subset; maintain P
int sub[84][3], ns=0;
long long found=0;
void addrow(int i,int s,int sign){
  // row i contributes to P[i][*] via A[i][k]*A[k][*] for k rows already set, and to P[*][*] via columns
  (void)s;(void)sign;}
int check_full(){
  for(int i=0;i<n;i++)for(int j=0;j<n;j++){int c=0;for(int k=0;k<n;k++)c+=A[i][k]*A[k][j]; if(c!=1) return 0;} return 1;}
int partial_ok(int upto){ // rows 0..upto set; check for i,k<=upto: sum_k A[i][k]A[k][j] <=1 where k<=upto
  for(int i=0;i<=upto;i++)for(int j=0;j<n;j++){int c=0;for(int k=0;k<=upto;k++)c+=A[i][k]*A[k][j]; if(c>1) return 0;}
  // column sums <=3
  for(int j=0;j<n;j++){int c=0;for(int i=0;i<=upto;i++)c+=A[i][j]; if(c>3) return 0;}
  return 1;}
void rec(int i){
  if(i==n){ if(check_full()){ found++; for(int a=0;a<n;a++)for(int b=0;b<n;b++)fprintf(out,"%d",A[a][b]); fprintf(out,"\n"); if(found>=200000) {fclose(out); _exit(0);} } return; }
  for(int s=0;s<ns;s++){
    memset(A[i],0,sizeof A[i]); for(int t=0;t<3;t++)A[i][sub[s][t]]=1;
    if(i==0 && !(sub[s][0]==0&&sub[s][1]==1&&sub[s][2]==2)) continue; // WLOG row0 = {0,1,2}
    if(partial_ok(i)) rec(i+1);
  }
  memset(A[i],0,sizeof A[i]);
}
int main(){ out=fopen("cg9_mats.txt","w");
  for(int a=0;a<n;a++)for(int b=a+1;b<n;b++)for(int c=b+1;c<n;c++){sub[ns][0]=a;sub[ns][1]=b;sub[ns][2]=c;ns++;}
  rec(0); fclose(out); printf("found %lld\n",found); }
