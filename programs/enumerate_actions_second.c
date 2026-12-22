/* Second program for the table of actions, by a different method: all strictly upper triangular 0/1 matrices, keep the transitive ones
   (naturally labelled orders); labelled orders are recovered with weight n!/e(P), e(P) = number of linear extensions.
   usage: ./enumerate_actions_second n */
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#define O 1000
static long long H[2][3][2*O]; static long double W[3][2*O];
int main(int c,char**v){int n=atoi(v[1]),m=n*(n-1)/2;long long f=1;for(int i=2;i<=n;i++)f*=i;
 for(unsigned long a=0;a<1ul<<m;a++){unsigned up[8]={0},dn[8]={0};int b=0;
  for(int i=0;i<n;i++)for(int j=i+1;j<n;j++,b++)if(a>>b&1){up[i]|=1u<<j;dn[j]|=1u<<i;}
  int ok=1;for(int i=0;i<n&&ok;i++)for(int j=i+1;j<n;j++)if(up[i]>>j&1&&(up[j]&~up[i])){ok=0;break;} if(!ok)continue;
  int N[8]={0};for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)if(up[i]>>j&1)N[__builtin_popcount(up[i]&dn[j])]++;
  long long e[128]={0};e[0]=1;for(int s=1;s<1<<n;s++)for(int i=0;i<n;i++)if(s>>i&1&&!(dn[i]&~s)&&!(up[i]&s))e[s]+=e[s^(1<<i)];
  int S[3]={N[0],N[0]-2*N[1]+N[2],N[0]-9*N[1]+16*N[2]-8*N[3]};
  for(int k=0;k<3;k++){H[1][k][O+S[k]]++;W[k][O+S[k]]+=(long double)f/e[(1<<n)-1];}
 }
 for(int k=0;k<3;k++)for(int s=0;s<2*O;s++)if(H[1][k][s]&&fabsl(W[k][s]-roundl(W[k][s]))>1e-6)puts("ROUND");
 for(int k=0;k<3;k++)for(int s=0;s<2*O;s++)if(H[1][k][s])printf("%d %d 0 %d %lld\n%d %d 1 %d %lld\n",n,k,s-O,llroundl(W[k][s]),n,k,s-O,H[1][k][s]);}
