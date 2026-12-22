/* sums over orders with k maximal elements (Section 9), small m, by exact enumeration of all orders on m points: ratio Z_{m+k,k}(z)/(main term) for k near the claimed threshold */
#include <stdio.h>
#include <string.h>
#include <math.h>
#include <complex.h>
typedef double complex C; static int n,np,pa[32],pb[32],ea[32],eb[32],ne; static unsigned char rch[8];
#define NK 6
static int ks[NK]; static C zz,acc[NK]; static double nrm; static long long cnt;
static C pw(C x,int k){C r=1;while(k){if(k&1)r*=x;x*=x;k>>=1;}return r;}
static void leaf(void){ cnt++; int full=(1<<n)-1,mx=0; unsigned char nb[8]={0};
  for(int i=0;i<n;i++){if(!rch[i])mx|=1<<i;nb[i]|=rch[i];for(int j=0;j<n;j++)if(rch[i]>>j&1)nb[j]|=1<<i;}
  C g[64]; g[0]=1; for(int s=1;s<=full;s++){int v=__builtin_ctz(s),r=s&(s-1);g[s]=g[r]+zz*g[r&~nb[v]];}
  C w=pw(zz,ne); for(int S=mx;;S=(S-1)&mx){double sg=__builtin_popcount(S)&1?-1:1; for(int q=0;q<NK;q++)acc[q]+=sg*w*pw(g[full&~S]/nrm,ks[q]); if(!S)break;} }
static void rec(int i){ if(i==np){leaf();return;} rec(i+1); for(int d=0;d<2;d++){int a=d?pb[i]:pa[i],b=d?pa[i]:pb[i]; if((rch[a]>>b&1)||(rch[b]>>a&1))continue; int ok=1;
  for(int e=0;e<ne&&ok;e++){int p=ea[e],q=eb[e];if((p==a||(rch[p]>>a&1))&&(q==b||(rch[b]>>q&1)))ok=0;} if(!ok)continue; unsigned char sv[8];memcpy(sv,rch,8);int add=(1<<b)|rch[b];
  for(int p=0;p<n;p++)if(p==a||(sv[p]>>a&1))rch[p]|=add; ea[ne]=a;eb[ne]=b;ne++;rec(i+1);ne--;memcpy(rch,sv,8);} }
static void go(int m){ n=m;np=0;for(int j=1;j<n;j++)for(int i=0;i<j;i++){pa[np]=i;pb[np]=j;np++;} memset(rch,0,8);ne=0;cnt=0;memset(acc,0,sizeof acc);rec(0);}
int main(void){ double g=(1+sqrt(5))/2; double th[3]={20,50,70};
  for(int t=0;t<3;t++)for(int m=2;m<=5;m++){ zz=cexp(_Complex_I*th[t]*M_PI/180); double q=cabs(1+zz),c1=log(3)/log(q/g); nrm=pow(q,m); int f[NK]={1,2,3,5,8,12}; for(int i=0;i<NK;i++)ks[i]=(int)ceil(c1*m*f[i])+ (i>0?0:1); go(m);
    printf("(a) th=%g m=%d C1=%.1f:",th[t],m,c1); for(int i=0;i<NK;i++)printf(" k=%d:%.4f",ks[i],cabs(acc[i])); puts(""); }
  zz=-1;nrm=4;int f[NK]={10,20,40,80,500,2110};memcpy(ks,f,sizeof f);go(5); printf("(b) m=5 orders=%lld:",cnt); for(int i=0;i<NK;i++)printf(" k=%d:%.6f",ks[i],cabs(acc[i])/120); puts("\nRESULT done"); return 0;}
