/* independent check: backtracking over sets of links (n<=7), exact Z_n(z), Z_{n,k}(z), the formula for Z_{n,k} (Section 9), values to n=9 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
typedef long long ll; typedef __int128 L;
static int n,np,pa[32],pb[32]; static unsigned char rch[8]; /* strict up-sets */
static int ea[32],eb[32],ne;
#define NZ 3
static const ll Z[NZ]={-1,2,-3};
static ll cnt; static L dir[NZ][10]; /* direct Z_{n,k}(z) */
static L f4[NZ][10][10];             /* f4[z][m][k] = sum_Q z^N0 sum_S (-1)^|S| f(Q\S)^k */
static ll binom(int a,int b){ll r=1;for(int i=0;i<b;i++)r=r*(a-i)/(i+1);return r;}
static void pr(L x){if(x<0){putchar('-');x=-x;}char s[50];int i=0;do{s[i++]='0'+(int)(x%10);x/=10;}while(x);while(i)putchar(s[--i]);}
static void leaf(void){
  cnt++; int full=(1<<n)-1,mx=0; unsigned char nb[8]={0};
  for(int i=0;i<n;i++){ if(!rch[i])mx|=1<<i; nb[i]|=rch[i]; for(int j=0;j<n;j++)if(rch[i]>>j&1)nb[j]|=1<<i; }
  int k0=__builtin_popcount(mx);
  for(int t=0;t<NZ;t++){ ll z=Z[t]; L w=1; for(int i=0;i<ne;i++)w*=z; dir[t][k0]+=w;
    int g[128]; g[0]=1;
    for(int s=1;s<=full;s++){int v=__builtin_ctz(s);int r=s&(s-1);g[s]=g[r]+(int)z*g[r&~nb[v]];}
    int kmax=9-n; for(int S=mx;;S=(S-1)&mx){ L p=1; ll x=g[full&~S]; int sg=__builtin_popcount(S)&1;
      for(int k=1;k<=kmax;k++){p*=x; f4[t][n][k]+= sg?-w*p:w*p;} if(!S)break; } }
}
static void rec(int i){
  if(i==np){leaf();return;}
  rec(i+1);
  for(int d=0;d<2;d++){ int a=d?pb[i]:pa[i], b=d?pa[i]:pb[i];
    if((rch[a]>>b&1)||(rch[b]>>a&1))continue;
    int ok=1; for(int e=0;e<ne&&ok;e++){int p=ea[e],q=eb[e]; if((p==a||(rch[p]>>a&1))&&(q==b||(rch[b]>>q&1)))ok=0;}
    if(!ok)continue;
    unsigned char sv[8]; memcpy(sv,rch,8); int add=(1<<b)|rch[b];
    for(int p=0;p<n;p++)if(p==a||(sv[p]>>a&1))rch[p]|=add;
    ea[ne]=a;eb[ne]=b;ne++; rec(i+1); ne--; memcpy(rch,sv,8); }
}
int main(void){
  L Zk[NZ][10][11]; memset(Zk,0,sizeof Zk);
  for(n=1;n<=7;n++){ np=0; for(int j=1;j<n;j++)for(int i=0;i<j;i++){pa[np]=i;pb[np]=j;np++;}
    memset(rch,0,8);ne=0;cnt=0;memset(dir,0,sizeof dir); rec(0);
    printf("n=%d orders=%lld ",n,cnt); for(int t=0;t<NZ;t++){L s=0;for(int k=1;k<=n;k++){Zk[t][n][k]=dir[t][k];s+=dir[t][k];} printf(" Z(%lld)=",Z[t]);pr(s);} puts("");
  }
  int bad=0;
  for(int N=1;N<=9;N++){ for(int t=0;t<NZ;t++){ L tot=0; for(int k=1;k<=N;k++){ int m=N-k; L v;
        if(m==0)v=1; else if(m<=7)v=(L)binom(N,k)*f4[t][m][k];
        else { v=0; L p=1; for(int j=1;j<=m;j++){p*=Z[t]; v+=p*Zk[t][m][j];} v*=N; } /* k=1 */
        if(N<=7){ if(v!=Zk[t][N][k]){bad++;} } else Zk[t][N][k]=v; tot+=v; }
      if(N>=8){printf("N=%d by the formula: Z(%lld)=",N,Z[t]);pr(tot);puts("");} } }
  printf("RESULT mismatches with the formula for Z_{n,k}, for n<=7: %d\n",bad); return 0;
}
