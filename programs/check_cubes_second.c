/* independent check of the cube decomposition (Section 5): exhaustive n<=6, random n=8 (exact sigma), random n=16..26 (sigma = other deterministic function of the edges at R),
   Step 6 claim, and controls with one rule dropped */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
typedef uint32_t u; typedef unsigned long long ull;
static ull rs=88172645463325252ULL; static ull rnd(void){rs^=rs<<13;rs^=rs>>7;rs^=rs<<17;return rs;} static double U(void){return (rnd()>>11)/9007199254740992.0;}
typedef struct{int fail,steps;unsigned char sg[32];u V;u J[32];u Fr[32];}D;
static int n,s_,mu,drop,mode; /* drop: 0 none,1 C1,2 C2,3 C3,4 Fr path cond,5 Fr bypass cond */
static int reachall(const u*o,u*r){ /* strict reach by edges o; returns 0 if cyclic */
  for(int i=0;i<n;i++)r[i]=o[i];
  for(int k=0;k<n;k++)for(int i=0;i<n;i++)if(r[i]>>k&1)r[i]|=r[k];
  for(int i=0;i<n;i++)if(r[i]>>i&1)return 0; return 1;}
static int hasse(const u*o){u r[32]; if(!reachall(o,r))return 0;
  for(int p=0;p<n;p++)for(u x=o[p];x;x&=x-1){int w=__builtin_ctz(x); if(r[w]&o[p])return 0;} return 1;}
static u Rset(const u*o){u R1=(s_>=32?~0u:((1u<<s_)-1)),nb[32]={0};
  for(int i=0;i<n;i++)for(u x=o[i];x;x&=x-1){int j=__builtin_ctz(x);nb[i]|=1u<<j;nb[j]|=1u<<i;}
  u R=R1;int c=0; for(int v=s_;v<n&&c<s_;v++)if(5*__builtin_popcount(nb[v]&R1)>=s_){R|=1u<<v;c++;} return R;}
static void sigma(const u*o,u R,unsigned char*b){
  int ea[400],eb[400],m=0; for(int i=0;i<n;i++)for(u x=o[i];x;x&=x-1){int j=__builtin_ctz(x); if((R>>i|R>>j)&1){ea[m]=i;eb[m]=j;m++;}}
  if(mode==0){ int best=1<<30; int t[32]; int N=1;for(int i=0;i<n;i++)N*=3;
    for(int c=0;c<N;c++){int d=c;for(int i=n-1;i>=0;i--){t[i]=1+d%3;d/=3;} int bad=0;for(int e=0;e<m&&bad<best;e++)bad+=t[eb[e]]!=t[ea[e]]+1; if(bad<best){best=bad;for(int i=0;i<n;i++)b[i]=t[i];if(!bad)break;}}
  } else { int best=1<<30; for(int st=0;st<6;st++){ int t[32]; for(int i=0;i<n;i++)t[i]=st==0?2:1+((i*7+st*5+i*i*st)%3);
      for(int sw=0;sw<6;sw++)for(int v=0;v<n;v++){int c[4]={0,0,0,0}; for(int e=0;e<m;e++){ if(ea[e]==v){for(int q=1;q<4;q++)c[q]+=t[eb[e]]!=q+1;} else if(eb[e]==v){for(int q=1;q<4;q++)c[q]+=q!=t[ea[e]]+1;} }
        int q=1; if(c[2]<c[q])q=2; if(c[3]<c[q])q=3; if(c[t[v]]>c[q])t[v]=q;}
      int bad=0;for(int e=0;e<m;e++)bad+=t[eb[e]]!=t[ea[e]]+1; if(bad<best){best=bad;for(int i=0;i<n;i++)b[i]=t[i];} } } }
/* optional hook for Step 6 */
static int hook=0; static u hX,hM,hA; static const u*hH; static long long hconf,hviol;
static void conflhook(int a,int b){ if((hX>>a|hX>>b)&1)return; hconf++; int pa=hA>>a&1,pb=hA>>b&1; if(pa!=pb){hviol++;return;}
  u other=(pa?~hA:hA)&~hM; for(int w=0;w<n;w++)if(other>>w&1){int na=(hH[a]>>w|hH[w]>>a)&1,nb=(hH[b]>>w|hH[w]>>b)&1; if(na&&nb){hviol++;return;}} }
static void compute(const u*H,D*d,const unsigned char*sgiven){
  memset(d,0,sizeof *d); u all=n==32?~0u:((1u<<n)-1); u R=Rset(H); if(sgiven)memcpy(d->sg,sgiven,n); else sigma(H,R,d->sg); const unsigned char*g=d->sg;
  u V=R; int st=0;
  for(;;){ u W=all&~V; for(int i=0;i<n;i++)d->J[i]=(V>>i&1)?H[i]:(H[i]&V);
    u r[32]; reachall(d->J,r); u byp[32]; memset(byp,0,sizeof byp); /* byp[u] = set of v with (p,q) in J, p<=u, v<=q */
    u co[32]; for(int q=0;q<n;q++){co[q]=1u<<q; for(int v=0;v<n;v++)if(r[v]>>q&1)co[q]|=1u<<v;}
    u ed[32]; for(int p=0;p<n;p++){ed[p]=0;for(u x=d->J[p];x;x&=x-1)ed[p]|=co[__builtin_ctz(x)];}
    for(int a=0;a<n;a++)for(int p=0;p<n;p++)if(p==a||(r[p]>>a&1))byp[a]|=ed[p];
    int ca=-1,cb=-1; for(int a=0;a<n&&ca<0;a++)if(W>>a&1)for(int b=0;b<n;b++)if((W>>b&1)&&a!=b){
        int c1=(H[a]>>b&1)&&g[b]!=g[a]+1, c2=(r[a]>>b&1)&&g[a]>=g[b], c3=g[a]==1&&g[b]==3&&(byp[a]>>b&1);
        if(drop==1)c1=0; if(drop==2)c2=0; if(drop==3)c3=0;
        if(hook&&(c1||c2||c3))conflhook(a,b);
        if((c1||c2||c3)){ca=a;cb=b;break;}}
    if(ca>=0){V|=1u<<ca|1u<<cb;st++; if(st>=mu){d->fail=1;d->steps=st;d->V=V;return;} continue;}
    d->V=V;d->steps=st;
    for(int a=0;a<n;a++)if(W>>a&1)for(int b=0;b<n;b++)if((W>>b&1)&&a!=b&&g[b]==g[a]+1){ int x1=(r[a]>>b&1),x2=(byp[a]>>b&1); if(drop==4)x1=0; if(drop==5)x2=0; if(!x1&&!x2)d->Fr[a]|=1u<<b; }
    return; } }
static int same(const D*a,const D*b){return !b->fail&&a->V==b->V&&!memcmp(a->sg,b->sg,n)&&!memcmp(a->J,b->J,4*n)&&!memcmp(a->Fr,b->Fr,4*n);}
static long long nH,nf,minl,frs,stepd,viol; static double cube;
static void checkall(const u*H,int rnds){ /* single toggles of every free pair (they generate the interval), plus random subsets */
  D d,e; compute(H,&d,0); nH++; if(d.fail){nf++;return;} if(d.steps)stepd++;
  int k=0,eq=1; for(int i=0;i<n;i++){ if((H[i]&~(d.J[i]|d.Fr[i]))||(d.J[i]&~H[i])||(d.J[i]&d.Fr[i]))viol++; k+=__builtin_popcount(d.Fr[i]); if(H[i]!=d.J[i])eq=0;}
  frs+=k; if(eq){minl++;cube+=(double)(1ULL<<(k>62?62:k));}
  u T[32]; if(!rnds){ for(int i=0;i<n;i++)for(u x=d.Fr[i];x;x&=x-1){memcpy(T,H,4*n);T[i]^=x&-x; if(!hasse(T)){viol++;continue;} compute(T,&e,0); if(!same(&d,&e))viol++;} }
  else for(int q=0;q<rnds;q++){for(int i=0;i<n;i++)T[i]=d.J[i]|(d.Fr[i]&(q==0?~0u:(u)rnd())); if(!hasse(T)){viol++;continue;} compute(T,&e,0); if(!same(&d,&e))viol++;} }
static void rec(int i,int j,u*H){ if(j==n){checkall(H,0);return;} int ni=i+1,nj=j; if(ni==nj){ni=0;nj++;}
  rec(ni,nj,H); H[i]|=1u<<j; if(hasse(H))rec(ni,nj,H); H[i]&=~(1u<<j); H[j]|=1u<<i; if(hasse(H))rec(ni,nj,H); H[j]&=~(1u<<i); }
static void zero(void){nH=nf=minl=frs=stepd=viol=0;cube=0;}
static void rep(const char*t){printf("%s n=%d s=%d mu=%d drop=%d: H=%lld fail=%lld nonfail=%lld sum2^Fr(minimal)=%.0f steps>0:%lld free=%lld VIOL=%lld\n",t,n,s_,mu,drop,nH,nf,nH-nf,cube,stepd,frs,viol);fflush(stdout);}
static void randH(u*H,double pl,double pn,int*ord,int*lay){ memset(H,0,4*32); for(int i=0;i<n;i++)ord[i]=i; for(int i=n-1;i>0;i--){int j=rnd()%(i+1);int t=ord[i];ord[i]=ord[j];ord[j]=t;}
  for(int i=0;i<n;i++)lay[ord[i]]=i<n/4?1:i<3*n/4?2:3; int L[1000][2],m=0; for(int i=0;i<n;i++)for(int j=i+1;j<n;j++){int a=ord[i],b=ord[j]; double p=lay[b]==lay[a]+1?pl:pn; if(U()<p){L[m][0]=a;L[m][1]=b;m++;}}
  for(int i=m-1;i>0;i--){int j=rnd()%(i+1);int a=L[i][0],b=L[i][1];L[i][0]=L[j][0];L[i][1]=L[j][1];L[j][0]=a;L[j][1]=b;}
  for(int e=0;e<m;e++){H[L[e][0]]|=1u<<L[e][1]; if(!hasse(H))H[L[e][0]]&=~(1u<<L[e][1]);} }
int main(int c,char**v){ int job=atoi(v[1]); u H[32]={0}; int ord[32],lay[32];
  if(job==0){ mode=0; for(n=2;n<=5;n++)for(s_=1;s_<n;s_++)for(mu=1;mu<=3;mu++){zero();rec(0,1,H); if(viol||cube!=(double)(nH-nf)||n==5)rep("exh");} }
  if(job==1){ mode=0; n=6; int a[3][2]={{1,2},{2,2},{1,1}}; for(int q=0;q<atoi(v[2]);q++){s_=a[q][0];mu=a[q][1];zero();rec(0,1,H);rep("exh");} }
  if(job==2){ mode=0; n=5;s_=1;mu=3; for(drop=1;drop<=5;drop++){zero();rec(0,1,H);rep("control");} n=6;mu=3; drop=0;}
  if(job==3){ mode=0; n=8; for(s_=1;s_<=2;s_++)for(mu=1;mu<=3;mu+=2){zero();for(int q=0;q<600;q++){randH(H,.3+.6*U(),.15*U(),ord,lay);checkall(H,4);}rep("rnd exact");}
    mode=1; for(n=16;n<=26;n+=5)for(s_=1;s_<=3;s_++){mu=1+n/6;zero();for(int q=0;q<3000;q++){randH(H,.2+.7*U(),.1*U(),ord,lay);checkall(H,6);}rep("rnd large");}
    n=21;s_=2;mu=5; for(drop=1;drop<=5;drop++){zero();for(int q=0;q<3000;q++){randH(H,.2+.7*U(),.1*U(),ord,lay);checkall(H,6);}rep("control large");} }
  if(job==4){ hook=1; mode=1; n=24; mu=20; long long skipped=0; for(int q=0;q<60000;q++){ s_=1+rnd()%3; randH(H,.1+.8*U(),.25*U(),ord,lay); u A=0,M=0,X; unsigned char sg[32];
      for(int i=0;i<n;i++){ if(lay[i]==2)A|=1u<<i; } for(int e=0;e<3;e++){int w=rnd()%n; M|=1u<<w; if(rnd()&1)A^=1u<<w;} X=M; for(int i=0;i<n;i++)sg[i]=lay[i]; for(int e=0;e<3;e++){int w=rnd()%n; X|=1u<<w; }
      for(int i=0;i<n;i++)if(X>>i&1)sg[i]=1+rnd()%3; hX=X;hM=M;hA=A;hH=H; D d; compute(H,&d,sg);} printf("Step6 claim: conflicts outside X tested=%lld violations=%lld\n",hconf,hviol); }
  puts("RESULT done"); return 0; }
