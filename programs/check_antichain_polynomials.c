/* independent check of the bounds for antichain polynomials (Section 9): all graphs with r<=6, random r<=12 near unions of K5; counts */
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#include <complex.h>
typedef unsigned u; static unsigned long long rs=1234567891011ULL; static unsigned long long rnd(void){rs^=rs<<13;rs^=rs>>7;rs^=rs<<17;return rs;}
static int r; static u nb[12]; static int IS[4096]; static double complex J[4096];
static double worsta=0,worstb=0; static long long ng=0,bad=0;
static int isK5u(u m){ while(m){int v=__builtin_ctz(m);u c=(nb[v]&m)|1u<<v; if(__builtin_popcount(c)!=5)return 0; for(u x=c;x;x&=x-1){int w=__builtin_ctz(x); if(((nb[w]&m)|1u<<w)!=c)return 0;} m&=~c;} return 1;}
static void test(int full5){ int N=1<<r; IS[0]=1; for(int s=1;s<N;s++){int v=__builtin_ctz(s);int q=s&(s-1);IS[s]=IS[q]-IS[q&~nb[v]];}
  static int a[4096]; a[0]=0; for(int s=1;s<N;s++){int v=__builtin_ctz(s);int q=s&(s-1);int x=a[q],y=1+a[q&~nb[v]];a[s]=x>y?x:y;} int tau=r-a[N-1];
  int d=r; for(int s=1;s<N;s++){int p=__builtin_popcount(s); if(p%5==0&&r-p<d&&isK5u(s))d=r-p;}
  double rho=pow(3,.25)*pow(4,-.2),b=pow(4,r/5.)*pow(rho,d); double q=abs(IS[N-1])/b; if(q>worsta)worsta=q; if(q>1+1e-9)bad++;
  double g=(1+sqrt(5))/2; double th[4]={0,40,60,71.9}; for(int t=0;t<4;t++){ double complex z=cexp(_Complex_I*th[t]*M_PI/180); J[0]=1; for(int s=1;s<N;s++){int v=__builtin_ctz(s);int k=s&(s-1);J[s]=J[k]+z*J[k&~nb[v]];}
    double qq=cabs(1+z); double B=pow(qq,r)*pow(g/qq,tau); double w=cabs(J[N-1])/B; if(w>worstb)worstb=w; if(w>1+1e-9)bad++; } ng++; }
int main(void){ for(r=1;r<=6;r++){int P=r*(r-1)/2; for(u c=0;c<(1u<<P);c++){for(int i=0;i<r;i++)nb[i]=0;int e=0;for(int j=1;j<r;j++)for(int i=0;i<j;i++,e++)if(c>>e&1){nb[i]|=1u<<j;nb[j]|=1u<<i;}test(0);}}
  printf("all graphs r<=6: %lld graphs, max |I(-1)|/bound=%.6f, max (b)=%.6f, bad=%lld\n",ng,worsta,worstb,bad); worsta=worstb=0;ng=0;
  for(int q=0;q<12000;q++){ r=7+rnd()%5; for(int i=0;i<r;i++)nb[i]=0; double p=(rnd()%1000)/1000.; int m=rnd()%3; for(int j=1;j<r;j++)for(int i=0;i<j;i++){int e= m? (i/5==j/5) : 0; if(m!=0){ if(rnd()%100<(u)(m==1?3:12))e^=1; } else e=(rnd()%1000)/1000.<p; if(e){nb[i]|=1u<<j;nb[j]|=1u<<i;}} test(0);}
  printf("random r=7..11: %lld graphs, max (a)=%.6f, max (b)=%.6f, bad=%lld\nRESULT done\n",ng,worsta,worstb,bad); return 0;}
