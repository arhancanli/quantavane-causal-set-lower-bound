/* second enumeration: every labelled poset on [n] once, by inserting element m with a down-set Dn and an
   up-set Up (Dn below Up). Output: histogram of the action value for 3 actions and 3 ensembles.
   ens 0 labelled, 1 natural (Up empty at every step), 2 sum of |Aut| (n<=6) = n! * unlabelled histogram */
#include <stdio.h>
#include <stdlib.h>
#define OFF 1000
static int N; static unsigned up[9],dn[9]; static long long H[3][3][2*OFF]; static long long maxneg[3];
static int perm[720][6],np=0,maxsum4=0;
static void perms(int k,int*p,int used){ if(k==N){for(int i=0;i<N;i++)perm[np][i]=p[i];np++;return;}
  for(int i=0;i<N;i++) if(!(used>>i&1)){p[k]=i;perms(k+1,p,used|1<<i);} }
static void leaf(int nat){ int c[9]={0};
  for(int x=0;x<N;x++) for(unsigned u=up[x];u;u&=u-1){int y=__builtin_ctz(u); c[__builtin_popcount(up[x]&dn[y])]++;}
  int S[3]={c[0],c[0]-2*c[1]+c[2],c[0]-9*c[1]+16*c[2]-8*c[3]};
  int s4=c[0]+c[1]+c[2]+c[3]; if(s4>maxsum4)maxsum4=s4;
  long long a=0;
  if(N<=6){ for(int q=0;q<np;q++){int ok=1; for(int x=0;x<N&&ok;x++){unsigned v=0; for(unsigned u=up[x];u;u&=u-1)v|=1u<<perm[q][__builtin_ctz(u)]; if(v!=up[perm[q][x]])ok=0;} a+=ok;} }
  for(int k=0;k<3;k++){H[k][0][OFF+S[k]]++; if(nat)H[k][1][OFF+S[k]]++; H[k][2][OFF+S[k]]+=a; if(-S[k]>maxneg[k])maxneg[k]=-S[k];} }
static void rec(int m,int nat){ if(m==N){leaf(nat);return;}
  unsigned full=(1u<<m)-1;
  for(unsigned d=0;d<=full;d++){ int ok=1; unsigned common=full; for(unsigned t=d;t;t&=t-1){int y=__builtin_ctz(t); if(dn[y]&~d){ok=0;break;} common&=up[y];}
    if(!ok)continue; common&=~d;
    for(unsigned u=common;;u=(u-1)&common){ int g=1; for(unsigned t=u;t;t&=t-1) if(up[__builtin_ctz(t)]&~u){g=0;break;}
      if(g){ up[m]=u;dn[m]=d; for(unsigned t=d;t;t&=t-1)up[__builtin_ctz(t)]|=1u<<m; for(unsigned t=u;t;t&=t-1)dn[__builtin_ctz(t)]|=1u<<m;
        rec(m+1,nat&&u==0);
        for(unsigned t=d;t;t&=t-1)up[__builtin_ctz(t)]&=~(1u<<m); for(unsigned t=u;t;t&=t-1)dn[__builtin_ctz(t)]&=~(1u<<m);} 
      if(!u)break; } } }
int main(int c,char**v){N=atoi(v[1]); int p[6]; if(N<=6)perms(0,p,0); rec(0,1);
  for(int k=0;k<3;k++)for(int e=0;e<3;e++)for(int s=0;s<2*OFF;s++)if(H[k][e][s])printf("%d %d %d %d %lld\n",N,k,e,s-OFF,H[k][e][s]);
  fprintf(stderr,"n=%d max(-S)= %lld %lld %lld max(N0+..+N3)=%d\n",N,maxneg[0],maxneg[1],maxneg[2],maxsum4);}
