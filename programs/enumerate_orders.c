/* enumerate_orders.c: all isomorphism classes Q of partial orders on m<=MMAX points with L(Q)=number of labelled copies.
   Then (a) polynomials sum z^{links} split by number of maximal elements, n<=MMAX+2;
        (b) Z_n(-1) by the min/max formula, n<=MMAX+3 (needs only classes with m<=MMAX and one-point extensions).
   usage: ./enumerate_orders MMAX outfile   (outfile columns: n, number of maximal elements, number of links, number of labelled orders) */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
typedef uint64_t u64; typedef uint32_t u32; typedef __int128 i128; typedef long long ll;
#define PC __builtin_popcount
#define NX 13
static int n; static u32 B[NX],A[NX];
static u64 mix(u64 x){x^=x>>31;x*=0x7fb5d329728ea185ULL;x^=x>>27;x*=0x81dadef4bc2dd44dULL;x^=x>>33;return x;}
static u64 best; 
static void leafkey(const int*ord){ /* ord[pos]=vertex */
  int pos[NX]; for(int i=0;i<n;i++)pos[ord[i]]=i; u64 k=0; int off=0;
  for(int i=0;i<n;i++){u32 b=B[ord[i]],m=0; while(b){int j=__builtin_ctz(b);b&=b-1;m|=1u<<pos[j];} k|=((u64)m)<<off; off+=i;}
  if(k<best)best=k; }
static void refine(u64*c){ int prev=-1; for(int it=0;it<n;it++){ u64 d[NX]; for(int i=0;i<n;i++){u64 s=0,t=0;u32 b=B[i];while(b){int j=__builtin_ctz(b);b&=b-1;s+=mix(c[j]+17);}b=A[i];while(b){int j=__builtin_ctz(b);b&=b-1;t+=mix(c[j]+91);} d[i]=mix(c[i]*3+mix(s)*5+mix(t+7));}
   int k=0; for(int i=0;i<n;i++){int f=1;for(int j=0;j<i;j++)if(d[j]==d[i]){f=0;break;}k+=f;} memcpy(c,d,sizeof(u64)*n); if(k==prev||k==n)break; prev=k; } }
static void rec(u64*c){ int ord[NX]; for(int i=0;i<n;i++)ord[i]=i;
  for(int i=1;i<n;i++){int v=ord[i],j=i-1; while(j>=0&&( PC(B[ord[j]])>PC(B[v])||(PC(B[ord[j]])==PC(B[v])&&c[ord[j]]>c[v]))){ord[j+1]=ord[j];j--;}ord[j+1]=v;}
  int i=0; while(i<n){int j=i+1; while(j<n&&c[ord[j]]==c[ord[i]]&&PC(B[ord[j]])==PC(B[ord[i]]))j++; 
    if(j>i+1){ int tw=1; for(int t=i+1;t<j;t++)if(B[ord[t]]!=B[ord[i]]||A[ord[t]]!=A[ord[i]]){tw=0;break;}
      if(!tw){ for(int t=i;t<j;t++){int dup=0; for(int s=i;s<t;s++)if(B[ord[s]]==B[ord[t]]&&A[ord[s]]==A[ord[t]]){dup=1;break;} if(dup)continue;
          u64 d[NX]; memcpy(d,c,sizeof(u64)*n); d[ord[t]]=mix(d[ord[t]]+12345); refine(d); rec(d);} return; } }
    i=j; }
  leafkey(ord); }
static u64 canon(void){ u64 c[NX]; for(int i=0;i<n;i++)c[i]=mix(PC(B[i])*64+PC(A[i])+1); refine(c); best=~0ULL; rec(c); return best; }
static void unpack(u64 k,int m,u32*b){int off=0;for(int i=0;i<m;i++){b[i]=(k>>off)&((1u<<i)-1);off+=i;}}
static void ups(int m,const u32*b,u32*a){for(int i=0;i<m;i++)a[i]=0;for(int i=0;i<m;i++){u32 x=b[i];while(x){int j=__builtin_ctz(x);x&=x-1;a[j]|=1u<<i;}}}
static int nid; static u32 ids[1<<NX];
static void ideals(int m,const u32*b){ nid=1; ids[0]=0; for(int i=0;i<m;i++){int k=nid; for(int t=0;t<k;t++)if((b[i]&~ids[t])==0)ids[nid++]=ids[t]|(1u<<i);} }
static int maxs(u32 J,const u32*a){int c=0;u32 x=J;while(x){int j=__builtin_ctz(x);x&=x-1;if(!(a[j]&J))c++;}return c;}
static int mins(u32 J,const u32*b){int c=0;u32 x=J;while(x){int j=__builtin_ctz(x);x&=x-1;if(!(b[j]&J))c++;}return c;}
static int links(int m,const u32*b,const u32*a){int c=0;for(int i=0;i<m;i++)c+=maxs(b[i],a);return c;}
typedef struct{u64 k;ll w;}ent; static ent*tab; static u64 cap; 
static ent*slot(u64 k){u64 h=mix(k+1)&(cap-1);while(tab[h].w&&tab[h].k!=k)h=(h+1)&(cap-1);tab[h].k=k;return tab+h;}
static ent*lst[NX]; static ll cnt[NX];
static void pr(i128 x){char s[60];int p=59;s[p]=0;int neg=x<0;if(neg)x=-x;if(!x)s[--p]='0';while(x){s[--p]='0'+(int)(x%10);x/=10;}if(neg)s[--p]='-';printf("%s",s+p);}
static i128 fact(int k){i128 r=1;while(k>1)r*=k--;return r;}
static int f[1<<NX];
static void ftab(int m,const u32*b){f[0]=1;for(u32 M=1;M<(1u<<m);M++){int i=31-__builtin_clz(M);u32 r=M&~(1u<<i);f[M]=f[r]-f[r&~b[i]];}}
static ll ipow(ll x,int e){ll r=1;while(e--)r*=x;return r;}
/* sum over filters F1..Fr of signs * (signed ideals meeting all)^s */
static int nf; static u32 fl[1<<NX]; static int fs[1<<NX];
static i128 Grs(int m,int r,int s){ u32 full=(1u<<m)-1; i128 tot=0;
  if(r==1){for(int i=0;i<nf;i++)tot+=fs[i]*(i128)ipow(f[full]-f[full&~fl[i]],s);return tot;}
  if(r==2){for(int i=0;i<nf;i++)for(int j=0;j<nf;j++)tot+=fs[i]*fs[j]*(i128)ipow(f[full]-f[full&~fl[i]]-f[full&~fl[j]]+f[full&~(fl[i]|fl[j])],s);return tot;}
  int id[8]={0}; while(1){ ll g=0;int sg=1; for(int t=0;t<r;t++)sg*=fs[id[t]];
     for(int S=0;S<(1<<r);S++){u32 u=0;for(int t=0;t<r;t++)if(S>>t&1)u|=fl[id[t]]; g+=(PC(S)&1?-1:1)*f[full&~u];}
     tot+=sg*(i128)ipow(g,s); int t=0; while(t<r&&++id[t]==nf){id[t]=0;t++;} if(t==r)break;} return tot; }
static void filters(int m,const u32*b){u32 full=(1u<<m)-1;ideals(m,b);nf=nid;for(int i=0;i<nid;i++){fl[i]=full&~ids[i];fs[i]=mins(fl[i],b)&1?-1:1;}}
int main(int argc,char**argv){ int MM=atoi(argv[1]); const char*out=argv[2]; setvbuf(stdout,0,_IOLBF,0);
  ll sz[]={1,1,2,5,16,63,318,2045,16999,183231,2567284};
  lst[0]=calloc(1,sizeof(ent)); lst[0][0].w=1; cnt[0]=1;
  for(int m=0;m<MM;m++){ cap=64; while(cap<(u64)sz[m+1]*3/2)cap*=2; tab=calloc(cap,sizeof(ent));
    for(ll q=0;q<cnt[m];q++){ u32 b[NX]; unpack(lst[m][q].k,m,b); ideals(m,b); int ni=nid;
      for(int t=0;t<ni;t++){ n=m+1; memcpy(B,b,sizeof(u32)*m); B[m]=ids[t]; ups(n,B,A); slot(canon())->w+=lst[m][q].w; } }
    ll c=0; for(u64 i=0;i<cap;i++)if(tab[i].w)c++; lst[m+1]=malloc(sizeof(ent)*c); c=0; i128 tot=0;
    for(u64 i=0;i<cap;i++)if(tab[i].w){ u32 b[NX],a[NX]; unpack(tab[i].k,m+1,b); ups(m+1,b,a); int M=0; for(int j=0;j<=m;j++)M+=!a[j]; i128 w=(i128)tab[i].w*(m+1); if(w%M){puts("DIV");return 1;} tab[i].w=(ll)(w/M); tot+=tab[i].w; lst[m+1][c++]=tab[i]; }
    free(tab); cnt[m+1]=c; printf("m=%d classes=%lld labelled=",m+1,c); pr(tot); puts(""); }
  /* (a) polynomials */
  FILE*fo=fopen(out,"w");
  for(int N=2;N<=MM+2;N++){ int m=N-2; static i128 acc[NX+1][40][170]; memset(acc,0,sizeof acc);
    for(ll q=0;q<cnt[m];q++){ u32 b[NX],a[NX]; unpack(lst[m][q].k,m,b); ups(m,b,a); int lk=links(m,b,a); u32 full=(1u<<m)-1,mx=0,mn=0; for(int i=0;i<m;i++){if(!a[i])mx|=1u<<i;if(!b[i])mn|=1u<<i;}
      ideals(m,b); static int lj[1<<NX],lf[1<<NX]; for(int i=0;i<nid;i++){lj[i]=maxs(ids[i],a);lf[i]=mins(full&~ids[i],b);} ll w=lst[m][q].w; u32 iso=mx&mn;
      for(int j=0;j<nid;j++){u32 J=ids[j]; int mj=PC(mx&~J); for(int g=0;g<nid;g++){u32 F=full&~ids[g]; int l=lk+lj[j]+lf[g]; int nmn=PC(mn&~F),is=PC(iso&~(F|J));
         if(F&J){acc[mj+1][l][(mj+1)*(nmn+1)-is]+=w;}
         else { acc[mj+1][l+1][(mj+1)*(nmn+1)-is]+=w; int xi=(F==0),yi=(J==0); acc[mj+1+xi][l][(mj+1+xi)*(nmn+1+yi)-is-xi-yi]+=w; } } } }
    i128 sm=0; for(int k=1;k<=N;k++){ for(int l=0;l<40;l++){ i128 num=0,D=1; /* sum acc*N(N-1)/pairs exactly over lcm */
          static const ll LC=0; (void)LC; i128 L=1; for(int p=2;p<170;p++)if(acc[k][l][p]){i128 x=L,y=p;while(y){i128 t=x%y;x=y;y=t;}L=L/x*p;} 
          for(int p=1;p<170;p++)if(acc[k][l][p])num+=acc[k][l][p]*(L/p); D=L; num*=N*(N-1); if(num%D){printf("DIV2 %d %d %d\n",N,k,l);} num/=D; if(num){fprintf(fo,"%d %d %d %lld\n",N,k,l,(ll)num);sm+=num;} } }
    printf("poly n=%d total=",N); pr(sm); puts(""); }
  fclose(fo);
  /* (b) Z_n(-1) */
  static i128 S[NX+1][NX+1][NX+1]; int NM=MM+3;
  for(int m=0;m<=MM;m++)for(ll q=0;q<cnt[m];q++){u32 b[NX],a[NX];unpack(lst[m][q].k,m,b);ups(m,b,a);int sg=links(m,b,a)&1?-1:1;ftab(m,b);filters(m,b);
     for(int r=1;m+2*r<=NM;r++)for(int s=r;m+r+s<=NM;s++)S[m][r][s]+=(i128)sg*lst[m][q].w*Grs(m,r,s);}
  { int m=MM+1; i128 ac[NX+1]={0}; for(ll q=0;q<cnt[MM];q++){u32 b[NX],a[NX];unpack(lst[MM][q].k,MM,b);ideals(MM,b);int ni=nid;static u32 id2[1<<NX];memcpy(id2,ids,sizeof(u32)*ni);
      for(int t=0;t<ni;t++){b[MM]=id2[t];ups(m,b,a);int M=0;for(int j=0;j<m;j++)M+=!a[j];int sg=links(m,b,a)&1?-1:1;ftab(m,b);filters(m,b);ac[M]+=(i128)sg*lst[MM][q].w*Grs(m,1,1);} }
    i128 L=27720,t=0;for(int M=1;M<=m;M++)t+=ac[M]*(L/M); t*=m; if(t%L)puts("DIV3"); S[m][1][1]=t/L; }
  for(int N=1;N<=NM;N++){ i128 z=(N&1)?1:-1; for(int r=1;r<N;r++)for(int s=1;r+s<=N;s++){int m=N-r-s;i128 g=r<=s?S[m][r][s]:S[m][s][r]; z+=((r+s)&1?-1:1)*(fact(N)/(fact(r)*fact(s)*fact(m)))*g;} printf("Z_%d(-1)=",N);pr(z);puts("");}
}
