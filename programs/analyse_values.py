import math, cmath, collections
from fractions import Fraction
try:
    import numpy as np
except Exception: np=None
P=collections.defaultdict(lambda: collections.defaultdict(dict))
for L in open('links_table.txt'):
    n,k,l,c=map(int,L.split()); P[n][k][l]=c
def coef(n):
    d=collections.Counter()
    for k in P[n]:
        for l,c in P[n][k].items(): d[l]+=c
    return d
print('Z_n(-1):',[sum(c*(-1)**l for l,c in coef(n).items()) for n in range(2,12)])
print('coeffs n=4,5:',sorted(coef(4).items()),sorted(coef(5).items()))
print('top coeff n=11:',max(coef(11).items()))
def ev(n,z): return sum(c*z**l for l,c in coef(n).items())
def lg(x): return math.log2(abs(x)) if x else float('-inf')
print('theta/deg : (log2|Z_n| - log2|Z_{n-2}|)/(n-1), i.e. 4h if |Z|=2^{h n^2+an}; n=9,11 | log2|Z11|/121 | zeros info')
for deg in range(0,181,15):
    z=cmath.exp(1j*math.radians(deg)); s=[lg(ev(n,z)) for n in range(2,12)]  # s[i] n=i+2
    # second difference of log2|Z_n| at step 2: 8h
    sd=[(s[i+2]-2*s[i]+s[i-2])/8 for i in range(2,len(s)-2)]
    print(deg,'log2|Z_n| n=7..11:',['%.2f'%x for x in s[5:]],' KR h=1/4 log2|1+z|=%.3f'%(0.25*lg(1+z) if deg<180 else float('nan')))
if np is not None:
    for n in range(5,12):
        c=coef(n); D=max(c); a=[float(c.get(l,0)) for l in range(D,-1,-1)]
        r=np.roots(a); r=r[np.argsort(abs(np.angle(r)))]
        near=r[(abs(abs(r)-1)<0.5)]
        m=min(r,key=lambda w:abs(w-1))
        print('n',n,'deg',D,'smallest |arg| of zero %.1f deg'%math.degrees(abs(np.angle(r[0]))),'zero nearest 1: %.3f%+.3fi dist %.3f'%(m.real,m.imag,abs(m-1)),'zeros with | |z|-1|<.5, min arg %.1f'%(math.degrees(min(abs(np.angle(near)))) if len(near) else -1))
# Mahler/Poisson: fraction of circle with |Z_n|>1 etc
for n in (9,10,11):
    M=3600; v=[lg(ev(n,cmath.exp(2j*math.pi*(i+.5)/M))) for i in range(M)]
    tot=lg(sum(coef(n).values()))
    print('n',n,'mean of log2|Z_n| over circle %.2f'%(sum(v)/M),'log2|Omega_n| %.2f'%tot,'min %.2f'%min(v),'two-layer log2 at -1:0; share of circle with log2|Z|>n log2 n: %.3f'%(sum(x>n*math.log2(n) for x in v)/M))
# exact-k-maximal pieces at z=-1
for n in (8,9,10,11):
    print('n',n,'Z_{n,k}(-1):',[sum(c*(-1)**l for l,c in P[n][k].items()) for k in range(1,n+1)])
# class X_n: P minus its maximal elements is a disjoint union of chains (exact k maximal), at z=-1
def X(n,cset=None):
    out=[]
    for k in range(1,n+1):
        m=n-k
        # egf of unions of chains, weight per chain of length c: z^{c-1}*((1+cz)^k-(1+(c-1)z)^k)
        g=[Fraction(0)]*(m+1)
        for c in range(1,m+1):
            if cset and c not in cset: continue
            g[c]=Fraction((-1)**(c-1)*((1-c)**k-(2-c)**k))
        e=[Fraction(0)]*(m+1); e[0]=Fraction(1)
        for i in range(1,m+1): e[i]=sum(j*g[j]*e[i-j] for j in range(1,i+1))/i
        out.append(int(math.comb(n,k)*e[m]*math.factorial(m)))
    return out
Zt={9:2641471,10:140542859,11:3263709967,12:-188370947821}
for n in range(9,13):
    x=X(n); print('n',n,'X_n=',sum(x),'Z_n=',Zt[n],'ratio %.3f'%(Zt[n]/sum(x)))
print('X pieces n=11',X(11))
