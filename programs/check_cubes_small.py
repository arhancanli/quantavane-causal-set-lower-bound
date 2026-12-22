# All orders with n <= 5: the cube decomposition (Section 5), formula for a given number of maximal elements, and the bounds for antichain polynomials (Section 9).
import itertools, random, math, cmath
random.seed(5)
def reach(n,E):
    adj=[0]*n
    for u,v in E: adj[u]|=1<<v
    R=adj[:]
    for k in range(n):
        for i in range(n):
            if R[i]>>k&1: R[i]|=R[k]
    return adj,R
def isH(n,E):
    adj,R=reach(n,E)
    if any(R[i]>>i&1 for i in range(n)): return False
    for u,v in E:
        for w in range(n):
            if w!=v and adj[u]>>w&1 and R[w]>>v&1: return False
    return True
def allH(n):
    pairs=[(i,j) for i in range(n) for j in range(n) if i!=j]; out=[frozenset()]; fr=[(frozenset(),0)]
    while fr:
        nf=[]
        for E,i in fr:
            for j in range(i,len(pairs)):
                F=E|{pairs[j]}
                if isH(n,F): nf.append((F,j+1)); out.append(F)
        fr=nf
    return out
def leaf(n,H,s,sigfix=None):
    R=set(range(s))
    if s: # R2: vertices with >= s/5 neighbours in R1, first s
        Y=[v for v in range(s,n) if sum((r,v) in H or (v,r) in H for r in range(s))>=max(1,s/5)]
        R|=set(Y[:s])
    if sigfix is None:
        J=[e for e in H if e[0] in R or e[1] in R]
        sig=min(itertools.product((1,2,3),repeat=n),key=lambda sg:(sum(sg[v]!=sg[u]+1 for u,v in J),sg))
    else: sig=sigfix
    V=set(R)
    while True:
        J=[e for e in H if e[0] in V or e[1] in V]; adj,Re=reach(n,J)
        W=[w for w in range(n) if w not in V]
        le=lambda a,b:a==b or Re[a]>>b&1
        c=None
        for u,v in itertools.permutations(W,2):
            if ((u,v) in H and sig[v]!=sig[u]+1) or (Re[u]>>v&1 and sig[u]>=sig[v]) or (sig[u]==1 and sig[v]==3 and any(le(p,u) and le(v,q) for p,q in J)):
                c=(u,v); break
        if c is None: break
        V|=set(c)
    Fr=[(u,v) for u in W for v in W if u!=v and sig[v]==sig[u]+1 and not Re[u]>>v&1 and not any(le(p,u) and le(v,q) for p,q in J)]
    return frozenset(V),frozenset(J),tuple(sig),frozenset(Fr)
def check(n,Hs,HS,s,sigfix=None,full=True):
    tot=0;seen={};big=0
    for H in Hs:
        L=leaf(n,H,s,sigfix); V,J,sig,Fr=L; S=H-J
        assert S<=Fr,(H,L)
        big=max(big,len(Fr))
        if L in seen: seen[L]+=1; continue
        seen[L]=1
        fl=list(Fr)
        for r in range(1<<len(fl)):
            H2=J|{fl[i] for i in range(len(fl)) if r>>i&1}
            assert (H2 in HS) if HS is not None else isH(n,H2)
            if full or random.random()<.1: assert leaf(n,H2,s,sigfix)==L
    if full: assert all(seen[L]==1<<len(L[3]) for L in seen)
    return len(seen),big
for n in (3,4):
    Hs=allH(n);HS=set(Hs);print('n',n,'Hasse',len(Hs),'signed',sum((-1)**len(H) for H in Hs))
    for s in (0,1): print('  R1 size',s,'(cubes,max dim)',check(n,Hs,HS,s))
    for sf in itertools.product((1,2,3),repeat=n): check(n,Hs,HS,0,sf)
Hs=allH(5);HS=set(Hs);print('n 5 Hasse',len(Hs),'signed',sum((-1)**len(H) for H in Hs))
for sf in ((1,2,2,3,3),(1,2,2,2,3),(1,1,2,2,3),(2,2,3,3,1),(1,1,2,2,2)): print('  fixed sigma',sf,check(5,Hs,HS,0,sf))
print('  R1 size 1',check(5,random.sample(Hs,400),HS,1,None,False))
# exact-k formula and independence polynomial bounds
def order(n,E): return reach(n,E)[1]
def indep(n,Re,mask,z):
    v=[i for i in range(n) if mask>>i&1]
    if not v: return 1
    i=v[0]; cmpm=Re[i]|sum(1<<j for j in v if Re[j]>>i&1)
    return indep(n,Re,mask&~(1<<i),z)+z*indep(n,Re,mask&~(1<<i)&~cmpm,z)
import collections
for z in (-1,cmath.exp(1j*1.1)):
    true=collections.defaultdict(complex)
    for H in Hs:
        Re=order(5,H); true[sum(r==0 for r in Re)]+=z**len(H)
    for k in range(1,6):
        m=5-k; tot=0
        for Q in (allH(m) if m else [frozenset()]):
            Re=order(m,Q); mx=[i for i in range(m) if Re[i]==0]
            for r in range(len(mx)+1):
                for S in itertools.combinations(mx,r):
                    tot+=z**len(Q)*(-1)**r*indep(m,Re,((1<<m)-1)&~sum(1<<i for i in S),z)**k
        assert abs(math.comb(5,k)*tot-true[k])<1e-6,(z,k)
print('exact-k formula ok, n=5, z=-1 and z=e^{1.1i}')
# (B1),(B2) on random graphs up to 11 vertices and structured ones
def Ig(N,adj,mask,z,memo):
    if mask==0: return 1
    if mask in memo: return memo[mask]
    i=mask.bit_length()-1; r=Ig(N,adj,mask&~(1<<i),z,memo)+z*Ig(N,adj,mask&~(1<<i)&~adj[i],z,memo); memo[mask]=r; return r
def comps(adj,mask):
    out=[]
    while mask:
        c=mask&-mask
        while True:
            d=c
            for i in range(12):
                if c>>i&1: d|=adj[i]&mask
            if d==c: break
            c=d
        out.append(c); mask&=~c
    return out
def isU5(adj,mask): return all(bin(c).count('1')==5 and all((adj[i]&c)==(c&~(1<<i)) for i in range(12) if c>>i&1) for c in comps(adj,mask))
def d5(N,adj):
    full=(1<<N)-1
    for t in range(N+1):
        for S in itertools.combinations(range(N),t):
            if isU5(adj,full&~sum(1<<i for i in S)): return t
def tau(N,adj):
    best=N
    for M in range(1<<N):
        if all(not(M>>i&1) or not(adj[i]&M) for i in range(N)): best=min(best,N-bin(M).count('1'))
    return best
b=4**.2; rho=3**.25/b; w1=w2=0; g=(1+5**.5)/2; z=cmath.exp(1j*math.radians(65)); q=abs(1+z)
for it in range(700):
    N=random.randint(1,10); p=random.random(); adj=[0]*12
    blk=[random.randint(0,2) for _ in range(N)] if it%2 else [i//5 for i in range(N)]
    for i in range(N):
        for j in range(i):
            if (blk[i]==blk[j] and random.random()<.93) or (random.random()<p*.3): adj[i]|=1<<j; adj[j]|=1<<i
    f=(1<<N)-1
    a=abs(Ig(N,adj,f,-1,{}))/(b**N*rho**d5(N,adj)); w1=max(w1,a)
    a=abs(Ig(N,adj,f,z,{}))/(q**N*(g/q)**tau(N,adj)); w2=max(w2,a)
print('antichain polynomial bounds: largest ratio, theta = 180 degrees %.6f, theta = 65 degrees %.6f (must be <=1)'%(w1,w2))
