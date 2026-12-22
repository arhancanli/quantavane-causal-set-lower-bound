# Cube decomposition on layered diagrams with defects, n=9; mutation test (drop one conflict rule).
import random, itertools, math, cmath

src=open('check_cubes_small.py').read().split("def check(")[0]
ns={}; exec(src,ns); isH=ns['isH']; reach=ns['reach']
def leaf(n,H,sig,rules=(1,2,3),fr2=True):
    V=set()
    while True:
        J=[e for e in H if e[0] in V or e[1] in V]; adj,Re=reach(n,J); W=[w for w in range(n) if w not in V]
        le=lambda a,b:a==b or Re[a]>>b&1
        c=None
        for u,v in itertools.permutations(W,2):
            if (1 in rules and (u,v) in H and sig[v]!=sig[u]+1) or (2 in rules and Re[u]>>v&1 and sig[u]>=sig[v]) or (3 in rules and sig[u]==1 and sig[v]==3 and any(le(p,u) and le(v,q) for p,q in J)): c=(u,v);break
        if c is None: break
        V|=set(c)
    Fr=[(u,v) for u in W for v in W if u!=v and sig[v]==sig[u]+1 and not Re[u]>>v&1 and (not fr2 or not any(le(p,u) and le(v,q) for p,q in J))]
    return frozenset(V),frozenset(J),frozenset(Fr)
def randH(n,sig,rng,extra):
    H=set(); P=[(u,v) for u in range(n) for v in range(n) if u!=v]; rng.shuffle(P)
    std=[e for e in P if sig[e[1]]==sig[e[0]]+1]; non=[e for e in P if sig[e[1]]!=sig[e[0]]+1]
    for e in non:
        if extra and rng.random()<.5 and isH(n,H|{e}): H.add(e); extra-=1
    for e in std:
        if rng.random()<.55 and isH(n,H|{e}): H.add(e)
    return frozenset(H)
def run(N,rules=(1,2,3),fr2=True,seed=1):
    rng=random.Random(seed); bad=0; tot=0; dims=0; big=0
    for it in range(N):
        n=9; sig=tuple(rng.choice((1,2,2,3)) for _ in range(n)); H=randH(n,sig,rng,rng.randint(0,3))
        V,J,Fr=leaf(n,H,sig,rules,fr2)
        if not (H-J)<=Fr: bad+=1
        fl=sorted(Fr); dims+=len(fl); big+=len(V)>0
        for _ in range(4):
            H2=J|{e for e in fl if rng.random()<.7}; tot+=1
            if not isH(n,H2) or leaf(n,H2,sig,rules,fr2)!=(V,J,Fr): bad+=1
    return 'violations %d of %d, mean dim %.1f, share with V nonempty %.2f'%(bad,tot,dims/N,big/N)
print('all rules :',run(1500)); print('without C1:',run(500,(2,3))); print('without C2:',run(500,(1,3))); print('without C3:',run(500,(1,2))); print('without 2nd Fr condition:',run(500,(1,2,3),False))
# comparison with the three-layer sum
import collections
C=collections.defaultdict(collections.Counter)
for L in open('links_table.txt'):
    n,k,l,c=map(int,L.split()); C[n][l]+=c
lg=lambda x:math.log2(abs(x))
for deg in (0,15,30,45,60,72,78,90,105):
    z=cmath.exp(1j*math.radians(deg)); row=[]
    for n in (7,9,11):
        Z=sum(c*z**l for l,c in C[n].items()); K=sum(math.comb(n,m)*2**(n-m)*(1+z)**(m*(n-m)) for m in range(n+1))
        row.append('%.3f'%(lg(Z)-lg(K)))
    print('theta %3d  log2|Z_n/K_n|, n=7,9,11:'%deg,row)
M=20000
for n in (9,10,11):
    k0=lg(sum(C[n].values()))
    for phi in (.2,.5,1.0):
        s=0
        for i in range(200):
            t=phi*(i+.5)/200; Z=sum(c*cmath.exp(1j*t*l) for l,c in C[n].items()); s+=(k0-lg(Z))/n**2/200
        print('n',n,'phi',phi,'mean deficit %.5f'%s,' theta^2/(32 ln2) mean %.5f'%(phi**2/3/(32*math.log(2))),' bound pi*phi/(8 ln2) %.4f'%(math.pi*phi/(8*math.log(2))))
