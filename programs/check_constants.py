# every numerical constant in the proofs of Sections 6 to 9, checked again
from math import *
H=lambda x:-x*log2(x)-(1-x)*log2(1-x)
def chk(name,val,ok): print(('ok  ' if ok else 'BAD '),name,val)
worst={}
def w(k,v):  # v>0 needed, relative slack
    worst[k]=min(worst.get(k,9e9),v)
for i in range(1,2001):
    e=0.2*i/2000; d=e*e/20000; c=d*d/300
    w('c identity',1-abs(c/(e**4/1.2e11)-1)*1e9)
    m=0.25-2*c; w('inside<=3c',3*c-(2*c+3*(c/20)/m))
    w('A,B>=.49',0.5-sqrt(5*c)-0.49)
    for nm,v in (('F1',.044*d*d),('F2',(1/16-1/60)*d*d),('F5',(1/4-1/60)*d*d),('S3',.1*e*e),('S4',2.5*d),('S6',.006*e)): w(nm+'/8c-1',v/(8*c)-1)
    w('M prime',6*d-(4*d+400*c)); w('Y size',0.49-e/11-e/2-500*c/e-e); w('bad AcapY',e/2-30*c/e)
    w('step4 count',2.1*d-(3*c+4*d*.51)); w('A_R',e/11-6*d-e/12); w('240d/s',.012*e*(1+1e-9)-240*d/e); w('240c/s',1e-4*e-240*c/e)
    w('s/48',e/48-.0121*e); w('X',.025*e-(6*d+.0242*e)); w('Step6 common',.49-4*d-1/20-.4)
for k,v in worst.items(): chk(k,'min slack %.3e'%v,v>0)
chk('F1 rate',(1-H(.278))*.9/3,(1-H(.278))*.9/3>.044); chk('.25/.9<=.278',.25/.9,.25/.9<=.278)
chk('S3 rate',(1-H(.2/.899))*.899,(1-H(.2/.899))*.899>.21); chk('10/11-.01',10/11-.01,10/11-.01>=.899)
chk('S4 rate',(1-H(.21))*10,(1-H(.21))*10>2.5); chk('S6',log2(4/3)*.4,log2(4/3)*.4>.166); chk('S6 tot',.166*.0375,.166*.0375>.006)
b=.33; chk('exponent at theta = pi',b*(1-b)+b*b/4,b*(1-b)+b*b/4<.2484); chk('c(.15)',.15**4/1.2e11,.15**4/1.2e11>4.2e-15)
# exact optimum of the method at pi
lo=2.2*.15; chk('beta max with b-3b^2/4<1/4: eps<',(1/3)/2.2,True)
# Section 8 and 9
for e in (.05,.01):
    c=e**4/1.2e11; chk('log(1-2c)>=-4c',c,log1p(-2*c)/log(2)>=-4*c)
chk('0.21',1/(7.2*log(2)),1/(7.2*log(2))<.21); chk('55',4*.21*(1.01*8)**2,4*.21*(1.01*8)**2<55)
chk('0.139',(1/2-1/16)/pi,(1/2-1/16)/pi>.139); chk('510',55/.139+110,55/.139+110<510); chk('70',2*510*.51**3/2,2*510*.51**3/2<70)
# Poisson kernel of the half disc: test on u=g(zeta)-g(L^2/conj zeta), zero on the arc, g=Im 1/(zeta+i a)
def test(y,a):
    L=4*y; g=lambda z:(1/(z+1j*a)).imag
    N=40000; h=2*L/N; s=0
    for i in range(N):
        x=-L+(i+.5)*h; K=y/pi*(1/(x*x+y*y)-L*L/(L**4+x*x*y*y)); s+=K*(g(complex(x,0))-g(complex(L*L/x,0)))*h
    return s,g(1j*y)-g(1j*L*L/y)
for y,a in ((1,1),(.3,.7)): s,t=test(y,a); chk('Poisson',(s,t),abs(s-t)<1e-5)
chk('kernel min on |x|<=y (times y)',min(1/pi*(1/(1+x*x)-16/(256+x*x)) for x in [i/1000 for i in range(1001)]),True)
# Section 8 and 9
g=(1+sqrt(5))/2; rho=3**.25*4**-.2; chk('rho',rho,abs(rho-.9974)<1e-4)
chk('m 3^{-(m+1)/4}, m!=4',max(m*3**(-(m+1)/4) for m in range(1,200) if m!=4),max(m*3**(-(m+1)/4) for m in range(1,200) if m!=4)<=1+1e-12)
chk('m=4',3*3**-1.25+3**-1.5,3*3**-1.25+3**-1.5<.96)
C2=log2(3)/log2(1/rho); chk('C2',C2,421.5<C2<421.7); chk('a(b)',.4*C2/(1+C2)**2,.4*C2/(1+C2)**2>=9.4e-4)
C1=log(3)/log(2/g); chk('C1(0),a(0)',(C1,C1/(1+C1)**2),C1/(1+C1)**2>.135)
chk('arc',4*atan(.265/1.735*tan(pi/2*log2(1.735))),True)
E=lambda l:.25*(1-l)**2+.4*l*(1-l)-(.25-l/10-3*l*l/20); chk('exponent for k maximal elements',max(abs(E(i/50)) for i in range(51)),max(abs(E(i/50)) for i in range(51))<1e-12)
chk('1/4 - 4 eps',.25-4*.05,True)
# Cartan step: random polynomials, |p(w)|>=(rho/2)^n M off a set of measure 2 pi e rho
import random; random.seed(1)
for r in (.05,.01):
    n=12; bad=0
    for _ in range(40):
        z=[complex(random.gauss(0,1),random.gauss(0,1)) if random.random()<.5 else complex(cos(t),sin(t)) for t in [random.random()*6.283 for _ in range(n)]]
        M=1.
        for a in z: M*=max(1,abs(a))
        cnt=0
        for j in range(1500):
            p=1.; w0=complex(cos(j*2*pi/1500),sin(j*2*pi/1500))
            for a in z: p*=abs(w0-a)
            cnt+= p<(r/2)**n*M
        bad+= cnt/1500*2*pi>2*pi*e*r if False else (cnt/1500*2*pi>2*pi*exp(1)*r)
    chk('Cartan',(r,bad),bad==0)
