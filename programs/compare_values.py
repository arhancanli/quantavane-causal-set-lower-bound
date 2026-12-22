from collections import defaultdict
P=defaultdict(int)
for l in open('links_table.txt'):
    a=l.split()
    if len(a)==4 and a[0].isdigit():
        n,k,e,c=map(int,a)
        for z in(-1,2,-3,1): P[n,z]+=c*z**e
for n in range(2,13):
    if (n,1) in P: print(n,P[n,1],P[n,-1],P[n,2],P[n,-3])
