# For every coprime triple a+b=c with rad(abc)<c up to C, list its companions:
# triples with log-radical <= r - E + e and excess >= E - e. Look at how they relate.
import numpy as np, math, sys, json
C=int(sys.argv[1]); e=float(sys.argv[2])
rad=np.ones(C+1,dtype=np.int64)
for p in range(2,C+1):
    if rad[p]==1: rad[p::p]*=p
hits=[]
for c in range(3,C+1):
    lim=c//int(rad[c])
    if lim<2: continue          # need rad(a)rad(b) < c/rad(c)
    a=np.arange(1,(c+1)//2)
    idx=np.nonzero(rad[a]*rad[c-a]<=lim)[0]
    for i in idx:
        ai=int(a[i]); bi=c-ai
        if math.gcd(ai,bi)!=1: continue
        R=int(rad[ai])*int(rad[bi])*int(rad[c])
        if R<c: hits.append((ai,bi,c,R))
def fac(n):
    f={};d=2
    while d*d<=n:
        while n%d==0: f[d]=f.get(d,0)+1; n//=d
        d+=1
    if n>1: f[n]=1
    return f
def show(n): return "*".join(("%d^%d"%(p,k) if k>1 else str(p)) for p,k in sorted(fac(n).items())) if n>1 else "1"
T=[(math.log(R),math.log(c/R),a,b,c,R) for a,b,c,R in hits]
print("triples with rad<c up to",C,":",len(T))
json.dump(hits,open("hits_%d.json"%C,"w"))
big=sorted([t for t in T if t[1]>e],key=lambda t:-t[1])
print("triples with excess >",e,":",len(big))
nocomp=0
for r,E,a,b,c,R in big[:40]:
    comps=[t for t in T if t[0]<=r-E+e and t[1]>=E-e]
    comps.sort(key=lambda t:t[0])
    P=set(fac(R))
    print("\n%s + %s = %s   r=%.2f E=%.2f  budget r'<=%.2f need E'>=%.2f  companions:%d"%(show(a),show(b),show(c),r,E,r-E+e,E-e,len(comps)))
    if not comps: nocomp+=1
    for r2,E2,a2,b2,c2,R2 in comps[:4]:
        P2=set(fac(R2))
        print("    %s + %s = %s   r'=%.2f E'=%.2f  shared primes %s  new primes %s"%(show(a2),show(b2),show(c2),r2,E2,sorted(P&P2),sorted(P2-P)))
print("\nwithout companion (among top 40, within c<=%d): %d"%(C,nocomp))
tot=sum(1 for r,E,*_ in big if not any(t[0]<=r-E+e and t[1]>=E-e for t in T))
print("without companion among all %d: %d"%(len(big),tot))
