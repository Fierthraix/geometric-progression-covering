"""Second independent verification of C1Fast.zip. Python 3.11+, standard library.
Read certificates from this directory or the original archive. No imports from the research project.
Use: python3 -I -B C1CrossCheck.py [path/to/C1Fast.zip or directory]

A maximal integer GP of primitive rational ratio b/a > 1 starts at t*a^2
if it has at least three terms. Its next two terms are t*a*b and t*b^2.
It cannot have b | t, which would give an earlier term. The maximal line
continues while the next rational term belongs to the smooth prefix.
Every GP with at least three integer hits gives collinear prime-exponent
vectors. The intermediate lattice points on the primitive direction remain
nonnegative in every coordinate and are in increasing numerical order.
Thus this enumeration includes a line containing all such hits.

The lift is computed one prime at a time as a convolution on integer thresholds.
Lower: L'(n)=L(n)+L(floor(n/p)). Upper: U'(n)=U(n)+U'(floor(n/p)).
The correction integral is computed by summing signed jumps divided by sites.
"""
from fractions import Fraction
from math import gcd,isqrt,prod
from zipfile import ZipFile
from pathlib import Path
import json,sys
if not __debug__:raise RuntimeError('Require assertions')
zipname=Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).resolve().parent
layers=[(5,40000),(7,15000),(11,14000),(13,7200),(17,12500),(23,11000),(31,12500),(43,10000)]
H=4*max(t for _,t in layers)
lp=[0]*(H+1)
for p in range(2,H+1):
    if not lp[p]:
        for j in range(p,H+1,p):lp[j]=p
pr=[p for p in range(2,4001) if lp[p]==p]

def lines(P,S,T):
    index={x:j for j,x in enumerate(S) if x<=T}
    for b in range(2,isqrt(T)+1):
        if lp[b]>P:continue
        for a in range(1,b):
            if lp[a]>P or gcd(a,b)!=1:continue
            for t in S:
                if t*b*b>T:break
                if t%b==0:continue
                x=t*a*a
                line=[]
                while x in index:
                    line.append(index[x])
                    if x%a:break
                    x=x//a*b
                assert len(line)>=3
                yield line

def integrate(changes,S):
    # The last site restores a zero correction.
    return sum(Fraction(changes[i]-changes[i-1],x) for i,x in enumerate(S))

def compute(z):
    lower=[0]*(H+1)
    for n in range(1,H+1):
        lower[n]=lower[n-1]+int(lp[n]<=3 and n%4!=0)
    upper=lower.copy()
    prev=3
    il=iu=Fraction(3,8)
    alpha=Fraction(1,6)
    checked=0
    for P,T in layers:
        f=json.loads(z.read('C1Fast/cert-%d.json'%P))
        assert (f['Y'],f['N'])==(P,T)
        for p in pr:
            if prev<p<=P:
                alpha*=Fraction(p-1,p)
                il*=Fraction(p*p-1,p*p)
                lower=[v+lower[j//p] for j,v in enumerate(lower)]
                for j in range(p,H+1):upper[j]+=upper[j//p]
        prev=P
        S=[x for x in range(1,4*T+1) if lp[x]<=P]
        L=[lower[x] for x in S]
        U=[upper[x] for x in S]
        G=sorted(lines(P,S,T),key=lambda u:u[2])
        for x,w,C in f['certificates']:
            m=len(w)
            assert S[m-1]==x<=T and all(type(v)==int and 0<=v<=10**6 for v in w)
            div=2000000
            for g in G:
                if g[2]>=m:break
                score=0
                for i in g:
                    if i>=m:break
                    score+=w[i]
                if score>div:div=score
            L[m-1]=max(L[m-1],-((-2*sum(w))//div))
            seen=set()
            for row in C:
                assert 0<row[0]<row[1] and len(row)>=3
                a,b=row[:2]
                for i,t in enumerate(row):
                    assert type(t)==int and t*a**i==a*b**i
                    seen.add(t)
            U[m-1]=min(U[m-1],2*len(C)+sum(v not in seen for v in S[:m]))
            checked+=1
        for i in range(len(S)-2,-1,-1):
            L[i]=max(L[i],L[i+1]-1)
            U[i]=min(U[i],U[i+1])
        for i in range(1,len(S)):
            L[i]=max(L[i],L[i-1])
            U[i]=min(U[i],U[i-1]+1)
        assert all(a<=b for a,b in zip(L,U))
        dl=[a-lower[x] for a,x in zip(L,S)]
        du=[b-upper[x] for b,x in zip(U,S)]
        dl[-1]=du[-1]=0
        il+=alpha*integrate(dl,S)
        iu+=alpha*integrate(du,S)
        for i,x in enumerate(S[:-1]):
            for j in range(x,S[i+1]):
                lower[j]=L[i]
                upper[j]=U[i]
        print(P,'lines',len(G),'records so far',checked,flush=True)
    lo=il*prod(Fraction(p*p-1,p*p) for p in pr if p>prev)*Fraction(4000,4001)
    assert checked==4733
    assert lo*10**9>357846698 and iu*10**9<364126672
    print('Independent outward bounds',lo*10**9//1,-((-iu*10**9)//1))
    print('All checks passed.')
class DirectoryCertificates:
    def __init__(self, path):
        self.path = path
    def read(self, name):
        return (self.path / Path(name).name).read_bytes()

if zipname.is_dir():
    compute(DirectoryCertificates(zipname))
else:
    with ZipFile(zipname) as z:
        compute(z)

