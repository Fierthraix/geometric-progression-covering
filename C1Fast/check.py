"""Exact verifier for nested smooth-prefix bounds. No external Python packages."""
import json
from pathlib import Path
from fractions import Fraction as R
from functools import lru_cache
from math import gcd, prod, isqrt
from bisect import bisect_right
from collections import defaultdict
if not __debug__:
    raise RuntimeError('Do not disable assertions')

def prime(n):
    return n>=2 and all(n%d for d in range(2,isqrt(n)+1))

def primes(y):
    return tuple(n for n in range(2,y+1) if prime(n))

def split(x,P):
    v=[]
    for p in P:
        k=0
        while not x%p:
            x//=p
            k+=1
        v.append(k)
    return x, tuple(v)

def points(P,N):
    def visit(x,start):
        yield x
        for i in range(start,len(P)):
            y=x*P[i]
            if y>N:break
            yield from visit(y,i)
    return sorted(visit(1,0))

def directions(S,P):
    # Group every point above each base by primitive valuation direction.
    V=[split(x,P)[1] for x in S]
    lines=[]
    for i,v in enumerate(V):
        bins=defaultdict(list)
        for j in range(i+1,len(S)):
            d=[a-b for a,b in zip(V[j],v)]
            g=gcd(*d)
            bins[tuple(a//g for a in d)].append(j)
        lines.extend([i]+a for a in bins.values() if len(a)>=2)
    return sorted(lines,key=lambda a:a[2])

def certificates(Y,N):
    d=json.loads(Path(__file__).with_name('cert-%d.json'%Y).read_text(encoding='utf8'))
    assert d['Y']==Y and d['N']==N
    return d['certificates'],1000000

def direct(Y,N,S):
    rows,Q=certificates(Y,N)
    groups=directions(S,primes(Y))
    m=len(S)
    lo=[0]*m
    hi=list(range(1,m+1))
    last=0
    for t,W,C in rows:
        n=len(W)
        assert last<n<=m and t==S[n-1]
        last=n
        assert all(type(v) is int and 0<=v<=Q for v in W)
        # Normalize by the largest actual line weight. All tests are integer.
        w=W+[0]*(m-n)
        D=2*Q
        for g in groups:
            if g[2]>=n:break
            z=w[g[0]]+w[g[1]]+w[g[2]]
            for j in range(3,len(g)):
                if g[j]>=n:break
                z+=w[g[j]]
            if z>D:D=z
        lo[n-1]=(2*sum(W)+D-1)//D
        left=set(S[:n])
        for u in C:
            assert len(u)>=3 and all(type(x) is int and x>0 for x in u) and u[1]>u[0]
            assert all(x*z==y*y for x,y,z in zip(u,u[1:],u[2:]))
            left.difference_update(u)
        hi[n-1]=min(n,len(left)+2*len(C))
        assert lo[n-1]<=hi[n-1]
    print('Y',Y,'cutoff',N,'prefixes',m,'certificates',len(rows),'direction groups',len(groups),flush=True)
    return lo,hi

def squarefactor(P):
    return prod(1-R(1,p*p) for p in P)

def evaluate(layers):
    B=4000
    allp=primes(B)
    floor=ceiling=R(3,8)
    base=points((2,3),4*max(n for _,n in layers))
    base=[s for s in base if s%4]
    def initial(t):
        k=bisect_right(base,t)
        return k,k
    value=initial
    previous=3
    for Y,N in layers:
        P=primes(Y)
        S=points(P,N)
        new=[p for p in P if p>previous]
        extra=points(new,4*max(n for _,n in layers))
        sqfree=set(r for r in extra if all(r%(p*p) for p in new))
        @lru_cache(None)
        def baseline(t,old=value,extra=extra,sqfree=sqfree):
            l=h=0
            for r in extra:
                if r>t:break
                a,b=old(t//r)
                if r in sqfree:l+=a
                h+=b
            return l,h
        lower,upper=direct(Y,N,S)
        extended=points(P,4*N)
        lower.extend([0]*(len(extended)-len(S)))
        upper.extend(range(len(S)+1,len(extended)+1))
        S=extended
        vals=[baseline(s) for s in S]
        for i,(a,b) in enumerate(vals):
            lower[i]=max(lower[i],a)
            upper[i]=min(upper[i],b)
        # The true doubled cost is nondecreasing, with increments at most 1.
        for i in range(1,len(S)):
            lower[i]=max(lower[i-1],lower[i])
            upper[i]=min(upper[i-1]+1,upper[i])
        for i in range(len(S)-2,-1,-1):
            lower[i]=max(lower[i+1]-1,lower[i])
            upper[i]=min(upper[i+1],upper[i])
        assert all(0<=a<=b<=i+1 for i,(a,b) in enumerate(zip(lower,upper)))
        alpha=prod(1-R(1,p) for p in P)/2
        floor*=squarefactor(new)
        for i,s in enumerate(S[:-1]):
            a,b=vals[i]
            weight=alpha*(R(1,s)-R(1,S[i+1]))
            floor+=weight*(lower[i]-a)
            ceiling-=weight*(b-upper[i])
        def value(t,S=S,l=lower,h=upper,orig=baseline):
            if t>=S[-1] or t==0:return orig(t)
            j=bisect_right(S,t)-1
            return l[j],h[j]
        previous=Y
        tail=squarefactor([p for p in allp if p>Y])*R(B,B+1)
        lo=floor*tail
        hi=ceiling
        print('Outward bounds in units of 1e-9:',lo*10**9//1,-((-hi*10**9)//1),flush=True)
    return lo,hi

if __name__=='__main__':
    lo,hi=evaluate([(5,40000),(7,15000),(11,14000),(13,7200),(17,12500),(23,11000),(31,12500),(43,10000)])
    assert lo>R(357846698,10**9) and hi<R(364126672,10**9)
    print('Verified 0.357846698 < C1 < 0.364126672')

