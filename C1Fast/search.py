"""Optional search only. The verifier is stand-alone and uses exact arithmetic."""
import os,sys,time
for k in ('OMP_NUM_THREADS','OPENBLAS_NUM_THREADS','MKL_NUM_THREADS','NUMEXPR_NUM_THREADS'):
    os.environ[k]='1'
import numpy as np
from scipy.optimize import linprog,OptimizeWarning
from scipy.sparse import csr_matrix
import warnings
warnings.filterwarnings("ignore",message="Unrecognized options.*",category=OptimizeWarning)
from math import gcd,prod,isqrt
from fractions import Fraction as F
from pathlib import Path
import json

def smooth(P,N):
    out=[1]
    for p in P:
        for s in out:
            if s*p<=N: out.append(s*p)
    return sorted(out)

def maximal(S):
    M=set(S)
    L=[]
    for b in S:
        if b*b>S[-1]: break
        for a in S:
            if a>=b:break
            if gcd(a,b)>1:continue
            for t in S:
                if t*b*b>S[-1]:break
                if t%b==0:continue
                x,y=t*a*a,t*a*b
                u=[x,y]
                while y*y%x==0 and y*y//x in M:
                    x,y=y,y*y//x
                    u.append(y)
                L.append(tuple(u))
    return L

def prime(n):return n>=2 and all(n%j for j in range(2,isqrt(n)+1))
def primes(Y):return [p for p in range(2,Y+1) if prime(p)]

def solve(Y,N):
    start=time.monotonic()
    P=primes(Y)
    S=smooth(P,N)
    L=maximal(S)
    print('sites/lines',len(S),len(L),flush=True)
    idx={x:i for i,x in enumerate(S)}
    L.sort(key=lambda l:l[2])
    R,C=zip(*[(j,idx[x]) for j,u in enumerate(L) for x in u])
    M=csr_matrix((np.ones(len(R)),(R,C)),shape=(len(L),len(S)))
    end=0
    mask=[sum(1<<idx[x] for x in line) for line in L]
    rows=[]
    C=[]
    def greedy(U,order):
        used=[]
        for j in order:
            if (U&mask[j]).bit_count()>=3:
                used.append(j)
                U &= ~mask[j]
        return used
    def cost(order):
        left=U
        for j in order:left&=~mask[j]
        return 2*len(order)+left.bit_count()
    for i,x in enumerate(S):
        step=1 if i<400 else 2 if i<800 else 5 if i<1400 else 10 if i<2100 else 20
        if i%step and i+1<len(S):continue
        while end<len(L) and L[end][2]<=x:end+=1
        sol=linprog(-np.ones(i+1),A_ub=M[:end,:i+1],b_ub=np.full(end,2.),bounds=(0,1),
            method='highs-ipm',options={'threads':1,'time_limit':8.})
        if not sol.success:continue
        w=[max(0,min(1000000,round(1000000*v))) for v in sol.x]
        U=(1<<(i+1))-1
        vals=sol.ineqlin.marginals
        js=np.flatnonzero(vals< -1.e-6).tolist()
        js.sort(key=lambda j:(round(vals[j],6),L[j]))
        cand=[C,greedy(U,js),greedy(U,sorted(js,key=lambda j:(-(mask[j]&U).bit_count(),vals[j])))]
        C=min(cand,key=cost)
        rows.append([x,w,[L[j] for j in C]])
        if i%200==0:print(i,x,round(sum(w)/1e6,3),cost(C),round(time.monotonic()-start,1),flush=True)
    return dict(Y=Y,N=N,certificates=rows)
if __name__=='__main__':
    Y,N=map(int,sys.argv[1:])
    data=solve(Y,N)
    Path(__file__).with_name('cert-%d.json'%Y).write_text(json.dumps(data,separators=(',',':'))+'\n',encoding='utf8',newline='\n')

