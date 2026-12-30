"""Optional search only. The verifier is stand-alone and uses exact arithmetic."""
import os,sys,time
for k in ('OMP_NUM_THREADS','OPENBLAS_NUM_THREADS','MKL_NUM_THREADS','NUMEXPR_NUM_THREADS'):
    os.environ[k]='1'
import numpy as np
from scipy.optimize._highspy._core import _Highs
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
    bypoint={x:[] for x in S}
    for i,u in enumerate(L):
        for x in u:bypoint[x].append(i)
    print('sites/lines',len(S),len(L),flush=True)
    h=_Highs()
    h.setOptionValue('output_flag',False)
    h.setOptionValue('threads',1)
    h.setOptionValue('presolve','off')
    h.setOptionValue('solver','simplex')
    h.addRows(len(L),np.zeros(len(L)),np.full(len(L),2.),0,[],[],[])
    idx={x:i for i,x in enumerate(S)}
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
        ix=bypoint[x]
        h.addCol(-1.,0.,1.,len(ix),ix,np.ones(len(ix)))
        if i>1350 and i%5 and i+1<len(S):continue
        if 750<i<=1350 and i%2 and i+1<len(S):continue
        h.run()
        sol=h.getSolution()
        w=[max(0,min(1000000,round(1000000*v))) for v in sol.col_value]
        U=(1<<(i+1))-1
        vals=np.asarray(sol.row_dual)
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

