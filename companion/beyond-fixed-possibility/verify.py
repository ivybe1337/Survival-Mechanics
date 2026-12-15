"""Independent primal/dual and unrestricted vertex checks for finite-regime TV radius."""
import json, numpy as np
from scipy.optimize import linprog
from pathlib import Path

def solve(c, A, b, E, f, bounds=None):
    res=linprog(c,A_ub=np.array(A) if len(A) else None,b_ub=np.array(b) if len(b) else None,A_eq=np.array(E) if len(E) else None,b_eq=np.array(f) if len(f) else None,bounds=bounds,method='highs')
    if not res.success: raise RuntimeError(res.message)
    return res

def compact(a,e,k):
    H,n=a.shape; N=n+2+H*(n+1); m=n; v=n+1; A=[]; b=[]
    def row(): return np.zeros(N)
    def add(r,t): A.append(r); b.append(t)
    for h in range(H):
        start=n+2+h*(n+1); t=start+n
        for i in range(n):
            r=row();r[start+i]=1;r[i]=-1;add(r,0)
            r=row();r[start+i]=1;add(r,a[h,i])
        r=row();r[t]=1;r[m]=-1;add(r,0)
        r=row();r[t]=1;add(r,e[h])
        r=row();r[v]=1;r[start:t+1]=-1;add(r,0)
    r=row();r[:n]=1;r[m]=k;c=row();c[v]=-1
    p=solve(c,A,b,[r],[1]); q=np.r_[p.x[:n],np.repeat(p.x[m],k)]
    return 1+p.fun,q

def dual(a,e,k):
    H,n=a.shape; N=1+H+2*H*(n+1); A=[];b=[];eta=0;L=1;P=1+H;G=P+H*(n+1)
    def row():return np.zeros(N)
    for h in range(H):
        for i in range(n+1):
            r=row();r[L+h]=1;r[P+h*(n+1)+i]=-1;r[G+h*(n+1)+i]=-1;A.append(r);b.append(0)
    for i in range(n+1):
        r=row();r[eta]=-(k if i==n else 1)
        for h in range(H):r[P+h*(n+1)+i]=1
        A.append(r);b.append(0)
    r=row();r[L:P]=1;c=row();c[eta]=1;c[G:]=np.column_stack((a,e)).ravel()
    return 1-solve(c,A,b,[r],[1]).fun

def vertices(a,e,k):
    H,n=a.shape; out=[]
    for h in range(H):
        for j in range(k):
            p=np.r_[a[h],np.zeros(k)];p[n+j]=e[h];out.append(p)
    return np.array(out)

def reference(a,e,k):
    ps=vertices(a,e,k); M,D=ps.shape; N=D+1+M*D; A=[];b=[]
    for h,p in enumerate(ps):
        for i in range(D):
            for sign in (-1,1):
                r=np.zeros(N);r[i]=sign;r[D+1+h*D+i]=-1;A.append(r);b.append(sign*p[i])
        r=np.zeros(N);r[D]=-2;r[D+1+h*D:D+1+(h+1)*D]=1;A.append(r);b.append(0)
    c=np.zeros(N);c[D]=1;r=np.zeros(N);r[:D]=1
    return solve(c,A,b,[r],[1]).fun

def main():
    rng=np.random.default_rng(20261214); cases=[]
    for j in range(300):
        H=int(rng.integers(1,7));n=int(rng.integers(1,7));k=int(rng.integers(1,6)); e=rng.choice([0,.125,.25,.5,.75,1],H) if j%3==0 else rng.random(H)
        raw=rng.random((H,n));raw[rng.random((H,n))<.3]=0
        for h in range(H):
            if not raw[h].any():raw[h,0]=1
        a=raw/raw.sum(axis=1,keepdims=True)*(1-e[:,None]);cases.append((a,e,k))
    # Include empty old block, zero drift, disjoint point masses, repeated regimes.
    cases.extend([(np.empty((3,0)),np.ones(3),3),(np.eye(3),np.zeros(3),2),(np.array([[.5,.5],[.5,.5]]),np.zeros(2),1),(np.array([[.75,0],[0,.75]]),np.array([.25,.25]),2)])
    errors=[];dualerrors=[];feas=[];two=[]
    for a,e,k in cases:
        v,q=compact(a,e,k);ref=reference(a,e,k);d=dual(a,e,k)
        errors.append(abs(v-ref));dualerrors.append(abs(v-d));feas.append(abs(v-np.max(np.abs(vertices(a,e,k)-q).sum(axis=1)/2)))
        if len(e)==2 and k>=2:
            l,u=sorted(e);z=1-np.minimum(a[0],a[1]).sum();expected=max(z/2,(z+(k-2)*u)/k,(z-l+(k-1)*u)/(k+1));two.append(abs(v-expected))
    # Same pairwise TV distances, different radii (explicit centers and bounds in manuscript).
    A=np.array([[.5,.5,0,0],[.5,0,.5,0],[.5,0,0,.5]])
    q=np.array([.25,.25,.25,0,0,0,.25]); B=np.array([q+(.25*(np.eye(7)[i+3]-np.eye(7)[i])) for i in range(3)])
    ra,_=compact(A,np.zeros(3),1);rb,_=compact(B,np.zeros(3),1)
    for p in (A,B): assert all(abs(np.abs(p[i]-p[j]).sum()/2-.5)<1e-12 for i in range(3) for j in range(i))
    assert abs(ra-1/3)<1e-9 and abs(rb-1/4)<1e-9
    out=dict(seed=20261214,cases=len(cases),max_primal_reference_error=max(errors),max_primal_dual_error=max(dualerrors),max_forecast_loss_error=max(feas),two_regime_cases=len(two),max_two_regime_error=max(two),equal_pairwise_distance_witness={'radius_A':ra,'radius_B':rb,'all_pairwise_distances':.5})
    assert max(errors+dualerrors+feas+two)<1e-8
    print(json.dumps(out,indent=2));Path(__file__).with_name('validation.json').write_text(json.dumps(out,indent=2)+'\n')
if __name__=='__main__':main()
