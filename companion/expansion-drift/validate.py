import numpy as np
from scipy.optimize import linprog
from itertools import product
rng=np.random.default_rng(421)
worst=0
wins=[0]*3
for i in range(600):
 n=1+i%4
 k=2+(i//4)%5
 l,u=[(0,0),(0,1),(1,1),(.4,.4),(.25,1),sorted(rng.random(2)),sorted(rng.random(2))][i%7]
 a,b=[rng.dirichlet(np.ones(n)*.7) for _ in range(2)]
 if i%3==0:b=a
 a=a*(1-l); b=b*(1-u)
 c=np.minimum(a,b); d=1-c.sum()
 terms=[d/2,(d+(k-2)*u)/k,(d-l+(k-1)*u)/(k+1)]
 r=max(terms)
 if sorted(terms)[-2]<r-1e-9:wins[np.argmax(terms)]+=1
 m=max(0,u-r); x=d-r-min(m,l); y=d-r-m
 def part(v,t):return v*t/v.sum() if v.sum()>1e-14 else 0*v
 q=np.r_[c+part(a-c,x)+part(b-c,y),np.full(k,(d-x-y)/k)]
 T=np.array([np.r_[p,e*v] for p,e in [(a,l),(b,u)] for v in np.eye(k)])
 E=np.array(list(product([0.,1.],repeat=n+k)))
 res=linprog(np.r_[np.zeros(n+k),1.],A_ub=-np.c_[E,np.ones(len(E))],b_ub=-(E@T.T).max(axis=1),A_eq=[np.r_[np.ones(n+k),0.]],b_eq=[1.])
 assert res.success and min(q)>-1e-9 and abs(sum(q)-1)<1e-9
 worst=max(worst,abs(res.fun-r),abs(np.abs(T-q).sum(1).max()/2-r))
 assert worst<1e-8
print('600 LPs passed',worst,'strict branch wins',wins)
