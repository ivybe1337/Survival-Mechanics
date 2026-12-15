"""Deterministic checks of proposed algebraic witnesses; not training or a benchmark."""
import json
import numpy as np
from pathlib import Path

I=np.eye(4)
def mul(a,b):
    a0, x=a[0],a[1:]; b0,y=b[0],b[1:]
    return np.r_[a0*b0-x@y,a0*y+b0*x+np.cross(x,y)]
def L(a): return np.column_stack([mul(a,e) for e in I])
def R(a): return np.column_stack([mul(e,a) for e in I])
def br(a,b): return a@b-b@a
def err(a,b): return float(np.max(np.abs(a-b)))
_,i,j,k=I
A1=L(j)+R(i); A2=L(k)+R(i)
B1=L((i+k)/np.sqrt(2))+R(j); B2=L((i-k)/np.sqrt(2))+R(j)
U=br(A1,A2)/2; V=br(B1,B2)/2; H=br(U,V)/2
T=I[[0,3]]; P=T.T@T
D=T@U@(I-P)@V@T.T-T@V@(I-P)@U@T.T
checks={
 'four_primitive_rank':int(np.linalg.matrix_rank(np.stack([a.ravel() for a in [A1,A2,B1,B2]]))),
 'primitive_skew_error':max(err(a.T,-a) for a in [A1,A2,B1,B2]),
 'U_equals_Li_error':err(U,L(i)), 'V_equals_Lj_error':err(V,L(j)), 'H_equals_Lk_error':err(H,L(k)),
 'U_square_minus_identity_error':err(U@U,-I),'V_square_minus_identity_error':err(V@V,-I),
 'klein_relation_error':err(U@U,V@V),'anticommutation_error':err(U@V,-V@U),
 'group_commutator_minus_identity_error':err(U@V@np.linalg.inv(U)@np.linalg.inv(V),-I),
 'compressed_U_error':err(T@U@T.T,np.zeros((2,2))), 'compressed_V_error':err(T@V@T.T,np.zeros((2,2))),
 'defect_identity_error':err(D,T@br(U,V)@T.T-br(T@U@T.T,T@V@T.T)),
 'defect_expected_error':err(D,np.array([[0,-2],[2,0]])), 'defect_rank':int(np.linalg.matrix_rank(D)),
 'defect_matrix':D.tolist(),
}
assert checks['four_primitive_rank']==4 and checks['defect_rank']==2
assert max(v for key,v in checks.items() if key.endswith('_error'))<1e-12
# Twisted Dirac symbol covariance
J=np.array([[0,1],[-1,0]],complex); sz=np.diag([1,-1]); sy=np.array([[0,-1j],[1j,0]])
checks['seam_square_error']=err(J@J,-np.eye(2)); checks['seam_fourth_error']=err(np.linalg.matrix_power(J,4),np.eye(2))
checks['Dirac_reflected_symbol_error']=err(J@sz@np.linalg.inv(J),-sz)
checks['Dirac_preserved_symbol_error']=err(J@sy@np.linalg.inv(J),sy)
# conditioning / RAD
mu=np.array([.3,.2,.5]); mask=np.array([True,True,False]); s=mu[mask].sum(); delta=2*s-1
q=mu*mask/s; tv=np.abs(mu-q).sum()/2; kl=np.sum(q[mask]*np.log(q[mask]/mu[mask]))
checks['RAD_TV_error']=abs(tv-(1-delta)/2); checks['RAD_KL_error']=abs(kl-np.log(2/(1+delta)))
# forward/backward bilinear pairing
G=np.array([[.8,.2],[.3,.7]]); alpha=np.array([.9,.1]); beta_next=np.array([.1,.8]); beta=G@beta_next
checks['forward_backward_pairing_error']=abs(float(alpha@beta-(G.T@alpha)@beta_next))
# two-cycle exact example
weights=np.array([3,1,2]); nexts={0:{1,2},2:{0,1}}; S={0,1}; trajectory=[]
for _ in range(3):
    trajectory.append(sorted(S)); total=sum(weights[x] for x in S)
    admitted=[x for x in S if 3*weights[x]>=2*total]; S=set().union(*(nexts[x] for x in admitted))
checks['recursive_domains']=trajectory; assert trajectory==[[0,1],[1,2],[0,1]]
assert max(v for key,v in checks.items() if key.endswith('_error'))<1e-12
result={'status':'PASS','scope':'deterministic algebraic/numerical witnesses only','numpy':np.__version__,'checks':checks}
p=Path(__file__).with_name('witness_results.json'); p.write_text(json.dumps(result,indent=2)+'\n'); print(json.dumps(result,indent=2))
