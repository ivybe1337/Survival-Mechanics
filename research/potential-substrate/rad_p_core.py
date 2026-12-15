#!/usr/bin/env python3
"""RAD-P finite potential-substrate reference, proof-oriented not physical validation.

Original research framework: Joshua Matthew Carter.
Operational formalization: mathematical reference implementation, 2026-11-08.
Dependencies: Python >=3.10 standard library only.
"""
from __future__ import annotations
from dataclasses import dataclass
from math import exp, tanh, isclose
from typing import Sequence


class ContractError(ValueError):
    pass


@dataclass(frozen=True)
class PotentialSystem:
    """Shared carrier V with structural edges and independent certified execution support.

    base[i][j] >= 0 is *structural* potential reachability weight.
    certified[i][j] is a separately justified robust execution certificate.
    A and B map the CURRENT potential measure into each primitive's drive.
    Neither the weights nor the hard certificates are SSM's policy-indexed morph.
    """
    base: tuple[tuple[float, ...], ...]
    certified: tuple[tuple[bool, ...], ...]
    A: tuple[tuple[float, ...], ...]
    B: tuple[tuple[float, ...], ...]
    c: float = 0.35   # N->P relational conditioning
    d: float = 0.3    # P->N relational conditioning

    def __post_init__(self):
        m = len(self.base)
        if not m or any(len(row) != m for rows in (self.base, self.certified, self.A, self.B) for row in rows) or any(len(rows) != m for rows in (self.base, self.certified, self.A, self.B)):
            raise ContractError('all maps must be nonempty and square over the SAME potential carrier')
        if max(abs(self.c), abs(self.d)) >= 1:
            raise ContractError('this implementation requires max(|c|,|d|)<1 for contraction')
        if any(w < 0 or w != w or w == float('inf') for row in self.base for w in row):
            raise ContractError('base reachability must be finite and nonnegative')
        if any(not any(self.base[i][j] > 0 and self.certified[i][j] for j in range(m)) for i in range(m)):
            raise ContractError('NO_CERTIFIED_SUCCESSOR; GHOST or safe fallback required, not a silent override')

    @property
    def size(self) -> int:
        return len(self.base)


def _dot(a: Sequence[float], b: Sequence[float]) -> float:
    return sum(x * y for x,y in zip(a,b))


def _mul(a: Sequence[Sequence[float]], b: Sequence[float]) -> tuple[float, ...]:
    return tuple(_dot(row,b) for row in a)


def _validate_phi(phi: Sequence[float], n: int) -> tuple[float, ...]:
    if len(phi) != n or any(v < 0 or v != v or v == float('inf') for v in phi):
        raise ContractError('potential is a finite nonnegative measure over V')
    if not isclose(sum(phi),1.0,rel_tol=0,abs_tol=1e-10):
        raise ContractError('the normalized reference chart uses total potential mass 1')
    return tuple(phi)


def coupled_influence(system: PotentialSystem, phi: Sequence[float], *, tol:float=1e-13, max_iter:int=1000) -> tuple[tuple[float, ...],tuple[float, ...]]:
    """Simultaneously solve p=tanh(A phi+c n), n=tanh(B phi+d p).

    Jacobi update from prior (p,n): neither primitive runs as a proposal/filter stage.
    Contractive in max norm for max(|c|,|d|)<1.
    """
    phi = _validate_phi(phi,system.size)
    a, b = _mul(system.A,phi), _mul(system.B,phi)
    p, n = (0.0,)*system.size, (0.0,)*system.size
    for _ in range(max_iter):
        new_p = tuple(tanh(ai+system.c*ni) for ai,ni in zip(a,n))
        new_n = tuple(tanh(bi+system.d*pi) for bi,pi in zip(b,p))
        delta = max(*(abs(v-w) for u,vv in ((p,new_p),(n,new_n)) for v,w in zip(u,vv)))
        p,n=new_p,new_n
        if delta <= tol:
            return p,n
    raise ContractError('fixed point did not converge in declared iteration budget')


def kernels(system: PotentialSystem, phi: Sequence[float]) -> tuple[tuple[tuple[float,...],...],tuple[tuple[float,...],...],tuple[tuple[float,...],...]]:
    """Nonnegative P/N weights and derived Q kernel, all on the same potential carrier.

    Q is a normalized *pointwise conjunction*, not composition of P then N.
    Hard certificate support is a separate operational assumption.
    """
    p,n=coupled_influence(system,phi)
    m=system.size
    P=tuple(tuple(system.base[i][j]*exp(p[j]) for j in range(m)) for i in range(m))
    N=tuple(tuple((1.0 if system.certified[i][j] else 0.0)*exp(n[j]) for j in range(m)) for i in range(m))
    raw=tuple(tuple(P[i][j]*N[i][j] for j in range(m)) for i in range(m))
    Q=tuple(tuple(v/sum(row) for v in row) for row in raw)
    return P,N,Q


def forward(kernel: Sequence[Sequence[float]], phi: Sequence[float]) -> tuple[float,...]:
    """Forward action on a potential measure, the 'X potential' view."""
    return tuple(sum(phi[i]*kernel[i][j] for i in range(len(phi))) for j in range(len(phi)))


def backward(kernel: Sequence[Sequence[float]], probe: Sequence[float]) -> tuple[float,...]:
    """Adjoint action on a future valuation, the 'potential X' view."""
    return tuple(_dot(row,probe) for row in kernel)


def adjoint_residual(kernel: Sequence[Sequence[float]], phi:Sequence[float], probe:Sequence[float]) -> float:
    return _dot(forward(kernel,phi),probe) - _dot(phi,backward(kernel,probe))


def step(system: PotentialSystem,phi:Sequence[float]) -> tuple[float,...]:
    return forward(kernels(system,phi)[2],_validate_phi(phi,system.size))


def scalar_cross_sensitivity(a:float,b:float,c:float,d:float) -> tuple[float,float]:
    """d p / d b and d n / d a for the coupled tanh scalar fixed point."""
    if max(abs(c),abs(d))>=1: raise ContractError('outside contraction chart')
    p=n=0.
    for _ in range(1000):
        p2,n2=tanh(a+c*n),tanh(b+d*p)
        if max(abs(p2-p),abs(n2-n))<1e-14: p,n=p2,n2;break
        p,n=p2,n2
    dp=1-p*p;dn=1-n*n
    den=1-c*d*dp*dn
    return c*dp*dn/den, d*dp*dn/den


def sample_system(c=0.35,d=0.3) -> PotentialSystem:
    # 3 potential modes, reachability is graph structure, not a cosmology.
    return PotentialSystem(
        base=((2.0,1.0,0.4),(0.5,2.0,0.75),(0.25,1.0,2.0)),
        certified=((True,True,False),(False,True,True),(True,False,True)),
        A=((0.2,0.6,-0.1),(0.4,0.2,0.4),(-0.2,0.3,0.5)),
        B=((0.4,-0.2,0.2),(0.3,0.5,-0.2),(0.1,0.4,0.1)),
        c=c,d=d,
    )


if __name__ == '__main__':
    s=sample_system()
    phi=(0.7,0.2,0.1)
    print('Potential carrier size:',s.size)
    for t in range(8):
        p,n=coupled_influence(s,phi)
        print(f't={t} potential={tuple(round(v,6) for v in phi)} P={tuple(round(v,5) for v in p)} N={tuple(round(v,5) for v in n)}')
        phi=step(s,phi)
