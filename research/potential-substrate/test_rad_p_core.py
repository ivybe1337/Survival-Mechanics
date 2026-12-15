#!/usr/bin/env python3
"""Deterministic conformance and counterexamples; NOT a physics or superiority benchmark."""
import math
import random
import unittest
from dataclasses import replace
from rad_p_core import (
    PotentialSystem, ContractError, coupled_influence, kernels, forward, backward,
    adjoint_residual, step, scalar_cross_sensitivity, sample_system,
)


class PotentialSubstrateTests(unittest.TestCase):
    def setUp(self):
        self.s=sample_system()
        self.phi=(0.7,0.2,0.1)

    def test_pn_not_sequential(self):
        p,n=coupled_influence(self.s,self.phi)
        self.assertTrue(all(abs(p[i]-math.tanh(sum(a*b for a,b in zip(self.s.A[i],self.phi))+self.s.c*n[i]))<1e-11 for i in range(3)))
        self.assertTrue(all(abs(n[i]-math.tanh(sum(a*b for a,b in zip(self.s.B[i],self.phi))+self.s.d*p[i]))<1e-11 for i in range(3)))

    def test_pn_both_nontrivial(self):
        p,n=coupled_influence(self.s,self.phi)
        self.assertTrue(any(abs(v)>0.01 for v in p))
        self.assertTrue(any(abs(v)>0.01 for v in n))

    def test_cross_conditioning_changes_both(self):
        p0,n0=coupled_influence(sample_system(c=0,d=0),self.phi)
        p1,n1=coupled_influence(self.s,self.phi)
        self.assertTrue(any(abs(a-b)>1e-5 for a,b in zip(p0,p1)))
        self.assertTrue(any(abs(a-b)>1e-5 for a,b in zip(n0,n1)))

    def test_cross_derivative_analytic_vs_finite_difference(self):
        a,b,c,d=0.2,0.1,0.35,0.30
        dp_db,dn_da=scalar_cross_sensitivity(a,b,c,d)
        eps=1e-5
        def fixed(a,b):
            p=n=0.
            for _ in range(200):
                new_p,new_n=math.tanh(a+c*n),math.tanh(b+d*p)
                p,n=new_p,new_n
            return p,n
        numeric_dp_db=(fixed(a,b+eps)[0]-fixed(a,b-eps)[0])/(2*eps)
        numeric_dn_da=(fixed(a+eps,b)[1]-fixed(a-eps,b)[1])/(2*eps)
        self.assertAlmostEqual(dp_db,numeric_dp_db,places=8)
        self.assertAlmostEqual(dn_da,numeric_dn_da,places=8)

    def test_no_cross_coupling_null_case(self):
        dp_db,dn_da=scalar_cross_sensitivity(0.2,0.1,0.,0.)
        self.assertEqual((dp_db,dn_da),(0.,0.))

    def test_p_n_dual_forward_backward_are_not_same_type(self):
        P,N,Q=kernels(self.s,self.phi)
        probe=(0.9,0.1,0.5)
        self.assertNotEqual(forward(P,self.phi),backward(P,probe))
        self.assertNotEqual(forward(N,self.phi),backward(N,probe))
        self.assertNotEqual(forward(Q,self.phi),backward(Q,probe))

    def test_adjoint_identities(self):
        P,N,Q=kernels(self.s,self.phi)
        for kernel in (P,N,Q):
            self.assertAlmostEqual(adjoint_residual(kernel,self.phi,(0.9,0.1,0.5)),0.,places=12)

    def test_Q_is_row_stochastic(self):
        _,_,Q=kernels(self.s,self.phi)
        self.assertTrue(all(abs(sum(row)-1.)<1e-14 for row in Q))

    def test_Q_not_independent_primitive(self):
        P,N,Q=kernels(self.s,self.phi)
        for i in range(3):
            den=sum(P[i][j]*N[i][j] for j in range(3))
            for j in range(3):
                self.assertAlmostEqual(Q[i][j],P[i][j]*N[i][j]/den)

    def test_excluded_transition_has_zero_Q(self):
        _,_,Q=kernels(self.s,self.phi)
        self.assertTrue(all(Q[i][j]==0. for i in range(3) for j in range(3) if not self.s.certified[i][j]))

    def test_unknown_stays_uncertified(self):
        # U is not A; operational execution mask encodes independently certified A only.
        s=replace(self.s,certified=((True,False,False),self.s.certified[1],self.s.certified[2]))
        Q=kernels(s,self.phi)[2]
        self.assertEqual(Q[0][1],0.)

    def test_no_certified_successor_refuses(self):
        cert=(tuple(False for _ in range(3)),)+self.s.certified[1:]
        with self.assertRaisesRegex(ContractError,'NO_CERTIFIED_SUCCESSOR'):
            replace(self.s,certified=cert)

    def test_potential_mass_preserved_not_physics_claim(self):
        phi=self.phi
        for _ in range(300):
            phi=step(self.s,phi)
            self.assertAlmostEqual(sum(phi),1.,places=12)
            self.assertTrue(all(v>=0 for v in phi))

    def test_a_lack_of_ghost_can_be_robust_conditionally(self):
        # Support is certified, so every sampled edge remains in its stipulated invariant set.
        phi=self.phi
        for _ in range(30):
            Q=kernels(self.s,phi)[2]
            self.assertTrue(all(Q[i][j]==0 if not self.s.certified[i][j] else True for i in range(3) for j in range(3)))
            phi=step(self.s,phi)

    def test_potential_normalization_contract(self):
        with self.assertRaises(ContractError):
            step(self.s,(0.5,0.2,0.1))

    def test_ill_typed_carrier_refused(self):
        with self.assertRaises(ContractError):
            replace(self.s,A=((1.,2.),)*3)

    def test_infeasible_coupling_refused(self):
        with self.assertRaises(ContractError):
            replace(self.s,c=1.05)

    def test_normalized_potential_does_not_ensure_persistence(self):
        # Counterexample: all rows of Q can converge to the same state despite bounded mass.
        collapsed=PotentialSystem(
            base=((1.,1.),(1.,1.)),certified=((True,True),(True,True)),
            A=((0.,0.),(0.,0.)), B=((0.,0.),(0.,0.)),c=0.,d=0.)
        self.assertEqual(step(collapsed,(1.,0.)),(0.5,0.5))
        self.assertEqual(step(collapsed,(0.,1.)),(0.5,0.5))

    def test_remove_primitive_no_universal_failure_prediction(self):
        # Conditional methodology: P/N ablations cannot universally imply rupture/collapse.
        no_mutual=sample_system(c=0.,d=0.)
        phi=self.phi
        for _ in range(100):
            phi=step(no_mutual,phi)
        self.assertAlmostEqual(sum(phi),1.)

    def test_randomized_conformance(self):
        rng=random.Random(20261108)
        for _ in range(200):
            weights=[rng.random()+0.001 for _ in range(3)]
            mass=tuple(v/sum(weights) for v in weights)
            P,N,Q=kernels(self.s,mass)
            f=tuple(rng.random() for _ in range(3))
            for kernel in (P,N,Q):
                self.assertAlmostEqual(adjoint_residual(kernel,mass,f),0.,places=11)


if __name__=='__main__':
    unittest.main(verbosity=2)
