import numpy as np

from malfatti import Triangle, best_class_realisation, chain_area, contact_classes, optimum, realisations


def test_realisations_are_valid(shapes):
    for T in shapes[:3]:
        for c in contact_classes(3) + contact_classes(4)[:6]:
            for r in realisations(c.graph, T, starts=24):
                P = r.packing
                assert P.is_valid(1e-9) and r.residual < 1e-9 and r.margin >= -1e-9
                assert len(r.contacts) == 3 * c.n
                for ct in r.contacts:                              # contact points on both objects
                    p = np.array(ct.point)
                    for w in (ct.u, ct.v):
                        if w < 3:
                            assert abs(T.normals[w] @ p - 1) < 1e-8
                        else:
                            d = P.discs[w - 3]
                            assert abs(np.linalg.norm(p - d.c) - d.radius) < 1e-8


def test_chain_classes_realise_the_chain_packing():
    T = Triangle.from_degrees(35, 80)
    for n in (3, 4):
        P = optimum(T, n)
        alloc = tuple(sorted(P.info["allocation"], reverse=True))
        cls = next(c for c in contact_classes(n) if c.chain_allocation == alloc)
        r = best_class_realisation(cls, T, starts=32)
        assert abs(r.area - P.area) < 1e-12


def test_best_class_is_greedy():
    """Over all contact graphs of n = 3 and n = 4 discs, the best valid realisation is the greedy value."""
    for T in (Triangle.from_degrees(50, 60), Triangle.from_degrees(25, 120)):
        for n in (3, 4):
            best = max(r.area for c in contact_classes(n)
                       if (r := best_class_realisation(c, T, starts=24)) is not None)
            assert abs(best - chain_area(T.t, n)) < 1e-12


def test_jacobians_match_finite_differences():
    from malfatti.realise import System, random_starts
    T = Triangle.from_degrees(40, 75)
    for c in contact_classes(4)[::3]:
        S = System(c.graph)
        Z = random_starts(S, T, 4, np.random.default_rng(7))
        U = np.broadcast_to(T.normals, (len(Z), 3, 2))
        for scaled in (False, True):
            _, J = S.residual(U, Z, scaled=scaled)
            h = 1e-6
            for j in range(Z.shape[1]):
                dZ = np.zeros_like(Z)
                dZ[:, j] = h
                Fp, _ = S.residual(U, Z + dZ, jacobian=False, scaled=scaled)
                Fm, _ = S.residual(U, Z - dZ, jacobian=False, scaled=scaled)
                assert np.allclose((Fp - Fm) / (2 * h), J[:, :, j], rtol=1e-5, atol=1e-6)
