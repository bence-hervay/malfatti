"""Realising a contact graph: solve its 3n tangency equations for a given triangle.

Unknowns: centres c_i and log-radii rho_i = log r_i (so radii stay positive), 3n in all. Equations:

    side contact (s, i):   1 - <u_s, c_i> - r_i = 0              (disc i touches side s from inside)
    disc contact (i, k):   |c_i - c_k| - r_i - r_k = 0           (discs i, k touch from outside)

The square system is solved by Levenberg-Marquardt (Marquardt scaling), vectorised over many
(triangle, start) pairs at once, then polished in the scale-free form (side residual divided by r_i,
disc residual by r_i + r_k), in which tiny discs in sharp corners are as accurate as big ones and in
which a solution is accepted (|residual| <= 1e-10). A solution is a *valid realisation* if, in addition, every disc is
inside the triangle and no two discs overlap (relative tolerance 1e-9). A graph can have several
valid realisations in one triangle; `realisations` returns the distinct ones found from random starts.
"""

from __future__ import annotations

from dataclasses import dataclass

import numpy as np

from .discs import Contact, Disc, Packing
from .graphs import ContactClass, ContactGraph
from .shape import Triangle

RES_TOL = 1e-10      # max |scaled residual| of an accepted solution
FEAS_TOL = 1e-9      # relative tolerance for inside / no overlap


class System:
    """The tangency equations of one contact graph, evaluated for batches of triangles and points."""

    def __init__(self, graph: ContactGraph):
        self.graph = graph
        self.n = n = graph.n
        self.side = np.array(graph.side_contacts, dtype=int).reshape(-1, 2)
        self.pair = np.array(graph.disc_contacts, dtype=int).reshape(-1, 2)
        touching = set(graph.side_contacts)
        self.free_side = np.array([(s, i) for i in range(n) for s in range(3) if (s, i) not in touching],
                                  dtype=int).reshape(-1, 2)
        adj = set(graph.disc_contacts)
        self.free_pair = np.array([(i, k) for i in range(n) for k in range(i + 1, n) if (i, k) not in adj],
                                  dtype=int).reshape(-1, 2)
        self.chain_index = self._chain_index()

    def _chain_index(self):
        """For discs touching both sides through a vertex X: a guess j of their place in a corner chain.

        The disc nearest to X is the third vertex of the face on the corner edge Y-Z; walking from it
        through corner discs of X gives the chain, and its outermost disc gets j = 1."""
        g, out = self.graph, {}
        for X in range(3):
            corner = {i for i in range(g.n) if len(g.sides_of(i)) == 2 and 3 - sum(g.sides_of(i)) == X}
            yz = tuple(sorted({0, 1, 2} - {X}))
            face = next(f for f in g.faces if set(yz) <= set(f))
            path, (v,) = [], set(face) - set(yz)
            while v - 3 in corner and v - 3 not in path:
                path.append(v - 3)
                v = next((3 + k for k in corner - set(path)
                          if tuple(sorted((v - 3, k))) in set(g.disc_contacts)), -1)
            for pos, i in enumerate(path):
                out[i] = len(path) - pos
        return out

    def unpack(self, Z):
        """Centres (B, n, 2) and radii (B, n) from points Z (B, 3n) = (c_0, c_1, ..., rho_0, rho_1, ...)."""
        n = self.n
        return Z[:, : 2 * n].reshape(len(Z), n, 2), np.exp(Z[:, 2 * n:])

    def residual(self, U, Z, jacobian=True, scaled=True):
        """Residuals F (B, 3n) and, optionally, the Jacobian J (B, 3n, 3n) w.r.t. (c, rho).

        Plain residuals 1 - <u_s, c_i> - r_i and |c_i - c_k| - r_i - r_k, divided by the weight
        w = r_i resp. r_i + r_k when `scaled` (then J = (J_plain - F dw)/w)."""
        B, n = len(Z), self.n
        C, r = self.unpack(Z)
        m1 = len(self.side)
        F, w = np.empty((B, 3 * n)), np.empty((B, 3 * n))
        J = np.zeros((B, 3 * n, 3 * n)) if jacobian else None
        dw = np.zeros((B, 3 * n, 3 * n)) if jacobian and scaled else None
        s, i = self.side.T
        u, ri = U[:, s, :], r[:, i]
        F[:, :m1] = 1 - np.einsum("bmj,bmj->bm", u, C[:, i, :]) - ri
        w[:, :m1] = ri
        if jacobian:
            rows = np.arange(m1)
            J[:, rows, 2 * i] = -u[..., 0]
            J[:, rows, 2 * i + 1] = -u[..., 1]
            J[:, rows, 2 * n + i] = -ri
            if scaled:
                dw[:, rows, 2 * n + i] = ri
        i, k = self.pair.T
        d = C[:, i, :] - C[:, k, :]
        L = np.sqrt(np.einsum("bmj,bmj->bm", d, d))
        F[:, m1:] = L - r[:, i] - r[:, k]
        w[:, m1:] = r[:, i] + r[:, k]
        if jacobian:
            rows = m1 + np.arange(len(i))
            g = d / L[..., None]
            J[:, rows, 2 * i] = g[..., 0]
            J[:, rows, 2 * i + 1] = g[..., 1]
            J[:, rows, 2 * k] = -g[..., 0]
            J[:, rows, 2 * k + 1] = -g[..., 1]
            J[:, rows, 2 * n + i] = -r[:, i]
            J[:, rows, 2 * n + k] = -r[:, k]
            if scaled:
                dw[:, rows, 2 * n + i] = r[:, i]
                dw[:, rows, 2 * n + k] = r[:, k]
        if scaled:
            F = F / w
            if jacobian:
                J = (J - F[:, :, None] * dw) / w[:, :, None]
        return F, J

    def margin(self, U, Z):
        """Smallest relative slack of the non-contacts (>= -FEAS_TOL means inside and no overlap)."""
        C, r = self.unpack(Z)
        out = np.full(len(Z), np.inf)
        if len(self.free_side):
            s, i = self.free_side.T
            h = 1 - np.einsum("bmj,bmj->bm", U[:, s, :], C[:, i, :]) - r[:, i]
            out = np.minimum(out, (h / r[:, i]).min(1))
        if len(self.free_pair):
            i, k = self.free_pair.T
            L = np.linalg.norm(C[:, i, :] - C[:, k, :], axis=-1)
            S = r[:, i] + r[:, k]
            out = np.minimum(out, ((L - S) / S).min(1))
        return out

    def valid(self, U, Z):
        """Boolean mask: equations solved (RES_TOL) and the discs form a packing (FEAS_TOL)."""
        F, _ = self.residual(U, Z, jacobian=False)
        ok = np.isfinite(F).all(1) & (np.abs(F).max(1) <= RES_TOL)
        return ok & (self.margin(U, Z) >= -FEAS_TOL)

    def area(self, Z):
        """sum r_i^2 for each point."""
        return np.exp(2 * Z[:, 2 * self.n:]).sum(1)


def solve(system: System, U, Z0, iters=80, polish=8, chunk=4096):
    """Levenberg-Marquardt from each start Z0[b] in triangle U[b] (U: (B, 3, 2) normals). Returns Z.

    First on the plain residuals (which converge from far more starts), then a few iterations on
    the scale-free ones (relative accuracy for tiny discs)."""
    Z0 = np.array(Z0, dtype=float)
    out = np.empty_like(Z0)
    for a in range(0, len(Z0), chunk):
        Z = _lm(system, U[a:a + chunk], Z0[a:a + chunk], iters, scaled=False)
        out[a:a + chunk] = _lm(system, U[a:a + chunk], Z, polish, scaled=True)
    return out


def _lm(system, U, Z, iters, scaled):
    m = Z.shape[1]
    Z = Z.copy()
    F, J = system.residual(U, Z, scaled=scaled)
    bad = ~(np.isfinite(F).all(1) & np.isfinite(J).all((1, 2)))
    F[bad], J[bad] = 1e6, 0.0
    cost = (F ** 2).sum(1)
    mu = np.full(len(Z), 1e-3)
    active = (cost > 1e-26) & ~bad                     # a start with non-finite equations is dropped
    eye = np.eye(m)
    for _ in range(iters):
        idx = np.nonzero(active)[0]
        if len(idx) == 0:
            break
        Ja, Fa = J[idx], F[idx]
        A = np.einsum("bki,bkj->bij", Ja, Ja)
        g = np.einsum("bki,bk->bi", Ja, Fa)
        D = np.einsum("bii->bi", A) + 1e-12
        M = A + (mu[idx, None] * D)[:, :, None] * eye
        try:
            step = -np.linalg.solve(M, g[..., None])[..., 0]
        except np.linalg.LinAlgError:
            step = -np.einsum("bij,bj->bi", np.linalg.pinv(M), g)
        Zn = Z[idx] + step
        Zn[:, 2 * system.n:] = np.clip(Zn[:, 2 * system.n:], -40.0, 1.0)
        Fn, Jn = system.residual(U[idx], Zn, scaled=scaled)
        cn = np.where(np.isfinite(Fn).all(1) & np.isfinite(Jn).all((1, 2)), (Fn ** 2).sum(1), np.inf)
        better = cn < cost[idx]
        b = idx[better]
        Z[b], F[b], J[b], cost[b] = Zn[better], Fn[better], Jn[better], cn[better]
        mu[idx] = np.where(better, np.maximum(mu[idx] / 5, 1e-12), mu[idx] * 4)
        active[idx] = (cost[idx] > 1e-26) & (mu[idx] < 1e10)
    return Z


def random_starts(system: System, T: Triangle, k: int, rng) -> np.ndarray:
    """k starting points. Even ones: centres uniform in the triangle (pulled towards the incircle
    when the triangle is long), radii a random fraction of the distance to the sides. Odd ones follow
    the graph and all scales (sharp corners hold discs far smaller than the incircle): a disc touching
    two sides through X starts as the chain disc of radius t_X^(2j) (j from the graph's chain order or
    random), other discs at a log-uniform homothety ratio t_X^(2j), 0.3 <= j <= n, towards a vertex X,
    next to their side if they touch one."""
    n = system.n
    V, U, t = T.vertices, T.normals, np.array(T.t)
    w = rng.dirichlet([1.0, 1.0, 1.0], size=(k, n))
    C = w @ V
    C /= np.maximum(1.0, np.linalg.norm(C, axis=-1, keepdims=True) / 3.0)
    room = np.maximum((1 - C @ U.T).min(-1), 1e-6)
    r = rng.uniform(0.2, 0.9, size=(k, n)) * room
    g = system.graph
    for b in range(1, k, 2):
        for i in range(n):
            sides = g.sides_of(i)
            if len(sides) == 3:                                  # the incircle
                C[b, i], r[b, i] = 0.0, 1.0
            elif len(sides) == 2:                                # roughly the j-th chain disc at X
                X = 3 - sum(sides)
                j = system.chain_index.get(i, 1) if b % 4 == 1 else rng.integers(1, n)
                rho = t[X] ** (2 * (j + rng.uniform(-0.2, 0.2)))
                C[b, i], r[b, i] = (1 - rho) * V[X], rho
            else:                                                # towards a vertex X (of its side)
                X = rng.choice([x for x in range(3) if x not in sides])
                rho = t[X] ** (2 * rng.uniform(0.3, n))
                p = 0.6 * U[sides[0]] if sides else 0.3 * rng.normal(size=2)
                C[b, i] = (1 - rho) * V[X] + rho * p
                r[b, i] = rho * rng.uniform(0.1, 0.4)
    return np.concatenate([C.reshape(k, 2 * n), np.log(r)], axis=1)


# --------------------------------------------------------------------------- user-facing


@dataclass(frozen=True)
class Realisation:
    """A valid realisation of a contact graph in a triangle."""

    graph: ContactGraph
    packing: Packing
    margin: float           # smallest relative slack of the non-contacts
    residual: float         # max |scaled residual| of the tangency equations

    @property
    def area(self) -> float:
        """Total area sum r_i^2 (units of the incircle area)."""
        return self.packing.area

    @property
    def contacts(self) -> tuple[Contact, ...]:
        """The 3n contacts of the graph with their contact points."""
        C, r, U = self.packing.centres, self.packing.radii, self.packing.triangle.normals
        out = []
        for u, v in self.graph.edges:
            i = v - 3
            if u < 3:
                p = C[i] + r[i] * U[u]
            else:
                d = C[i] - C[u - 3]
                p = C[u - 3] + r[u - 3] * d / np.linalg.norm(d)
            out.append(Contact(u, v, (float(p[0]), float(p[1]))))
        return tuple(out)


def _realisation(system, T, z):
    C, r = system.unpack(z[None])
    g = system.graph
    discs = tuple(Disc((float(C[0, i, 0]), float(C[0, i, 1])), float(r[0, i]), g.role(i), f"disc {i}")
                  for i in range(g.n))
    U = T.normals[None]
    F, _ = system.residual(U, z[None], jacobian=False)
    return Realisation(g, Packing(T, discs), float(system.margin(U, z[None])[0]), float(np.abs(F).max()))


def realisations(graph: ContactGraph, T: Triangle, starts=64, seed=0, guesses=()) -> list[Realisation]:
    """Distinct valid realisations of `graph` in `T` found from `starts` random starts (plus `guesses`,
    given as (centres (n, 2), radii (n,)) pairs), sorted by area, largest first."""
    system = System(graph)
    rng = np.random.default_rng(seed)
    Z0 = [random_starts(system, T, starts, rng)]
    for C, r in guesses:
        Z0.append(np.concatenate([np.ravel(C), np.log(r)])[None])
    Z0 = np.concatenate(Z0)
    U = np.broadcast_to(T.normals, (len(Z0), 3, 2))
    Z = solve(system, U, Z0)
    Z = Z[system.valid(U, Z)]
    out = []
    for z in Z[np.argsort(-system.area(Z))]:
        if all(np.abs(z - y).max() > 1e-6 for y in out):
            out.append(z)
    return [_realisation(system, T, z) for z in out]


def best_realisation(graph: ContactGraph, T: Triangle, starts=64, seed=0) -> Realisation | None:
    """The valid realisation of largest area found, or None."""
    rs = realisations(graph, T, starts, seed)
    return rs[0] if rs else None


def best_class_realisation(cls: ContactClass, T: Triangle, starts=64, seed=0) -> Realisation | None:
    """The best valid realisation in `T` over all labelled graphs of a class."""
    best = None
    for _, g in cls.images:
        r = best_realisation(g, T, starts, seed)
        if r is not None and (best is None or r.area > best.area):
            best = r
    return best


# --------------------------------------------------------------------------- grids (for sweeps)


def realise_on_grid(graph: ContactGraph, triangles, neighbours, starts=16, passes=4, seed=0):
    """Best valid realisation of `graph` at every triangle of a grid.

    Random starts at every shape, then continuation: the best solutions of the neighbouring shapes
    are used as starts, repeated until nothing improves (at most `passes` times).
    Returns (area (M,), Z (M, 3n)); area is nan where no valid realisation was found."""
    system = System(graph)
    M, n = len(triangles), graph.n
    rng = np.random.default_rng(seed)
    Uall = np.array([T.normals for T in triangles])
    Z0 = np.concatenate([random_starts(system, T, starts, rng) for T in triangles])
    owner = np.repeat(np.arange(M), starts)
    best_a, best_z = np.full(M, np.nan), np.full((M, 3 * n), np.nan)

    def absorb(owner, Z0):
        U = Uall[owner]
        Z = solve(system, U, Z0)
        ok = system.valid(U, Z)
        a = system.area(Z)
        changed = np.zeros(M, bool)
        for j in np.nonzero(ok)[0]:
            o = owner[j]
            if not a[j] <= best_a[o] * (1 + 1e-12):  # also true when best_a[o] is nan
                best_a[o], best_z[o] = a[j], Z[j]
                changed[o] = True
        return changed

    changed = absorb(owner, Z0)
    for _ in range(passes):
        own, z0 = [], []
        for o in range(M):
            for q in neighbours[o]:
                if changed[q]:
                    own.append(o)
                    z0.append(best_z[q])
        if not own:
            break
        changed = absorb(np.array(own), np.array(z0))
    return best_a, best_z
