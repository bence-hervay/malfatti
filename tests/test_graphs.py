import itertools

import networkx as nx
import pytest

from malfatti import (
    CONTACT_TYPES,
    class_of,
    contact_classes,
    contact_type,
    graph_from_edges,
    greedy,
    optimum,
    triangulations,
)
from malfatti.graphs import ContactGraph, parse_pattern

from conftest import random_triangles

A000260 = [1, 1, 3, 13, 68, 399, 2530]
CLASSES = [1, 1, 1, 4, 16, 78, 457]


@pytest.mark.parametrize("n", range(7))
def test_counts(n):
    assert len(triangulations(n)) == A000260[n]
    cl = contact_classes(n)
    assert len(cl) == CLASSES[n]
    assert sum(len(c.images) for c in cl) == A000260[n]
    assert {img.faces for c in cl for _, img in c.images} == set(triangulations(n))
    assert [c.index for c in cl] == list(range(1, len(cl) + 1))
    if 1 <= n <= 4:
        assert len({c.description for c in cl}) == len(cl)
        assert [c.label for c in cl] == sorted(c.label for c in cl)
    else:
        assert all(c.label is None for c in cl)


def test_contact_type_labels():
    """The 22 labelled types for n <= 4: each labelled pattern is a rigid contact graph of its type, the
    greedy types are the chain types, and the labels the Lean leaves use are there."""
    assert len(CONTACT_TYPES) == 1 + 1 + 4 + 16
    assert [c.label for c in contact_classes(3)] == ["3.01", "3.02", "3.03", "3.06"]
    assert [c.label for c in contact_classes(4)] == [f"4.{k:03d}" for k in range(1, 13)] + ["4.040", "4.041",
                                                                                             "4.042", "4.043"]
    for label, (pattern, _) in CONTACT_TYPES.items():
        n, edges = parse_pattern(pattern)
        assert label.startswith(f"{n}.") and len(edges) == 3 * n
        assert class_of(edges, n).label == label
        assert contact_type(label).pattern == pattern
    greedy_types = {c.label: c.chain_allocation for n in range(1, 5) for c in contact_classes(n) if c.chain_allocation}
    assert greedy_types == {"1.01": (0, 0, 0), "2.01": (1, 0, 0), "3.01": (2, 0, 0), "3.03": (1, 1, 0),
                            "4.003": (3, 0, 0), "4.009": (2, 1, 0), "4.011": (1, 1, 1)}
    malfatti = contact_type("3.06").graph
    assert all(len(malfatti.sides_of(i)) == 2 for i in range(3)) and len(malfatti.disc_contacts) == 3


def test_pattern_round_trip():
    for n in range(1, 5):
        for c in contact_classes(n):
            for _, g in c.images:
                assert graph_from_edges(parse_pattern(g.pattern)[1], n).faces == g.faces


def _nx(g: ContactGraph):
    G = nx.Graph()
    G.add_nodes_from(range(g.n + 3))
    G.add_edges_from(g.edges)
    G.add_edges_from([(0, 1), (1, 2), (0, 2)])
    for v in G:
        G.nodes[v]["c"] = min(v, 3)
    return G


@pytest.mark.parametrize("n", range(1, 5))
def test_independent_checks(n):
    """3n contacts, every disc >= 3 contacts, planar with the sides outside, pairwise non-isomorphic (networkx)."""
    gs = [ContactGraph(n, f) for f in triangulations(n)]
    for g in gs:
        assert len(g.edges) == 3 * n
        G = _nx(g)
        assert all(G.degree(v) >= 3 for v in range(3, n + 3))
        G.add_edges_from([("apex", 0), ("apex", 1), ("apex", 2)])
        assert nx.check_planarity(G)[0]
        assert graph_from_edges(g.edges, n).faces == g.faces
    match = lambda a, b: a["c"] == b["c"]
    for g, h in itertools.combinations(gs, 2):
        assert not nx.is_isomorphic(_nx(g), _nx(h), node_match=match)


def test_greedy_contact_graph_is_a_chain_class():
    """For n <= 4 the greedy packing realises the class 'incircle + corner chains' of its allocation."""
    for T in random_triangles(200, seed=5, min_angle=0.05):
        for n in range(2, 5):
            P = greedy(T, n)
            c = class_of(P.contact_edges(1e-9), n)
            assert c.chain_allocation == tuple(sorted(optimum(T, n).info["allocation"], reverse=True))
