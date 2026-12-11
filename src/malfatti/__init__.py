"""Discs in a triangle: the parametrisation t_X = tan((pi - X)/4), greedy and chain packings,
Malfatti circles, rigid contact graphs (contact types) and their realisations.

Conventions: the incircle is the unit circle at the origin (areas are in units of the incircle
area, so a packing's area is sum r^2); index 0, 1, 2 is the angle alpha, beta, gamma and the opposite
side A, B, C; contact-graph vertices 0, 1, 2 are the sides and 3 + i is disc i.

Modules
    shape     Triangle, angles <-> phi <-> t, the shape-space map, shape grids
    discs     Disc, Packing (area, validity, contacts)
    packings  corner chains, the optimum for n <= 4, the literal greedy, Malfatti circles, gap discs
    graphs    contact graphs with 3n contacts (triangulations), classes up to relabelling the sides,
              the contact types 1.01 .. 4.043 for n <= 4
    realise   solving the tangency equations of a contact graph in a given triangle
    maps      density and greedy regions over shape space (vectorised; used by the colour maps)
    draw      pictures (matplotlib, Pillow); style: their colours, sizes and layout
"""

from .discs import Contact, Disc, Packing
from .graphs import (
    CONTACT_TYPES,
    ContactClass,
    ContactGraph,
    class_of,
    contact_classes,
    contact_type,
    graph_from_edges,
    triangulations,
)
from .packings import (
    best_allocation,
    best_chain_packing,
    chain_area,
    chain_packing,
    corner_disc,
    corner_radius,
    gap_disc,
    gap_radius,
    greedy,
    incircle,
    malfatti_packing,
    malfatti_radii,
    optimum,
)
from .realise import Realisation, best_class_realisation, best_realisation, realisations
from .shape import (
    ANGLE_NAMES,
    S3,
    SIDE_NAMES,
    Triangle,
    angles_from_t,
    angles_to_xy,
    quadric,
    shape_grid,
    t_from_angles,
    third_t,
    xy_to_angles,
)

__all__ = [
    "Contact", "Disc", "Packing",
    "CONTACT_TYPES", "ContactClass", "ContactGraph", "class_of", "contact_classes", "contact_type",
    "graph_from_edges", "triangulations",
    "best_allocation", "best_chain_packing", "chain_area", "chain_packing", "corner_disc", "corner_radius",
    "gap_disc", "gap_radius", "greedy", "incircle", "malfatti_packing", "malfatti_radii", "optimum",
    "Realisation", "best_class_realisation", "best_realisation", "realisations",
    "ANGLE_NAMES", "S3", "SIDE_NAMES", "Triangle", "angles_from_t", "angles_to_xy", "quadric", "shape_grid",
    "t_from_angles", "third_t", "xy_to_angles",
]
