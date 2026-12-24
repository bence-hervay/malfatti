"""The look of every figure and animation: colours, line widths, sizes, fonts, layout.

Change the palette here and re-run the scripts. Lengths are in pixels for a panel 1000 px across
(the drawing code scales them to the actual panel), unless the name says otherwise.

Conventions shared by all pictures
    Triangle ABC in a fixed orientation: A bottom-left, B bottom-right, C top (side c horizontal);
    angles alpha, beta, gamma at A, B, C; sides a, b, c opposite.
    Shape space: the triangle of angle triples (alpha, beta, gamma), alpha + beta + gamma = pi, drawn
    as an equilateral triangle with the corner alpha = pi bottom-left, beta = pi bottom-right,
    gamma = pi top (the equilateral triangle shape at the centre).
"""

# --------------------------------------------------------------------------- colours

BACKGROUND = "#000000"
TRIANGLE = "#FFFFFF"            # triangle outlines
DISC_LEVELS = (                 # disc fill by level (draw.disc_levels): the incircle 0, a corner chain's j-th
    "#2B7FFF",                  # disc j, a gap disc one more than the deeper of its two neighbours; deeper
    "#8E51FF",                  # ones take the last. Tailwind's blue-500, violet-500, fuchsia-500, pink-400:
    "#E12AFB",                  # each at least 4.7:1 against the black background, neighbours clearly apart,
    "#FB64B6",                  # all away from the green contact lines and red contact points
)
DISC = DISC_LEVELS[0]           # one colour for every disc, where no levels are given (GRAPH_DISC_NODE)
CONTACT_POINT = "#FF0000"       # contact points
CONTACT_LINE = "#00FF00"        # from a disc centre to its contact points
LABEL = "#FFFFFF"               # the few text labels (notation figure, shape-space corners)
ANGLE_ARC = "#FFFFFF"           # angle marks in the notation figure
SHAPE_OUTLINE = "#FFFFFF"       # outline of the shape-space triangle
REGION_BOUNDARY = "#000000"     # lines between greedy regions in the region maps

DENSITY_CMAP = "magma"          # a perceptually uniform matplotlib colour map
DENSITY_RANGE = (0.0, 1.0)      # part of the colour map that is used (low, high)
DENSITY_GAMMA = 3.0             # colour = cmap((density / max density)^gamma): > 1 spreads the top of the range

REGION_COLOURS = {              # greedy arrangement type -> colour, keyed by the longest corner chain
    1: "#641A80",               # spread out: 1+0+0, 1+1+0, 1+1+1    (magma at 0.30)
    2: "#E44F64",               # 2+0+0, 2+1+0                       (magma at 0.62)
    3: "#FECF92",               # 3+0+0                              (magma at 0.90)
}

# --------------------------------------------------------------------------- line widths and sizes (px per 1000 px)

TRIANGLE_WIDTH = 6.0            # triangle outline (thick enough to stay visible where discs touch it when
                                # the picture is shown scaled down, e.g. 40% on GitHub)
SHAPE_OUTLINE_WIDTH = 2.5       # outline of the shape-space triangle (colour maps, shape-space figure)
MINI_TRIANGLE_WIDTH = 3.5       # the small triangles of the shape-space figure (px per 1000 px of the figure)
CONTACT_LINE_WIDTH = 3.0
CONTACT_POINT_RADIUS = 7.0
CONTACT_LINE_MAX_FRACTION = 0.1     # but at most this fraction of the disc's radius
CONTACT_POINT_MAX_FRACTION = 0.3    # but at most this fraction of the smaller radius at the contact
REGION_BOUNDARY_WIDTH = 3.0
ANGLE_ARC_WIDTH = 2.5
MIN_DISC_RADIUS = 0.35          # discs smaller than this (actual px) are not drawn (infinite chains)

# --------------------------------------------------------------------------- text

FONT = "cm"                     # matplotlib mathtext font set: "cm" (Computer Modern) or "stix"
LABEL_SIZE = 46.0               # notation figure (px per 1000 px)
CORNER_LABEL_SIZE = 44.0        # shape-space corner labels (px per 1000 px)

# --------------------------------------------------------------------------- layering (matplotlib zorder)

Z_DISCS = 2                     # the discs
Z_TRIANGLE = 3                  # triangle outlines: above the discs, so a disc touching a side never hides it
Z_CONTACT_LINES = 4             # contact lines and points above the outline (contact points lie on the sides)
Z_CONTACT_POINTS = 5
Z_TEXT = 6

# --------------------------------------------------------------------------- contact graph (figures/contact-graph-example.png)

GRAPH_SIDE_NODE = "#FFFFFF"     # the three sides
GRAPH_DISC_NODE = DISC          # the discs, if contact_graph gets no levels (the example figure gives them)
GRAPH_CONTACT_EDGE = CONTACT_LINE
GRAPH_CORNER_EDGE = TRIANGLE    # the outer triangle (the corners, where two sides meet)
GRAPH_NODE_RADIUS = 24.0        # px per 1000 px
GRAPH_EDGE_WIDTH = 6.0
GRAPH_CORNER_EDGE_WIDTH = TRIANGLE_WIDTH

# --------------------------------------------------------------------------- 16 discs (figures/sixteen.png)

SIXTEEN_COLOURS = ("#155DFC", "#E12AFB", "#FF6900", "#FFFFFF", "#00D3F2")     # one for each depth, far apart
SIXTEEN_LINE = 0.03             # width of a contact line, as a fraction of the radius of its disc
SIXTEEN_POINT = 0.06            # radius of a contact point, as a fraction of the radius of the smaller disc
SIXTEEN_TRIANGLE_WIDTH = 4.5
SIXTEEN_SIZE = 1260             # px, width and height
SIXTEEN_MARGIN = 0.05

# --------------------------------------------------------------------------- the plot of the CPU hours (figures/proof-cost.png)

COST_COLOURS = {"kernel": DISC, "native_decide": "#FF6900"}     # apart for every kind of colour vision
COST_GRID = "#3A3A3A"
COST_AXES = "#B8B8B8"           # numbers on the axes
COST_SIZE = (1200, 800)         # px

# --------------------------------------------------------------------------- general layout

MARGIN = 0.06                   # free border around a drawing, as a fraction of the panel
MAP_SIZE = 1024                 # colour maps: MAP_SIZE x MAP_SIZE pixels
MAP_TRIANGLE = 0.86             # side of the shape-space triangle as a fraction of MAP_SIZE

# --------------------------------------------------------------------------- figure layout (scripts/figures.py)
# Sizes of the figures in pixels. A figure's *_UNIT scales the sizes above (line widths, dots, fonts:
# "px per 1000 px") to that figure: unit 1.0 draws them as listed.

NOTATION_HEIGHT = 1000          # notation.png (the width follows from the triangle)
NOTATION_UNIT = 1.0
CHAINS_HEIGHT = 1000            # chains.png, chains-gap.png
CHAINS_UNIT = 1.0
SHAPE_SPACE_SIZE = 1536         # shape-space.png is SIZE x SIZE
SHAPE_SPACE_SPACING = 14        # least distance between two of its small triangles, in px, measured
                                # between the outlines' centre lines (the strokes have round joins)
PACKINGS_ROW_HEIGHT = 340       # packings.png: height of a row; a triangle is drawn as high as the row
PACKINGS_MAX_WIDTH = 2.2        # ... unless it would be wider than this many rows
PACKINGS_COLUMN_GAP = 110
PACKINGS_ROW_GAP = 70
PACKINGS_MARGIN = 60
PACKINGS_UNIT = 1.0
CONTACT_PANEL_WIDTH = 720       # contact-graphs-n*.png: one panel per contact type, as wide as this and as
CONTACT_COLUMNS = 4             # high as the equilateral triangle, CONTACT_COLUMNS per row
CONTACT_GAP = 36
CONTACT_MARGIN = 45
CONTACT_PANEL_MARGIN = 0.05     # free border inside a panel, as a fraction of the panel
CONTACT_UNIT = 1.37             # = 1.9 x panel width / 1000
CONTACT_ALL_PANEL_WIDTH = 250   # contact-graphs-n4-all.png: one small panel per labelled graph
CONTACT_ALL_PER_ROW = 12        # at most this many per row (a type is never split over two rows)
CONTACT_ALL_GAP = 10            # between the panels of one type
CONTACT_ALL_TYPE_GAP = 70       # between types (and between rows)
CONTACT_ALL_UNIT = 0.55
EXAMPLE_HEIGHT = 800            # contact-graph-example.png: the packing and its contact graph, side by side
EXAMPLE_GAP = 120
EXAMPLE_UNIT = 1.0
MALFATTI_HEIGHTS = (800, 1400)  # malfatti-equilateral.png, malfatti-sharp.png (two panels side by side)
MALFATTI_GAP = 0.08             # between the two panels, as a fraction of the height
MALFATTI_MARGIN = 0.05          # free border, as a fraction of the height
MALFATTI_UNIT = 1.0             # the same in both, so the lines are equally thick

# --------------------------------------------------------------------------- animations (scripts/animations.py)

VIDEO_SIZE = (1600, 800)        # MP4 / WebM: width x height in pixels (two square panels side by side)
VIDEO_FPS = 30
GIF_SIZE = (800, 400)           # the small GIFs for the README
GIF_FPS = 20                    # GIF delays are whole centiseconds: 20 fps = 5 cs per frame exactly
PATH = "#FFFFFF"                # the closed path of the moving point in shape space
PATH_ALPHA = 0.3
PATH_WIDTH = 2.5
DOT = "#FFFFFF"                 # the moving point
DOT_EDGE = "#000000"            # its ring (keeps it visible on the light region colours)
DOT_RADIUS = 13.0
DOT_EDGE_WIDTH = 4.0
ANIMATION_MARGIN = 0.05         # free border around the moving triangle, as a fraction of its panel
