"""A perfect one-factorization of K66. Python 3, no input and no dependencies."""
from itertools import combinations

P = [
    (0,64), (1,52), (2,60), (3,38), (4,24), (5,11), (6,35), (7,12),
    (8,57), (9,63), (10,30), (13,54), (14,21), (15,61), (16,49), (17,48),
    (18,50), (19,27), (20,33), (22,45), (23,26), (25,40), (28,34), (29,47),
    (31,41), (32,65), (36,56), (37,43), (39,44), (42,62), (46,53), (51,59),
    (55,58)]
R = [
    (0,61), (1,37), (2,50), (3,10), (4,56), (5,43), (6,47), (7,17),
    (8,52), (9,23), (11,30), (12,29), (13,48), (14,28), (15,36), (16,65),
    (18,42), (19,22), (20,63), (21,49), (24,25), (26,34), (27,53), (31,54),
    (32,64), (33,55), (35,38), (39,57), (40,41), (44,62), (45,60), (46,59),
    (51,58)]


def move(u, v, x):
    """Left multiplication by a^u b^v in Q32 on each copy."""
    if x >= 64:
        return x
    side, y = divmod(x, 32)
    w, t = y % 8 + 8*(y//16), (y//8) % 2
    k = (u + (-1)**v * w + 8*v*t) % 16
    return 32*side + k%8 + 8*(v ^ t) + 16*(k//8)


def construct():
    rows = []
    for base in (P, R):
        for g in range(32):
            u, v = g%8 + 8*(g//16), (g//8)%2
            rows.append([(move(u,v,x), move(u,v,y)) for x,y in base])
    rows.append([(64,65)] + [(x,x+16) for x in range(64) if x%32 < 16])
    return rows


def check(rows):
    vertices = list(range(66))
    uncovered = set(combinations(vertices, 2))
    tables = []
    if len(rows) != 65:
        raise ValueError("wrong number of factors")
    for edges in rows:
        if sorted(x for edge in edges for x in edge) != vertices:
            raise ValueError("not a perfect matching")
        mate = {}
        for x,y in edges:
            uncovered.remove((min(x,y), max(x,y)))
            mate[x],mate[y] = y,x
        tables.append(mate)
    if uncovered:
        raise ValueError("uncovered edge")
    count = 0
    for i,j in combinations(range(65), 2):
        x = 0
        tour = []
        for t in range(66):
            tour.append(x)
            x = tables[(i,j)[t%2]][x]
        if x != 0 or sorted(tour) != vertices:
            raise ValueError(f"failed factors {i}, {j}")
        count += 1
    print(f"PASS K66: 65 perfect matchings, 2145 distinct edges, {count} Hamiltonian pairs.")


if __name__ == "__main__":
    check(construct())
