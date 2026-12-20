"""Read the vertices (circles, with their colours) and the edges (segments) of a vector figure of
the karate club network: ZachDegNC.eps or ZachNoDegNC.eps of the arXiv source of the paper.
Usage: python3 read_figure.py FIGURE.eps > PARSED.txt"""
import re, sys, itertools
path = sys.argv[1]
txt = open(path).read()
body = txt.split('%%EndPageSetup', 1)[1]
toks = body.split()
# walk tokens; track current color, transform stack (only the flip cm), path points
stack = []; color = None; cur = []; flip = False; flips = []
edges = []; verts = []
i = 0
nums = []
def P(x, y):
    return (0.999964 * x, 275.949829 - y) if flip else (x, y)
while i < len(toks):
    t = toks[i]
    try:
        nums.append(float(t)); i += 1; continue
    except ValueError:
        pass
    if t == 'q': flips.append(flip)
    elif t == 'Q': flip = flips.pop() if flips else False
    elif t == 'cm':
        if nums[-6:] == [0.999964, 0, 0, -1, 0, 275.949829]: flip = True
    elif t == 'rg': color = tuple(nums[-3:])
    elif t == 'g': color = (nums[-1],) * 3
    elif t == 'm': cur = [P(*nums[-2:])]
    elif t == 'l': cur.append(P(*nums[-2:]))
    elif t == 'c': cur.append(P(*nums[-2:])); cur.append(P(*nums[-4:-2])); cur.append(P(*nums[-6:-4]))
    elif t == 'S':
        if len(cur) == 2 and color == (0, 0, 0): edges.append(tuple(cur))
        cur = []
    elif t == 'f':
        xs = [p[0] for p in cur]; ys = [p[1] for p in cur]
        verts.append(((min(xs) + max(xs)) / 2, (min(ys) + max(ys)) / 2, (max(xs) - min(xs)) / 2, color))
        cur = []
    elif t == 'h': pass
    nums = []
    i += 1
print('vertices', len(verts), 'edges', len(edges), file=sys.stderr)
def nearest(p):
    d = sorted((((v[0]-p[0])**2 + (v[1]-p[1])**2) ** .5, k) for k, v in enumerate(verts))
    return d[0]
E = set(); bad = 0
for a, b in edges:
    (da, ka), (db, kb) = nearest(a), nearest(b)
    if da > 1.0 or db > 1.0: bad += 1
    E.add((min(ka, kb), max(ka, kb)))
print('edge endpoints off-centre:', bad, 'distinct edges', len(E), file=sys.stderr)
deg = [0] * len(verts)
for u, v in E: deg[u] += 1; deg[v] += 1
for k, v in enumerate(verts):
    print(k, f"{v[0]:.1f} {v[1]:.1f} r={v[2]:.2f} color={v[3]} deg={deg[k]}")
print('EDGES', sorted(E))
