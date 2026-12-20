"""Match the figure of the karate club network to the graph (all isomorphisms), and list the
vertices of each colour and on each side of the dashed line.
Usage: python3 match_figure.py FIGURE.eps PARSED.txt EDGE_FILE"""
import re, sys
par = open(sys.argv[2]).read().splitlines()
V = []
for line in par:
    if line.startswith('EDGES'):
        FE = eval(line[6:])
    else:
        k, x, y = line.split()[:3]
        col = 'blue' if 'color=(0.0078' in line else 'yellow'
        V.append((float(x), float(y), col))
K = [tuple(map(int, l.split())) for l in open(sys.argv[3]).read().splitlines()]
n = 34
KA = {i: set() for i in range(1, n + 1)}
for u, v in K: KA[u].add(v); KA[v].add(u)
FA = {i: set() for i in range(n)}
for u, v in FE: FA[u].add(v); FA[v].add(u)
print('karate edges', len(K), 'figure edges', len(FE))
# backtracking isomorphism figure -> karate
order = sorted(range(n), key=lambda v: -len(FA[v]))
sols = []
def bt(i, m, used):
    if len(sols) > 5: return
    if i == n: sols.append(dict(m)); return
    v = order[i]
    for c in range(1, n + 1):
        if c in used or len(KA[c]) != len(FA[v]): continue
        ok = all((m[u] in KA[c]) == (u in FA[v]) for u in m)
        if ok:
            m[v] = c; used.add(c); bt(i + 1, m, used); del m[v]; used.discard(c)
bt(0, {}, set())
print('isomorphisms found:', len(sols))
# dashed line (page coords) from the EPS
eps = open(sys.argv[1]).read()
seg = eps.split('[ 12.6] 0 d', 1)[1].split(' S', 1)[0]
pts = [tuple(map(float, p)) for p in re.findall(r'([\d.]+) ([\d.]+) [ml]', seg)]
def side(x, y):
    # x of dashed line at height y (take the crossing nearest)
    xs = []
    for (x1, y1), (x2, y2) in zip(pts, pts[1:]):
        if min(y1, y2) <= y <= max(y1, y2) and y1 != y2:
            xs.append(x1 + (y - y1) * (x2 - x1) / (y2 - y1))
    if not xs: return '?'
    return 'L' if x < min(xs) else 'R'
HI = {1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 17, 18, 20, 22}
for s in sols:
    blue = sorted(s[v] for v in range(n) if V[v][2] == 'blue')
    yellow = sorted(s[v] for v in range(n) if V[v][2] == 'yellow')
    L = sorted(s[v] for v in range(n) if side(V[v][0], V[v][1]) == 'L')
    R = sorted(s[v] for v in range(n) if side(V[v][0], V[v][1]) == 'R')
    print('yellow:', yellow); print('blue  :', blue)
    print('dashed-line left:', L); print('dashed-line right:', R)
    print('left == networkx Mr. Hi club?', set(L) == HI, 'sym diff', set(L) ^ HI)
    print('yellow vs networkx Mr. Hi: sym diff', set(yellow) ^ HI)
    print('yellow vs dashed-left: sym diff', set(yellow) ^ set(L))
