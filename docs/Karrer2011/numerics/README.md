# The karate club divisions of Fig. 1

Numerical checks, not formalized, of the divisions of Zachary's karate club network in Fig. 1 of
the paper.

| File | Contents |
| --- | --- |
| `karate_edges_78.txt` | the network, 34 vertices and 78 edges, numbered from 1 (the edge list of networkx's `karate_club_graph`) |
| `karate_edges_77.txt` | the version with 77 edges, without the edge `{23, 34}` |
| `karate_two_groups.c` | the maxima of `L_NDC` (Eq. (6)) and `L_DC` (Eq. (23)) over all divisions into two groups, by enumeration |
| `read_figure.py` | the circles, their colours, and the segments of a vector figure of the arXiv source (`ZachDegNC.eps`, `ZachNoDegNC.eps`) |
| `match_figure.py` | the isomorphisms between the figure's graph and the network, the vertices of each colour and the sides of the dashed line |

```sh
cc -O2 -fopenmp karate_two_groups.c -lm -o karate_two_groups
./karate_two_groups karate_edges_78.txt
python3 read_figure.py ZachDegNC.eps > deg.txt
python3 match_figure.py ZachDegNC.eps deg.txt karate_edges_78.txt
```

Results, with 78 edges:

- `L_NDC` is largest, `-233.526`, for the division of `{1, 2, 3, 33, 34}` from the rest, ahead of
  the next division by `4.384`. It is the division drawn in Fig. 1(a).
- `L_DC` is largest, `-739.388`, for the division of `{1, …, 8, 10, …, 14, 17, 18, 20, 22}` from the
  rest, ahead of the next division by `0.044`. It is the division drawn in Fig. 1(b). The dashed
  line of the figure, the observed split, differs from it at vertex 10 alone; it is the second
  division, at `-739.432`.

The figure's graph has 78 edges, and its six isomorphisms with the network give the same groups.
With 77 edges, the maximum of `L_NDC` is the same division, ahead by `4.090`, and the two divisions
above tie for the maximum of `L_DC`, at `-728.423`.
