/* The maxima of the objectives of Karrer, Newman 2011, L_DC (Eq. (23)) and L_NDC (Eq. (6)),
   over all divisions of a graph on 34 vertices into two groups, vertex 1 in group 0: the largest
   and the second largest value of each, and the group of the maximum that does not contain
   vertex 1. Usage: karate_two_groups EDGE_FILE (one edge "u v" per line, vertices 1..34).
   Build: cc -O2 -fopenmp karate_two_groups.c -lm -o karate_two_groups */
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <omp.h>
#define N 34
static uint64_t adj[N]; static int deg[N], E;
static double XL[400];
int main(int argc, char **argv) {
  FILE *f = fopen(argv[1], "r"); int u, v;
  while (fscanf(f, "%d %d", &u, &v) == 2) { u--; v--; adj[u] |= 1ULL << v; adj[v] |= 1ULL << u; deg[u]++; deg[v]++; E++; }
  for (int x = 0; x < 400; x++) XL[x] = x > 0 ? x * log((double)x) : 0.0;
  const uint64_t total = 1ULL << 33; /* masks over vertices 2..34 (bits 1..33) */
  double b1[2] = {-INFINITY, -INFINITY}, b2[2] = {-INFINITY, -INFINITY}; uint64_t a1[2] = {0, 0};
  #pragma omp parallel
  {
    double t1[2] = {-INFINITY, -INFINITY}, t2[2] = {-INFINITY, -INFINITY}; uint64_t ta[2] = {0, 0};
    #pragma omp for schedule(dynamic, 1 << 16)
    for (uint64_t x = 1; x < total; x++) {
      uint64_t S = x << 1; /* group 1, never contains vertex 1 (bit 0) */
      int k1 = 0, twoe1 = 0, n1 = __builtin_popcountll(S);
      for (uint64_t s = S; s; s &= s - 1) { int w = __builtin_ctzll(s); k1 += deg[w]; twoe1 += __builtin_popcountll(adj[w] & S); }
      int k0 = 2 * E - k1, n0 = N - n1, cut = k1 - twoe1, twoe0 = k0 - cut;
      double sxl = XL[twoe0] + XL[twoe1] + 2 * XL[cut];
      double L[2];
      L[0] = sxl - 2 * (XL[k0] + XL[k1]);
      L[1] = sxl - 2 * (k0 * log((double)n0) + k1 * log((double)n1));
      for (int o = 0; o < 2; o++) {
        if (L[o] > t1[o]) { t2[o] = t1[o]; t1[o] = L[o]; ta[o] = S; } else if (L[o] > t2[o]) t2[o] = L[o];
      }
    }
    #pragma omp critical
    for (int o = 0; o < 2; o++) {
      double c[4] = {b1[o], b2[o], t1[o], t2[o]};
      if (t1[o] > b1[o]) a1[o] = ta[o];
      for (int i = 0; i < 4; i++) for (int j = i + 1; j < 4; j++) if (c[j] > c[i]) { double z = c[i]; c[i] = c[j]; c[j] = z; }
      b1[o] = c[0]; b2[o] = c[1];
    }
  }
  const char *nm[2] = {"L_DC", "L_NDC"};
  printf("E=%d\n", E);
  for (int o = 0; o < 2; o++) {
    printf("%s max=%.6f second=%.6f margin=%.6f group1=", nm[o], b1[o], b2[o], b1[o] - b2[o]);
    for (int w = 0; w < N; w++) if (a1[o] >> w & 1) printf("%d ", w + 1);
    printf("\n");
  }
  return 0;
}
