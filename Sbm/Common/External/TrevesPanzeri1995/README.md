# Treves and Panzeri (1995)

A. Treves and S. Panzeri, "The upward bias in measures of information derived from limited data
samples", *Neural Computation* 7, 399–407 (1995), <https://doi.org/10.1162/neco.1995.7.2.399>.

## The statement

The mutual information of the empirical distribution of `N` independent samples of a pair
`(x, y)` overestimates that of the distribution by `(X − 1)(Y − 1) / (2N) + O(1/N²)` nats, `X` and
`Y` being the numbers of values of `x` and `y`. Lean: `External.TrevesPanzeri1995.bias`, for a
distribution charging every pair of values, with the samples drawn independently (multinomial
counts).

The 1995 article was not readable here (publisher's paywall). The statement is checked against the
authors' restatement of it in S. Panzeri and A. Treves, "Analytical estimates of limited sampling
biases in different information measures", *Network: Computation in Neural Systems* 7, 87–107
(1996), Eqs. (5)–(7): for stimuli drawn at random (multinomial sampling) and every response bin of
nonzero probability for every stimulus, the first term of the bias is
`(S − 1)(R − 1) / (2N ln 2)` bits, that is `(S − 1)(R − 1) / (2N)` nats.

## How the papers use it

Peixoto (2012), Eq. (64): the first term of its log-likelihood (60) is `2E` times a mutual
information, so that its upward bias, with the `E` edges as the samples, is `(B − 1)²`.

## The argument

To be written with the proof (Stage 2).
