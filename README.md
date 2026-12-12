# Spectral sets and common tiling complements in cyclic groups

Let $p<q<r$ be primes and $G=\mathbb Z/N\mathbb Z$. Two nonempty subsets $A,B$ of the same size $m$ form a spectral pair if $U^*U=I$ for the matrix

$$
U_{ab}=m^{-1/2}\exp(2\pi iab/N).
$$

Write $A\oplus T=G$ when addition $A\times T\to G$ is bijective.

**For each $B$ one can choose a single $T$ such that $A\oplus T=G$ for every $A$ with spectrum $B$** in each of these ranges.

| Group order | Size of the spectral set | Lean statement |
| --- | --- | --- |
| $N=(pqr)^2$ | Any $m>0$ | [Fuglede.common_unitary](compact/Fuglede/Main.lean) |
| $N=p^a q^b r^n$ for any $a,b,n\ge 1$ | $m=pqr$ | [Fuglede.all_powers_unitary](compact/Fuglede/AllPowers.lean) |

Both include $p=2$, require no prime spacing or (T1) hypothesis, and imply $m\mid N$. The second result has a fixed cardinality. The converse for the first family is checked separately using a known cyclic (T2) theorem.

## Reproduction

Use the [pinned Lean toolchain](lean-toolchain), Git and Python 3.10 or later. The initial setup fetches the pinned dependencies and their Mathlib cache.

```sh
sh prepare.sh
python3 verify_compact.py --all-kernels
```

The [shorter proof](compact/) is built in isolation. It contains a [one-digit reduction](compact/Fuglede/Main.lean), the [middle-prime argument](compact/Fuglede/MiddleUnique.lean), [subgroup restriction](compact/Restriction.lean) and an [example of size 30 modulo 4500](compact/CarryShort.lean). The [independent statement definitions](compact/Statement.lean) use only Mathlib.

The root project gives three arguments for the square-order result with a shared initial reduction. It includes a [large-prime extension](Fuglede/CofCommonTail.lean). Its earlier fixed-size result has a narrower exponent range.

```sh
sh verify.sh --replay
sh Routes/verify.sh
python3 verify.py --all-kernels
```

For the [optional converse](reverse/CyclicEquivalence.lean), run `python3 verify_equivalence.py --fetch --all-kernels`. It retrieves the pinned cyclic T2 sources and verifies their hashes. The forward proofs do not use them.

See [sources and acknowledgments](NOTICE.md).
