# Spectral sets in cyclic groups of order $(pqr)^2$

Lean 4 proofs for distinct primes $p<q<r$. Write $G=\mathbb Z/N\mathbb Z$. A nonempty pair $A,B\subseteq G$ of size $m$ is a spectral pair if the matrix

$$
U_{ab}=m^{-1/2}\exp(2\pi iab/N)
$$

satisfies $U^*U=I$. Write $A\oplus T=G$ if addition $A\times T\to G$ is bijective.

**Main result.** For $N=(pqr)^2$, every spectral set tiles. In fact, for each $B$ there is a single $T$ such that $A\oplus T=G$ for **every** $A$ with spectrum $B$. This includes $p=2$. There is no size restriction and no assumption of the Coven–Meyerowitz condition (T1). In particular, $m\mid N$ follows.

**Further result.** For $N=p^a q^b r^n$ with $a,b,n\ge 1$ and $p^a<pq$, the same common-complement conclusion holds at size $m=pqr$. This extension concerns only that cardinality.

| Entry point | Contents |
| --- | --- |
| [Complete](Fuglede/Complete.lean) | Direct matrix formulation, tiling and divisibility |
| [Common complements](Fuglede/CofCommon.lean) | `Cofactor.Shared.common_unitary` |
| [Prime powers](Routes/ByPowers.lean) | Fixed-size extension with the quantifiers written out |
| [Proof routes](Routes/) | Three proofs sharing the initial reduction, with distinct final arguments |
| [Optional converse](reverse/CyclicEquivalence.lean) | Equivalence at $(pqr)^2$ using the known tiling-to-spectral direction |

## Reproduction

Use the [pinned Lean toolchain](lean-toolchain), Git and Python 3.10 or later. The first run needs network access for the pinned dependencies.

```sh
sh prepare.sh
sh verify.sh --replay
sh Routes/verify.sh
```

For an isolated rebuild of the local modules, statement tests, axiom checks and export replay, run `python3 verify.py --all-kernels`. The [type specification](review/ReviewSpec.lean) imports only Mathlib. To check the optional converse, run `python3 verify_equivalence.py --fetch --all-kernels`. This retrieves and checks the pinned external cyclic T2 sources. The forward result does not need them.

See [sources and acknowledgments](NOTICE.md) for related work, dependencies and the scope of the claims.
