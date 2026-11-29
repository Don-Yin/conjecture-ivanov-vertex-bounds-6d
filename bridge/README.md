# Six-dimensional vertex counts stated for polytopes

| Class of primitive polytopes in real six-space | Greatest number of vertices | Example attaining it |
|---|---:|---|
| Not an affine image of a cube | 48 | 11 facets, 48 vertices |
| Exactly ten facets | 44 | 10 facets, 44 vertices |
| No further restriction | 64 | Six-dimensional cube; these are the only maximizers up to affine equivalence |

This Lake package imports two libraries. `Primitive6D`, under [`lean/`](../lean) in this repository, describes a polytope by a system of inequalities. `IvanovVertices`, from the [high-dimensional package](https://github.com/Don-Yin/conjecture-ivanov-vertex-counterexamples), describes it as a set. [`Transfer.lean`](IvanovSixBridge/Transfer.lean) proves that the *sets of attainable counts* agree in the two packages. A facet here is a geometric face of codimension one, not a row in an input file. [`Dictionary.lean`](IvanovSixBridge/Dictionary.lean) proves that the primitive systems in the six-dimensional package have no redundant rows and establishes the facet counts. Translating an interior point to the origin reconciles the two conventions without changing vertex or facet counts. The two maxima are restatements of the published sharp bounds, not new numerical records.

[`Scope.lean`](IvanovSixBridge/Scope.lean) gives the statements with supporting-hyperplane faces, the two examples attaining 44 and 48 (via `Transfer`), and a single statement saying that the cube bound holds in dimension six and fails in dimension twelve. [`Affine.lean`](IvanovSixBridge/Affine.lean) identifies all maximizers of 64. The normalized class asks that the origin lie in the interior; the translate versions do not impose that convention on the original set. No claim about the first failing dimension follows here.

## Reproduce

From this directory, with [elan](https://github.com/leanprover/elan), Git and Node on `PATH`:

```sh
lake exe cache get
LEAN_NUM_THREADS=1 lake build
lake env lean checks/statements.lean
lake env lean checks/all-axioms.lean
lake env leanchecker -v IvanovSixBridge Primitive6D IvanovVertices
node checks/facet-rank.mjs
```

The [Lake configuration](lakefile.toml) fetches both libraries from their public repositories by full Git commit, with `subDir = "lean"` for each: `Primitive6D` at [`d81a7cb`](https://github.com/Don-Yin/conjecture-ivanov-vertex-bounds-6d/tree/d81a7cbbe8f91bb255dac6e6a0f81eb3d3b4e8f7) and `IvanovVertices` at [`e747649`](https://github.com/Don-Yin/conjecture-ivanov-vertex-counterexamples/tree/e7476494d17c2d1a898c76ef738b80886309394b). Both pins are fixed to the public commits against which this package was verified, and [`lake-manifest.json`](lake-manifest.json) records the same hashes: a later commit of either repository is never picked up. The build compiles `Primitive6D` from that commit, not from `../lean`. At `d81a7cb` the Lean sources are those of v1.0.0 and of `lean/` here; the [Linux workflow](../.github/workflows/verify.yml) compares them file by file. [`checks/statements.lean`](checks/statements.lean) checks the precise target types; [`checks/all-axioms.lean`](checks/all-axioms.lean) audits the axioms of every declaration of the new library. The fifth command kernel-replays all three libraries. A [separate integer calculation](checks/facet-rank.mjs) enumerates all feasible intersections of six independent row hyperplanes for each example, checks the entire vertex set against the [certificate](../certificates) or the cube sign vectors, and verifies that each facet has affine dimension five. The example calculations do not establish a universal bound; the Lean theorems do. [Receipts of a local run](../docs/verification/bridge) · [Reproduction guide](../docs/reproduction.md).
