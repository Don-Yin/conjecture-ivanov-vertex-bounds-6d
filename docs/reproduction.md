# Check the sharp bounds and both attaining examples

The [Linux verification workflow](../.github/workflows/verify.yml) checks the v1.0.0 tag and the main-branch commit in separate fresh jobs. On the main branch it also rebuilds [`bridge/`](../bridge/README.md) from the files of that commit. [Run history](https://github.com/Don-Yin/conjecture-ivanov-vertex-bounds-6d/actions/workflows/verify.yml).

From the repository root, with `elan` on the path:

```sh
cd lean
lake exe cache get
LEAN_NUM_THREADS=1 lake build
lake env lean Primitive6D.lean
```

The lockfile and toolchain pin Lean and Mathlib to 4.33.1. The first setup downloads the pinned dependencies; no private cache or previous build of this project is required. [Local build receipt](verification/lean-build.log) · [Axiom report](verification/axioms.log).

`Primitive6D.exactSixMaximum` and `Primitive6D.exactTenMaximum` are `IsGreatest` statements: they include attainment. Their only printed axioms are `propext`, `Classical.choice` and `Quot.sound`, the standard principles of propositional extensionality, classical choice and quotient soundness. The source also contains an older conditional comparison with a 50-vertex bound. That comparison is not an input to the sharp results.

## Regenerate the finite data

With Python 3.10 or later, run the following from the repository root. The standard library is sufficient.

```sh
(
  set -e
  out=$(mktemp -d)
  python3 scripts/regenerate.py "$out"
  for f in ten-sharp.json sharp-example.json patterns.csv cyclic-bounds.csv; do
    cmp "$out/$f" "certificates/$f"
  done
)
```

The ten-facet file contains the inequalities and all 44 vertices, checked by solving each of the 210 six-row subsystems in rational arithmetic. The eleven-facet file contains the 48 vertices of an example. The two CSV tables contain auxiliary checks of 211 labelled patterns and cyclic-polytope comparisons. These files are not an exhaustive search over all polytopes and are not prerequisites for the Lean build. [Local byte comparisons](verification/regeneration.log).

## Check the statements for polytopes as sets

[`bridge/`](../bridge/README.md), added in v1.1.0, is a second Lake package. Lake fetches its two libraries from their public repositories. Both pins are fixed: [`bridge/lakefile.toml`](../bridge/lakefile.toml) requires each library by full commit hash and [`bridge/lake-manifest.json`](../bridge/lake-manifest.json) records the same hashes, so a later commit of either repository is never picked up. These are the public commits against which the bridge was verified.

| Library | Public repository | Fixed commit |
| --- | --- | --- |
| `Primitive6D` | [conjecture-ivanov-vertex-bounds-6d](https://github.com/Don-Yin/conjecture-ivanov-vertex-bounds-6d/tree/d81a7cbbe8f91bb255dac6e6a0f81eb3d3b4e8f7), `lean/` | `d81a7cbbe8f91bb255dac6e6a0f81eb3d3b4e8f7`. Its Lean sources are those of v1.0.0 and of `lean/` here. |
| `IvanovVertices` | [conjecture-ivanov-vertex-counterexamples](https://github.com/Don-Yin/conjecture-ivanov-vertex-counterexamples/tree/e7476494d17c2d1a898c76ef738b80886309394b), `lean/` | `e7476494d17c2d1a898c76ef738b80886309394b` |
| Mathlib | [mathlib4](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474) | `0df444a360eaa60ab8c11dca51a86af692955474`, tag `v4.33.1` |

The workflow stops if the manifest changes, if a package sits at another commit, or if the pinned `Primitive6D` sources differ from `lean/`. With Node 18 or later also on the path:

```sh
cd bridge
lake exe cache get
LEAN_NUM_THREADS=1 lake build
lake env lean checks/statements.lean
lake env lean checks/all-axioms.lean
lake env leanchecker -v IvanovSixBridge Primitive6D IvanovVertices
node checks/facet-rank.mjs
```

The build compiles 39 modules: 6 of the bridge, 17 of `Primitive6D` and 16 of `IvanovVertices` ([local build receipt](verification/bridge/lean-build.log)). [`statements.lean`](../bridge/checks/statements.lean) checks the two maxima against statements written without a row list and [prints their axioms](verification/bridge/statements.log). [`all-axioms.lean`](../bridge/checks/all-axioms.lean) examines every declaration of the bridge and fails unless each rests on the three standard principles alone; [its report](verification/bridge/all-axioms.log) counts 83 declarations. The [kernel replay](verification/bridge/kernel-replay.log) covers the same 39 modules.

The last command needs no Lean. In integer arithmetic it intersects every six rows of each of three examples, compares the complete vertex sets with [`certificates/`](../certificates) or with the sign vectors of the cube, and computes the affine rank of each row face. [Its output](verification/bridge/facet-rank.json) gives 10 facets and 44 vertices, 11 and 48, 12 and 64. This enumeration covers the three examples only; the bounds for all polytopes are the Lean theorems.

Build products, dependency checkouts, caches and profiler reports are omitted. Everything needed for the Lean and arithmetic checks above is present apart from the separately installed toolchains, Mathlib and, for the bridge, the two libraries fetched by commit. There are no external solver proof archives.
