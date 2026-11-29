# Check the sharp bounds and both attaining examples

The [Linux verification workflow](../.github/workflows/verify.yml) checks the v1.0.0 tag and the main-branch commit in separate fresh jobs. [Run history](https://github.com/Don-Yin/conjecture-ivanov-vertex-bounds-6d/actions/workflows/verify.yml).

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

Build products, dependency checkouts, caches and profiler reports are omitted. Everything needed for the Lean and arithmetic checks above is present apart from the separately installed toolchains and Mathlib. There are no external solver proof archives.
