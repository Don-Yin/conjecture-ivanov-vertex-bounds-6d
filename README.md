<p align="center"><img src="docs/figures/logo/banner.png" alt="" width="100%"></p>

# Sharp vertex bounds for six-dimensional primitive polytopes

A primitive six-dimensional polytope that is not an affine cube has at most **48 vertices**. With exactly ten facets, the maximum is **44**. Both bounds are attained.

![a filled corner and its hollow copy trace a new edge as the vertex count doubles from 3 to 48](docs/assets/fortyeightvertices.gif)

each copy doubles the vertices: the triangle grows into a prism, then into higher-dimensional shapes shown in projection.

Lean proves both maxima directly from halfspaces. The values can also be recovered from the [classical classifications and vertex counts](docs/proof.md); the contribution here is an independent proof with explicit examples.

```sh
(cd lean && lake exe cache get && LEAN_NUM_THREADS=1 lake build)
```

| Read more | |
| --- | --- |
| [Proof and earlier work](docs/proof.md) | Compare the facet cases and the classical classifications. |
| [Exact theorem statements](lean/Primitive6D/ExactMaximum.lean) | Inspect both attained maxima. |
| [Reproduce the witnesses](docs/reproduction.md) | Regenerate the coordinates and counting tables. |
| [Axiom report](docs/verification/axioms.log) | See the principles used by the Lean proofs. |
| [Licenses](LICENSE) | Don’s code: Apache-2.0; original text, GIF, witnesses and counting tables: CC-BY-4.0. [Third-party terms](docs/license-audit.md) are unchanged. |

**Author:** Don. AI tools assisted with the search and preparation of the Lean verification.
