<p align="center"><img src="docs/figures/logo/banner.png" alt="" width="100%"></p>

# Ivanov’s vertex conjecture in 6d

A primitive six-dimensional polytope that is not an affine cube has at most **48 vertices**. With exactly ten facets, the maximum is **44**. Both bounds are attained.

![a filled corner and its hollow copy trace a new edge as the vertex count doubles from 3 to 48](docs/assets/fortyeightvertices.gif)

each copy doubles the vertices: the triangle grows into a prism, then into higher-dimensional shapes shown in projection.

Lean proves both maxima directly from halfspaces. The values can also be recovered from the [classical classifications and vertex counts](docs/proof.md); the contribution here is an independent proof with explicit examples.

Version 1.1.0 adds a [second Lean package](bridge/README.md) that states the same maxima for polytopes as sets. Facets are faces of codimension one, so the counts do not depend on which inequalities describe the polytope. With no restriction the maximum is 64, attained only by affine cubes. The bounds and the halfspace proof of [v1.0.0](https://doi.org/10.5281/zenodo.24627133) are unchanged.

```sh
(cd lean && lake exe cache get && LEAN_NUM_THREADS=1 lake build)
(cd bridge && lake exe cache get && LEAN_NUM_THREADS=1 lake build)
```

| Read more | |
| --- | --- |
| [Proof and earlier work](docs/proof.md) | Compare the facet cases and the classical classifications. |
| [Exact theorem statements](lean/Primitive6D/ExactMaximum.lean) | Inspect both attained maxima. |
| [Statements for polytopes as sets](bridge/IvanovSixBridge/Transfer.lean) | Read both maxima with facets counted on the set itself. |
| [Reproduce the witnesses](docs/reproduction.md) | Regenerate the coordinates and counting tables. |
| [Axiom report](docs/verification/axioms.log) | See the principles used by the Lean proofs. |
| [Licenses](LICENSE) | Don’s code: Apache-2.0; original text, GIF, witnesses and counting tables: CC-BY-4.0. [Third-party terms](docs/license-audit.md) are unchanged. |

**Cite v1.1.0:** [10.5281/zenodo.24640830](https://doi.org/10.5281/zenodo.24640830).

**Author:** Don. AI tools assisted with the search and preparation of the Lean verification.
