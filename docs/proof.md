# Vertex counts, formal statements and prior work

In this package a primitive body is a bounded intersection of halfspaces in real dimension six with nonempty interior; deleting any one row makes it unbounded. An affine cube is the invertible affine image of the unit cube. The theorem concerns [Ivanov's vertex conjecture](https://arxiv.org/html/2607.08944v1#Thmtheorem6) in dimension six only. It is not a theorem about illumination.

## Why the inequalities count facets

The [definition](../lean/Primitive6D/Challenge.lean) quantifies over real matrices and offsets; it does not assume an irredundant face list or a simple polytope. Boundedness of the original body rules out a nonzero direction $v$ with $Av\le 0$: starting at any feasible point, its entire ray would stay feasible. In contrast, deleting row $i$ **does** give such a direction for the remaining rows. [The recession proof](../lean/Primitive6D/Reduction.lean) normalizes an unbounded sequence and takes a limit on the unit sphere. Its limit satisfies $A_j v\le 0$ for $j\ne i$ and must have $A_i v>0$, or it would be a recession direction for the original body.

Starting in the interior and following this direction until row $i$ becomes tight leaves every other row strict. This is the content of [`rowFacetPoint`](../lean/Primitive6D/FacetRange.lean). Near that point, an open patch of the supporting hyperplane belongs to the body. Thus each row defines a distinct facet, rather than a duplicate or a constraint tight only at a vertex. Since v1.1.0 Lean proves the count itself: a primitive system with $m$ rows has exactly $m$ facets, where a facet is a maximal proper face of the set ([`encard_facets_body`](../bridge/IvanovSixBridge/Dictionary.lean)).

## The eleven-facet case is already implicit in the classical theory

[G. Blind and R. Blind (1980), Part II, §3, Satz 1, pp. 128 and 129](https://doi.org/10.1515/crll.1980.320.127) characterize the $2d-1$ facet case by a convex hull of two parallelotopes, of dimensions $d-1$ and at most $d-2$, subject to additional conditions. The vertices of the hull come from their two corner sets. For $d=6$, this gives at most $2^5+2^4=48$. A triangle times four segments has 11 facets and 48 vertices, so the eleven-facet case does not supply a historical priority claim for this work. The Lean proof does not use this classification.

Here is the count in the same coordinates as the ten-facet proof below. Five pairs of equal basis columns leave a single unpaired slack $t\ge0$. Over a base point the fibre is a product of five intervals with affine widths. Only corners over endpoints of the base interval can be extreme. There are at most two endpoints; at any endpoint other than $t=0$, some width must vanish, leaving at most $2^4=16$ corners. At most one endpoint, the origin, can have five positive widths. Hence the total is at most $2\cdot16+16=48$. More generally, [`intervalBaseBound`](../lean/Primitive6D/Eleven.lean) proves $2^{k+1}+2^k$ for $k+1$ widths over one nonnegative base coordinate, without any sign requirement on their slopes.

## Counting corners for ten facets

Normalize the Gale columns of the inequalities, that is, the images of the coordinate vectors in the quotient by the image of the facet matrix. Primitivity implies that deleting any one label preserves their hull. Thus every extreme column occurs at least twice. Choose four linearly independent doubled columns and use the other two slacks as planar coordinates $t,u$. In these coordinates the fibre is a product of four intervals whose widths are affine functions of $t,u$. This does not require the two extra columns to lie in the simplex on the four chosen ones.

Only a corner above a vertex of the base polygon can be extreme. At every such vertex select two independent active constraints. Two axes allow up to 16 corners, an axis and a zero width allow at most eight, and two zero widths allow at most four. Charge six to a selected axis, two to a selected width line, and an extra four to the intersection of both axes. Each line contains at most two extreme points; each of the two axes and four width lines can therefore be charged at most twice. The total is at most $2(2\cdot6+4\cdot2)+4=44$.

For the attaining example, take all six coordinates $t,u,x_1,\dots,x_4$ nonnegative and the four inequalities $it+u+x_i\le b_i$ with $b=(10,11,13,16)$ for $1\le i\le4$. The upper boundary in the $(t,u)$ plane is $u=\min_i(b_i-it)$; its minimizing line changes at $t=1,2,3$, and it reaches zero at $t=4$. The base points $(0,0),(0,10),(1,9),(2,7),(3,4),(4,0)$ give respectively 16, 8, 4, 4, 4 and 8 distinct corners, totalling 44. For both examples Lean checks a strictly feasible point $(1/8,\ldots,1/8)$, enclosure in $[0,16]^6$, and a signed coordinate ray escaping after each deletion. At each listed corner, Lean checks all inequalities in integer arithmetic. It then uses elimination to show that six independent tight equations pin the point over the reals. This gives a **lower** bound; the universal upper bound then proves equality, without assuming that the input list is exhaustive. [Witness rows and coordinates](../certificates/ten-sharp.json) · [Lean witness proof](../lean/Primitive6D/Witnesses.lean).

[G. Blind and R. Blind (1982), §2 and §15, pp. 267 to 280](https://doi.org/10.1007/BF01667382) count **34 combinatorial types** in this ten-facet case. That number is not a vertex bound. The incidence proof here does not enumerate their types or claim their classification cannot yield the bound by further computation.

## Completing the six-dimensional result

| Facets of a primitive noncube | Upper bound used here |
| --- | --- |
| 7 | 7 |
| 8 | 26 |
| 9 | 42 |
| 10 | 44, attained |
| 11 | 48, attained |

[FacetRange](../lean/Primitive6D/FacetRange.lean) proves $7\le m\le12$ for **all** primitives: boundedness excludes six or fewer rows, and the $m-6$ independent doubled columns occupy at least $2(m-6)$ of the $m$ labels. At twelve rows there are no unpaired slacks. The body is then affinely a product of six constant intervals; nonempty interior makes all six widths positive, so the body is an affine cube. The bounds 26 and 42 are sufficient and are not asserted to be sharp.

[ExactMaximum](../lean/Primitive6D/ExactMaximum.lean) counts exactly $2^6=64$ extreme points in every affine cube. Hence the 48-vertex witness really is a noncube. The restriction is necessary: `primitiveCubeAttains64` checks that the twelve inequalities $0\le x_i\le1$ give a primitive example with 64 vertices. The ten-facet maximum does **not** need a noncube hypothesis. Both conclusions are `IsGreatest` statements: each number occurs, and bounds every count in its stated class. The older eleven-facet classification alone does not settle the cases with fewer facets. This software supplies verifiable proofs, not a claim to have determined the values first.

### Verification

All 17 local Lean modules were replayed with Lean and Mathlib 4.33.1 before and after the eleven-facet proof was changed. The types and `#print axioms` reports of all 77 pre-existing explicitly named source declarations matched. For `exactSixMaximum`, `exactTenMaximum` and both attaining witnesses the report is `[propext, Classical.choice, Quot.sound]` in both versions. These are the standard principles of propositional extensionality, classical choice and quotient soundness; no classification theorem is assumed. A separate exact determinant check of the ten-row example found 104 nonsingular systems among its 210 six-row subsystems. Exactly 44 had feasible solutions, all distinct. This last check concerns the example only.

## The same maxima for polytopes as sets

Added in v1.1.0. The theorems above quantify over systems of inequalities and call the number of rows the number of facets. The package [`bridge/`](../bridge/README.md) restates them with the definitions of the [high-dimensional package](https://github.com/Don-Yin/conjecture-ivanov-vertex-counterexamples/blob/e7476494d17c2d1a898c76ef738b80886309394b/lean/IvanovVertices/FacetGeometry.lean): `IsPrimitivePolytope` is a property of a set, and `IsFacet` is a maximal proper face. Neither names a row.

| Primitive polytopes in real six-space | Greatest number of vertices |
| --- | --- |
| Not affine cubes | 48: [`sixNoncube_isGreatest`](../bridge/IvanovSixBridge/Transfer.lean) |
| Exactly ten facets | 44: [`sixTenFacets_isGreatest`](../bridge/IvanovSixBridge/Transfer.lean) |
| All | 64: [`six_isGreatest`](../bridge/IvanovSixBridge/Scope.lean). Exactly the affine cubes with the origin inside attain it: [`isPrimitivePolytope_sixtyFour_iff`](../bridge/IvanovSixBridge/Affine.lean) |

[`Dictionary.lean`](../bridge/IvanovSixBridge/Dictionary.lean) settles the three differences between the two descriptions. Deleting a row of a primitive system makes the body unbounded, so no row follows from the others, none repeats, and the rows correspond one to one to the facets (`irredundant_rows`, `rows_injective`, `encard_facets_body`). Moving an interior point to the origin changes the right-hand sides (`primitive_sub_iff`) and neither count (`recentre_spec`, `encard_extremePoints_translate`). One linear map and a list of functionals cut out the same set (`body_eq_cut`). The bodies of primitive systems are therefore exactly the translates of primitive polytopes (`exists_primitive_iff_translate`), and the sets of attainable vertex counts coincide (`noncubeCounts_eq`, `tenFacetCounts_eq`). Bound and attainment transfer together from `exactSixMaximum` and `exactTenMaximum`.

[`Scope.lean`](../bridge/IvanovSixBridge/Scope.lean) repeats both maxima with faces cut by supporting hyperplanes, as in Ivanov's paper, and shows that a primitive polytope with 48 vertices has exactly eleven facets. In one vocabulary it also states that the bound $2^d$ holds in dimension six and fails in dimension twelve; the failure is a theorem of the high-dimensional package. These are restatements of the bounds of v1.0.0, not new values. No claim about the first failing dimension follows.
