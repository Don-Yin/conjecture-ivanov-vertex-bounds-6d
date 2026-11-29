import IvanovSixBridge.Dictionary
import IvanovSixBridge.Transfer
import IvanovSixBridge.Cube
import IvanovSixBridge.Scope
import IvanovSixBridge.Affine

/-! Root of the consumer. It imports both public libraries, `Primitive6D` and
`IvanovVertices`, through `Dictionary`, adds no declaration, and reports what each result
rests on. -/
namespace IvanovSixBridge

-- The two sharp results, for primitive polytopes as sets.
#print axioms sixNoncube_isGreatest
#print axioms sixTenFacets_isGreatest
-- The same in the words of Ivanov's paper, and for polytopes placed anywhere.
#print axioms sixNoncube_isGreatest_faces
#print axioms sixTenFacets_isGreatest_faces
#print axioms sixNoncube_isGreatest_translates
#print axioms sixTenFacets_isGreatest_translates
-- The dictionary: the origin, rows against one map, rows against facets.
#print axioms primitive_sub_iff
#print axioms isPrimitivePolytope_recentre
#print axioms primitive_iff_exists
#print axioms Primitive_rows_iff
#print axioms irredundant_rows
#print axioms rows_injective
#print axioms encard_facets_body
#print axioms primitive_of_Primitive
#print axioms exists_primitive_of_isPrimitivePolytope
#print axioms recentre_spec
#print axioms exists_primitive_of_translate
#print axioms exists_primitive_iff_translate
#print axioms exists_primitive_iff
#print axioms noncubeCounts_eq
#print axioms tenFacetCounts_eq
-- The two published witnesses, read as sets.
#print axioms tenWitness_intrinsic
#print axioms elevenWitness_intrinsic
#print axioms fortyEight_dictionary
#print axioms fortyFour_dictionary
-- Scope: the facet table.
#print axioms facet_table
#print axioms cube_or_small
#print axioms vertices_le_sixtyFour
#print axioms isAffineCube_iff_twelve_facets
#print axioms isAffineCube_iff_sixtyFour
#print axioms facets_eq_eleven_of_fortyEight
#print axioms exists_fortyEight
-- Scope: the cube, first without `Primitive6D`, then through the dictionary.
#print axioms cubeRows_primitive
#print axioms cube_isPrimitivePolytope
#print axioms cube_facets
#print axioms cube_vertices
#print axioms cube_isAffineCube
#print axioms cube_excluded
#print axioms not_forall_le_fortyEight
#print axioms cube_in_scope
#print axioms six_isGreatest
#print axioms six_holds_twelve_fails
-- Affine equivalences and all affine cubes.
#print axioms primitive_comp_affine_iff
#print axioms isPrimitivePolytope_preimage_affineEquiv
#print axioms isPrimitivePolytope_of_isAffineCube
#print axioms isPrimitivePolytope_sixtyFour_iff
#print axioms isPrimitivePolytope_twelve_iff
#print axioms fortyEight_or_cube

end IvanovSixBridge
