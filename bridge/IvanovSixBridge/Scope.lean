import IvanovSixBridge.Transfer
import IvanovSixBridge.Cube

/-! Checks of scope for the transferred theorems.

* For every primitive polytope in six-space the number of facets lies between seven and
  twelve; the number of vertices is bounded for each value; twelve facets, 64 vertices and
  being an affine cube are equivalent.
* The same two maxima hold with facets and vertices read as faces in the sense of Ivanov.
* The cube `[-1,1]^6` is a primitive polytope with twelve facets and 64 vertices. `Cube`
  proves this without `Primitive6D`. So the transferred class contains the cube, the
  hypothesis that excludes affine cubes cannot be dropped from the bound 48, and the
  transferred theorems recognise the cube as an affine cube.
* In one vocabulary, dimension six obeys the bound `2^d` that dimension twelve violates. -/
namespace IvanovSixBridge
open Set
open Primitive6D (E6 Vect body primitive isAffineCube)
open IvanovVertices.Staircase (Space cut Primitive IsPrimitivePolytope IsFacet
  IsHyperplaneFace)

/-! ### The facet table of dimension six -/

section Table
variable {P : Set (Space 6)}

/-- Every primitive polytope in six-space has between seven and twelve facets, and its
number of vertices is bounded for each value. With twelve facets it is an affine cube. -/
theorem facet_table (hP : IsPrimitivePolytope P) :
    ({F : Set (Space 6) | IsFacet P F}.encard = 7 ∧ (P.extremePoints ℝ).encard ≤ 7) ∨
    ({F : Set (Space 6) | IsFacet P F}.encard = 8 ∧ (P.extremePoints ℝ).encard ≤ 26) ∨
    ({F : Set (Space 6) | IsFacet P F}.encard = 9 ∧ (P.extremePoints ℝ).encard ≤ 42) ∨
    ({F : Set (Space 6) | IsFacet P F}.encard = 10 ∧ (P.extremePoints ℝ).encard ≤ 44) ∨
    ({F : Set (Space 6) | IsFacet P F}.encard = 11 ∧ (P.extremePoints ℝ).encard ≤ 48) ∨
    ({F : Set (Space 6) | IsFacet P F}.encard = 12 ∧ (P.extremePoints ℝ).encard = 64 ∧
      ∃ f : Space 6 ≃ᵃ[ℝ] Space 6, P = f '' Icc (0 : Space 6) 1) := by
  obtain ⟨m, A, b, hp, rfl, hm⟩ := exists_primitive_of_isPrimitivePolytope hP
  obtain ⟨lo, hi⟩ := Primitive6D.primitiveFacetRange hp
  interval_cases m
  · exact .inl ⟨by exact_mod_cast hm, Primitive6D.seven hp⟩
  · exact .inr (.inl ⟨by exact_mod_cast hm, Primitive6D.eight hp⟩)
  · exact .inr (.inr (.inl ⟨by exact_mod_cast hm, Primitive6D.nine hp⟩))
  · exact .inr (.inr (.inr (.inl ⟨by exact_mod_cast hm, Primitive6D.ten hp⟩)))
  · exact .inr (.inr (.inr (.inr (.inl ⟨by exact_mod_cast hm, Primitive6D.eleven _ _ hp⟩))))
  · have hc := Primitive6D.twelveCube hp
    exact .inr (.inr (.inr (.inr (.inr
      ⟨by exact_mod_cast hm, Primitive6D.affineCubeVertexCount hc, hc⟩))))

/-- The table in two lines: an affine cube with twelve facets and 64 vertices, or at most
eleven facets, at most 48 vertices, and not an affine cube. -/
theorem cube_or_small (hP : IsPrimitivePolytope P) :
    ({F : Set (Space 6) | IsFacet P F}.encard = 12 ∧ (P.extremePoints ℝ).encard = 64 ∧
      isAffineCube P) ∨
    ({F : Set (Space 6) | IsFacet P F}.encard ≤ 11 ∧ (P.extremePoints ℝ).encard ≤ 48 ∧
      ¬ isAffineCube P) := by
  have small {k v : ℕ∞} (hk : k ≤ 11) (hv : v ≤ 48)
      (h : {F : Set (Space 6) | IsFacet P F}.encard = k ∧ (P.extremePoints ℝ).encard ≤ v) :
      {F : Set (Space 6) | IsFacet P F}.encard ≤ 11 ∧ (P.extremePoints ℝ).encard ≤ 48 ∧
        ¬ isAffineCube P :=
    ⟨h.1.trans_le hk, h.2.trans hv, fun hc => absurd
      ((Primitive6D.affineCubeVertexCount hc).symm.trans_le (h.2.trans hv)) (by decide)⟩
  rcases facet_table hP with h | h | h | h | h | h
  · exact .inr (small (by decide) (by decide) h)
  · exact .inr (small (by decide) (by decide) h)
  · exact .inr (small (by decide) (by decide) h)
  · exact .inr (small (by decide) (by decide) h)
  · exact .inr (small (by decide) (by decide) h)
  · exact .inl h

/-- Ivanov's bound `2^6` holds for every primitive polytope in six-space. -/
theorem vertices_le_sixtyFour (hP : IsPrimitivePolytope P) :
    (P.extremePoints ℝ).encard ≤ 64 := by
  rcases cube_or_small hP with h | h
  · exact h.2.1.le
  · exact h.2.1.trans (by decide)

/-- A primitive polytope in six-space is an affine cube exactly when it has twelve facets. -/
theorem isAffineCube_iff_twelve_facets (hP : IsPrimitivePolytope P) :
    (∃ f : Space 6 ≃ᵃ[ℝ] Space 6, P = f '' Icc (0 : Space 6) 1) ↔
      {F : Set (Space 6) | IsFacet P F}.encard = 12 := by
  rcases cube_or_small hP with h | h
  · exact ⟨fun _ => h.1, fun _ => h.2.2⟩
  · exact ⟨fun hc => absurd hc h.2.2, fun hf => absurd (hf.symm.trans_le h.1) (by decide)⟩

/-- A primitive polytope in six-space is an affine cube exactly when it has 64 vertices:
the case of equality in Ivanov's bound. -/
theorem isAffineCube_iff_sixtyFour (hP : IsPrimitivePolytope P) :
    (∃ f : Space 6 ≃ᵃ[ℝ] Space 6, P = f '' Icc (0 : Space 6) 1) ↔
      (P.extremePoints ℝ).encard = 64 := by
  rcases cube_or_small hP with h | h
  · exact ⟨fun _ => h.2.1, fun _ => h.2.2⟩
  · exact ⟨fun hc => absurd hc h.2.2, fun hv => absurd (hv.symm.trans_le h.2.1) (by decide)⟩

/-- A primitive polytope in six-space with 48 vertices has exactly eleven facets: the maximum
over the noncubes is attained only there. -/
theorem facets_eq_eleven_of_fortyEight (hP : IsPrimitivePolytope P)
    (hv : (P.extremePoints ℝ).encard = 48) :
    {F : Set (Space 6) | IsFacet P F}.encard = 11 := by
  rcases facet_table hP with h | h | h | h | h | h
  · exact absurd (hv.symm.trans_le h.2) (by decide)
  · exact absurd (hv.symm.trans_le h.2) (by decide)
  · exact absurd (hv.symm.trans_le h.2) (by decide)
  · exact absurd (hv.symm.trans_le h.2) (by decide)
  · exact h.1
  · exact absurd (hv.symm.trans h.2.1) (by decide)

/-- Attainment of 48 with the number of facets named. -/
theorem exists_fortyEight : ∃ P : Set (Space 6), IsPrimitivePolytope P ∧
    (¬ ∃ f : Space 6 ≃ᵃ[ℝ] Space 6, P = f '' Icc (0 : Space 6) 1) ∧
    {F : Set (Space 6) | IsFacet P F}.encard = 11 ∧ (P.extremePoints ℝ).encard = 48 := by
  obtain ⟨P, hP, hn, hv⟩ := sixNoncube_isGreatest.1
  exact ⟨P, hP, hn, facets_eq_eleven_of_fortyEight hP hv, hv⟩

end Table

/-! ### The same maxima in the words of Ivanov's paper -/

section Faces
variable {P : Set (Space 6)}

/-- A primitive polytope in six-space has more than one point: it contains a neighbourhood
of the origin. -/
theorem nontrivial_of_isPrimitivePolytope (hP : IsPrimitivePolytope P) : P.Nontrivial :=
  (infinite_of_mem_nhds (0 : Space 6)
    (mem_interior_iff_mem_nhds.mp hP.zero_mem_interior)).nontrivial

/-- The vertices in the sense of Ivanov, the points that are the whole intersection of the
polytope with a supporting hyperplane, are the extreme points. -/
theorem hyperplaneVertices_eq (hP : IsPrimitivePolytope P) :
    {x : Space 6 | IsHyperplaneFace P {x}} = P.extremePoints ℝ := by
  have hn := nontrivial_of_isPrimitivePolytope hP
  obtain ⟨ι, _, a, b, rfl⟩ := hP.polyhedral
  exact IvanovVertices.Staircase.setOf_isHyperplaneFace_singleton hn

/-- The facets are the faces in the sense of Ivanov that have dimension five. -/
theorem facets_eq_faces (hP : IsPrimitivePolytope P) :
    {F : Set (Space 6) | IsFacet P F} =
      {F | IsHyperplaneFace P F ∧ Module.finrank ℝ (vectorSpan ℝ F) = 5} :=
  Set.ext fun _ => hP.facet_iff_face.trans (and_congr_right fun _ => by omega)

/-- **48, in Ivanov's words.** Vertices are the faces that are single points. -/
theorem sixNoncube_isGreatest_faces : IsGreatest
    {n : ℕ∞ | ∃ P : Set (Space 6), IsPrimitivePolytope P ∧
      (¬ ∃ f : Space 6 ≃ᵃ[ℝ] Space 6, P = f '' Icc (0 : Space 6) 1) ∧
      {x : Space 6 | IsHyperplaneFace P {x}}.encard = n} 48 := by
  refine ⟨?_, ?_⟩
  · obtain ⟨P, hP, hn, hv⟩ := sixNoncube_isGreatest.1
    exact ⟨P, hP, hn, by rw [hyperplaneVertices_eq hP]; exact hv⟩
  · rintro n ⟨P, hP, hn, rfl⟩
    rw [hyperplaneVertices_eq hP]
    exact sixNoncube_isGreatest.2 ⟨P, hP, hn, rfl⟩

/-- **44, in Ivanov's words.** Facets are the faces of dimension five, vertices the faces
that are single points. -/
theorem sixTenFacets_isGreatest_faces : IsGreatest
    {n : ℕ∞ | ∃ P : Set (Space 6), IsPrimitivePolytope P ∧
      {F : Set (Space 6) | IsHyperplaneFace P F ∧
        Module.finrank ℝ (vectorSpan ℝ F) = 5}.encard = 10 ∧
      {x : Space 6 | IsHyperplaneFace P {x}}.encard = n} 44 := by
  refine ⟨?_, ?_⟩
  · obtain ⟨P, hP, hf, hv⟩ := sixTenFacets_isGreatest.1
    exact ⟨P, hP, by rw [← facets_eq_faces hP]; exact hf,
      by rw [hyperplaneVertices_eq hP]; exact hv⟩
  · rintro n ⟨P, hP, hf, rfl⟩
    rw [hyperplaneVertices_eq hP]
    exact sixTenFacets_isGreatest.2 ⟨P, hP, by rw [facets_eq_faces hP]; exact hf, rfl⟩

/-- The extremal noncube as a polytope: a primitive polytope in six-space, not an affine
cube, with exactly eleven facets, that is the convex hull of 48 points, its vertices in the
sense of Ivanov. -/
theorem fortyEight_dictionary : ∃ P : Set (Space 6), IsPrimitivePolytope P ∧
    (¬ ∃ f : Space 6 ≃ᵃ[ℝ] Space 6, P = f '' Icc (0 : Space 6) 1) ∧
    {F : Set (Space 6) | IsFacet P F}.encard = 11 ∧
    ∃ V : Finset (Space 6), V.card = 48 ∧ convexHull ℝ (V : Set (Space 6)) = P ∧
      (V : Set (Space 6)) = {x | IsHyperplaneFace P {x}} := by
  obtain ⟨P, hP, hn, hf, hv⟩ := exists_fortyEight
  obtain ⟨V, hc, hV, hull⟩ := hP.exists_hull (N := 48) (by exact_mod_cast hv)
  exact ⟨P, hP, hn, hf, V, hc, hull, hV.trans (hyperplaneVertices_eq hP).symm⟩

/-- The extremal polytope with ten facets: a primitive polytope in six-space with exactly
ten facets that is the convex hull of 44 points, its vertices in the sense of Ivanov. -/
theorem fortyFour_dictionary : ∃ P : Set (Space 6), IsPrimitivePolytope P ∧
    {F : Set (Space 6) | IsFacet P F}.encard = 10 ∧
    ∃ V : Finset (Space 6), V.card = 44 ∧ convexHull ℝ (V : Set (Space 6)) = P ∧
      (V : Set (Space 6)) = {x | IsHyperplaneFace P {x}} := by
  obtain ⟨P, hP, hf, hv⟩ := sixTenFacets_isGreatest.1
  obtain ⟨V, hc, hV, hull⟩ := hP.exists_hull (N := 44) (by exact_mod_cast hv)
  exact ⟨P, hP, hf, V, hc, hull, hV.trans (hyperplaneVertices_eq hP).symm⟩

end Faces

/-! ### The cube -/

section Cube

/-- The transferred theorems recognise the cube `[-1,1]^6` of `Cube`: twelve facets force an
affine cube. This uses `twelveCube` of `Primitive6D` through the dictionary. -/
theorem cube_isAffineCube :
    ∃ f : Space 6 ≃ᵃ[ℝ] Space 6, Icc (-1 : Space 6) 1 = f '' Icc (0 : Space 6) 1 :=
  (isAffineCube_iff_twelve_facets cube_isPrimitivePolytope).mpr cube_facets

/-- So the cube is excluded from the theorem with 48 by the noncube hypothesis alone, and
from the theorem with 44 by its number of facets alone. -/
theorem cube_excluded :
    (¬ ¬ ∃ f : Space 6 ≃ᵃ[ℝ] Space 6, Icc (-1 : Space 6) 1 = f '' Icc (0 : Space 6) 1) ∧
      {F : Set (Space 6) | IsFacet (Icc (-1 : Space 6) 1) F}.encard ≠ 10 :=
  ⟨not_not_intro cube_isAffineCube, by rw [cube_facets]; decide⟩

/-- **The noncube hypothesis is needed.** Without it the bound 48 is false for primitive
polytopes: the cube has 64 vertices. -/
theorem not_forall_le_fortyEight : ¬ ∀ P : Set (Space 6), IsPrimitivePolytope P →
    (P.extremePoints ℝ).encard ≤ 48 := fun H =>
  absurd (cube_vertices ▸ H _ cube_isPrimitivePolytope) (by decide)

/-- The cube of `Primitive6D`, its twelve signed coordinate halfspaces, passes through the
dictionary as it should: a primitive polytope, an affine cube, twelve facets, 64 vertices. -/
theorem cube_in_scope : ∃ P : Set (Space 6), IsPrimitivePolytope P ∧
    (∃ f : Space 6 ≃ᵃ[ℝ] Space 6, P = f '' Icc (0 : Space 6) 1) ∧
    {F : Set (Space 6) | IsFacet P F}.encard = 12 ∧ (P.extremePoints ℝ).encard = 64 := by
  obtain ⟨A, b, hp, hc, hv⟩ := Primitive6D.primitiveCubeAttains64
  obtain ⟨c, hcI⟩ := hp.1
  obtain ⟨hP, hf⟩ := recentre_spec hp hcI
  exact ⟨_, hP, (isAffineCube_translate _ c).mpr hc, by exact_mod_cast hf,
    (encard_extremePoints_translate _ c).trans hv⟩

/-- The largest number of vertices of a primitive polytope in six-space is 64. -/
theorem six_isGreatest : IsGreatest
    {n : ℕ∞ | ∃ P : Set (Space 6), IsPrimitivePolytope P ∧ (P.extremePoints ℝ).encard = n} 64 :=
  ⟨⟨_, cube_isPrimitivePolytope, cube_vertices⟩,
    fun _ ⟨_, hP, hv⟩ => hv ▸ vertices_le_sixtyFour hP⟩

/-- **One vocabulary, two dimensions.** Primitive polytopes obey the bound `2^d` in dimension
six and violate it in dimension twelve. The first half is `Primitive6D` through the
dictionary, the second is `twelve_intrinsic` of `IvanovVertices`. -/
theorem six_holds_twelve_fails :
    (∀ P : Set (Space 6), IsPrimitivePolytope P → (P.extremePoints ℝ).encard ≤ (2 : ℕ∞) ^ 6) ∧
    ¬ ∀ P : Set (Space 12), IsPrimitivePolytope P → (P.extremePoints ℝ).encard ≤ (2 : ℕ∞) ^ 12 := by
  refine ⟨fun P hP => (vertices_le_sixtyFour hP).trans (by decide), fun H => ?_⟩
  obtain ⟨P, hP, -, hv⟩ := IvanovVertices.Staircase.twelve_intrinsic
  exact absurd (hv ▸ H P hP) (by decide)

end Cube

end IvanovSixBridge
