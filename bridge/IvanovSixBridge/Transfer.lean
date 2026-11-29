import IvanovSixBridge.Dictionary

/-! The two sharp six-dimensional theorems of `Primitive6D`, restated for primitive polytopes
as sets, in the vocabulary of `IvanovVertices`: `IsPrimitivePolytope`, `IsFacet`, and
vertices as extreme points. (`Scope` restates them with faces in the sense of Ivanov.)

Both are obtained from the published `IsGreatest` statements `exactSixMaximum` and
`exactTenMaximum` themselves. The set of attainable vertex counts is shown to be the same
set in the two vocabularies (`noncubeCounts_eq`, `tenFacetCounts_eq`), so bound and
attainment transfer together. The bodies of the `primitive` systems are exactly the
translates of the primitive polytopes (`exists_primitive_iff_translate`), and the number of
rows is the number of facets (`exists_primitive_iff`). -/
namespace IvanovSixBridge
open Set
open Primitive6D (E6 Vect body primitive isAffineCube)
open IvanovVertices.Staircase (Space cut Primitive IsPrimitivePolytope IsFacet
  IsHyperplaneFace)

/-! ### What a translation preserves -/

section Invariants

/-- The translation `x ↦ x + c` of six-space. -/
def shift (c : E6) : E6 ≃ᵃ[ℝ] E6 := AffineEquiv.constVAdd ℝ E6 c

theorem shift_apply (c x : E6) : shift c x = x + c := add_comm c x

/-- A translate has as many extreme points. -/
theorem encard_extremePoints_translate (P : Set E6) (c : E6) :
    ({x : E6 | x + c ∈ P}.extremePoints ℝ).encard = (P.extremePoints ℝ).encard :=
  Primitive6D.vertexCount_congr (shift c) fun x => by rw [shift_apply]; exact Iff.rfl

/-- Affine equivalences carry affine cubes to affine cubes, in both directions. -/
theorem isAffineCube_congr {P Q : Set E6} (g : E6 ≃ᵃ[ℝ] E6) (h : ∀ x, x ∈ P ↔ g x ∈ Q) :
    isAffineCube P ↔ isAffineCube Q := by
  have hQ : Q = g '' P := by
    ext y
    obtain ⟨x, rfl⟩ := g.surjective y
    rw [g.injective.mem_set_image]
    exact (h x).symm
  have hP : P = g.symm '' Q := by
    rw [hQ, image_image]
    simp
  constructor
  · rintro ⟨f, hf⟩
    exact ⟨f.trans g, by rw [hQ, hf, image_image]; rfl⟩
  · rintro ⟨f, hf⟩
    exact ⟨f.trans g.symm, by rw [hP, hf, image_image]; rfl⟩

/-- A translate of a set is an affine cube exactly when the set is. -/
theorem isAffineCube_translate (P : Set E6) (c : E6) :
    isAffineCube {x : E6 | x + c ∈ P} ↔ isAffineCube P :=
  isAffineCube_congr (shift c) fun x => by rw [shift_apply]; exact Iff.rfl

/-- The affine cubes of `Primitive6D` are those of the noncube statements of
`IvanovVertices`, word for word. -/
theorem isAffineCube_iff {P : Set (Space 6)} :
    isAffineCube P ↔ ∃ f : Space 6 ≃ᵃ[ℝ] Space 6, P = f '' Icc (0 : Space 6) 1 := Iff.rfl

end Invariants

/-! ### From a system of rows to a polytope, and back -/

section Classes
variable {m : ℕ}

/-- From `Primitive6D` to `IvanovVertices`. Move an interior point of the body of a
`primitive` system to the origin. The result is a primitive polytope with as many facets as
the system has rows. -/
theorem recentre_spec {A : E6 →ₗ[ℝ] Vect m} {b : Vect m} (h : primitive A b) {c : E6}
    (hc : c ∈ interior (body A b)) :
    IsPrimitivePolytope {x : Space 6 | x + c ∈ body A b} ∧
      {F : Set (Space 6) | IsFacet {x : Space 6 | x + c ∈ body A b} F}.encard = m := by
  have e : cut (rows A) (fun i => b i - A c i) = {x : Space 6 | x + c ∈ body A b} :=
    cut_sub (rows A) b c
  have h' := primitive_recentre h hc
  have hf := h'.encard_facets
  rw [Fintype.card_fin] at hf
  exact e ▸ ⟨h'.isPrimitivePolytope, hf⟩

/-- From `IvanovVertices` to `Primitive6D`, for a translate. A set one of whose translates is
a primitive polytope is the body of a `primitive` system: the system of the translate, with
its right-hand sides moved back. -/
theorem exists_primitive_of_translate {P : Set (Space 6)} {c : Space 6}
    (hP : IsPrimitivePolytope {x | x + c ∈ P}) :
    ∃ (m : ℕ) (A : E6 →ₗ[ℝ] Vect m) (b : Vect m), primitive A b ∧ body A b = P := by
  obtain ⟨m, A, b', h', hb', -⟩ := exists_primitive_of_isPrimitivePolytope hP
  have h00 : (0 : Space 6) ∈ interior (body A b') := by
    rw [hb']
    exact hP.zero_mem_interior
  have h0 : Primitive (rows A) b' := ⟨h00, h'.2.1, h'.2.2⟩
  refine ⟨m, A, fun i => b' i + A c i, primitive_iff_exists.mpr ⟨c, by simpa using h0⟩, ?_⟩
  ext x
  have hx : x - c ∈ body A b' ↔ x ∈ P := by
    rw [hb']
    exact iff_of_eq (congrArg (· ∈ P) (sub_add_cancel x c))
  rw [← hx]
  exact forall_congr' fun i => by simp

/-- **The two classes agree.** The bodies of the `primitive` systems are exactly the
translates of the primitive polytopes. -/
theorem exists_primitive_iff_translate {P : Set (Space 6)} :
    (∃ (m : ℕ) (A : E6 →ₗ[ℝ] Vect m) (b : Vect m), primitive A b ∧ body A b = P) ↔
      ∃ c : Space 6, IsPrimitivePolytope {x | x + c ∈ P} :=
  ⟨fun ⟨_, _, _, h, e⟩ => h.1.elim fun c hc => ⟨c, e ▸ (recentre_spec h hc).1⟩,
    fun ⟨_, hP⟩ => exists_primitive_of_translate hP⟩

/-- The same with the count: a set is the body of a `primitive` system with `m` rows exactly
when it is a translate of a primitive polytope and has `m` facets. -/
theorem exists_primitive_iff {P : Set (Space 6)} :
    (∃ (A : E6 →ₗ[ℝ] Vect m) (b : Vect m), primitive A b ∧ body A b = P) ↔
      (∃ c : Space 6, IsPrimitivePolytope {x | x + c ∈ P}) ∧
        {F : Set (Space 6) | IsFacet P F}.encard = m := by
  constructor
  · rintro ⟨A, b, h, rfl⟩
    obtain ⟨c, hc⟩ := h.1
    exact ⟨⟨c, (recentre_spec h hc).1⟩, encard_facets_body h⟩
  · rintro ⟨⟨c, hP⟩, hm⟩
    obtain ⟨m', A, b, hp, rfl⟩ := exists_primitive_of_translate hP
    obtain rfl : m' = m := by
      rw [encard_facets_body hp] at hm
      exact_mod_cast hm
    exact ⟨A, b, hp, rfl⟩

end Classes

/-! ### The attainable vertex counts are the same sets -/

section Counts

/-- The vertex counts of primitive polytopes in six-space that are not affine cubes are the
vertex counts of the `primitive` systems whose body is not an affine cube. -/
theorem noncubeCounts_eq :
    {n : ℕ∞ | ∃ P : Set (Space 6), IsPrimitivePolytope P ∧
      (¬ ∃ f : Space 6 ≃ᵃ[ℝ] Space 6, P = f '' Icc (0 : Space 6) 1) ∧
      (P.extremePoints ℝ).encard = n} =
    {n : ℕ∞ | ∃ m, ∃ A : E6 →ₗ[ℝ] Vect m, ∃ b, primitive A b ∧ ¬ isAffineCube (body A b) ∧
      ((body A b).extremePoints ℝ).encard = n} := by
  ext n
  constructor
  · rintro ⟨P, hP, hn, hv⟩
    obtain ⟨m, A, b, hp, rfl, -⟩ := exists_primitive_of_isPrimitivePolytope hP
    exact ⟨m, A, b, hp, hn, hv⟩
  · rintro ⟨m, A, b, hp, hn, hv⟩
    obtain ⟨c, hc⟩ := hp.1
    exact ⟨_, (recentre_spec hp hc).1, fun hcube => hn ((isAffineCube_translate _ c).mp hcube),
      (encard_extremePoints_translate _ c).trans hv⟩

/-- The vertex counts of primitive polytopes in six-space with exactly ten facets are the
vertex counts of the `primitive` systems with ten rows. -/
theorem tenFacetCounts_eq :
    {n : ℕ∞ | ∃ P : Set (Space 6), IsPrimitivePolytope P ∧
      {F : Set (Space 6) | IsFacet P F}.encard = 10 ∧ (P.extremePoints ℝ).encard = n} =
    {n : ℕ∞ | ∃ A : E6 →ₗ[ℝ] Vect 10, ∃ b, primitive A b ∧
      ((body A b).extremePoints ℝ).encard = n} := by
  ext n
  constructor
  · rintro ⟨P, hP, hf, hv⟩
    obtain ⟨m, A, b, hp, rfl, hm⟩ := exists_primitive_of_isPrimitivePolytope hP
    obtain rfl : m = 10 := by
      rw [hf] at hm
      exact_mod_cast hm.symm
    exact ⟨A, b, hp, hv⟩
  · rintro ⟨A, b, hp, hv⟩
    obtain ⟨c, hc⟩ := hp.1
    obtain ⟨hP, hf⟩ := recentre_spec hp hc
    exact ⟨_, hP, by exact_mod_cast hf, (encard_extremePoints_translate _ c).trans hv⟩

end Counts

/-! ### The two sharp theorems -/

section Sharp

/-- **48.** Among the primitive polytopes in real six-space that are not affine cubes, the
largest number of vertices is 48, and some such polytope has 48. No list of inequalities
appears in the statement. -/
theorem sixNoncube_isGreatest : IsGreatest
    {n : ℕ∞ | ∃ P : Set (Space 6), IsPrimitivePolytope P ∧
      (¬ ∃ f : Space 6 ≃ᵃ[ℝ] Space 6, P = f '' Icc (0 : Space 6) 1) ∧
      (P.extremePoints ℝ).encard = n} 48 := by
  rw [noncubeCounts_eq]
  exact Primitive6D.exactSixMaximum

/-- **44.** Among the primitive polytopes in real six-space with exactly ten facets, the
largest number of vertices is 44, and some such polytope has 44. Facets are counted by
`IsFacet`, which mentions no inequality. -/
theorem sixTenFacets_isGreatest : IsGreatest
    {n : ℕ∞ | ∃ P : Set (Space 6), IsPrimitivePolytope P ∧
      {F : Set (Space 6) | IsFacet P F}.encard = 10 ∧ (P.extremePoints ℝ).encard = n} 44 := by
  rw [tenFacetCounts_eq]
  exact Primitive6D.exactTenMaximum

/-- **48, wherever the polytope sits.** The same maximum over all translates of primitive
polytopes. This class is exactly that of `exactSixMaximum`, by
`exists_primitive_iff_translate`: the origin normalisation costs nothing. -/
theorem sixNoncube_isGreatest_translates : IsGreatest
    {n : ℕ∞ | ∃ P : Set (Space 6), (∃ c : Space 6, IsPrimitivePolytope {x | x + c ∈ P}) ∧
      (¬ ∃ f : Space 6 ≃ᵃ[ℝ] Space 6, P = f '' Icc (0 : Space 6) 1) ∧
      (P.extremePoints ℝ).encard = n} 48 := by
  refine ⟨?_, ?_⟩
  · obtain ⟨m, A, b, hp, hn, hv⟩ := Primitive6D.exactSixMaximum.1
    exact ⟨_, exists_primitive_iff_translate.mp ⟨m, A, b, hp, rfl⟩, hn, hv⟩
  · rintro n ⟨P, hP, hn, rfl⟩
    obtain ⟨m, A, b, hp, rfl⟩ := exists_primitive_iff_translate.mpr hP
    exact Primitive6D.exactSixMaximum.2 ⟨m, A, b, hp, hn, rfl⟩

/-- **44, wherever the polytope sits.** Facets are counted on the set itself. -/
theorem sixTenFacets_isGreatest_translates : IsGreatest
    {n : ℕ∞ | ∃ P : Set (Space 6), (∃ c : Space 6, IsPrimitivePolytope {x | x + c ∈ P}) ∧
      {F : Set (Space 6) | IsFacet P F}.encard = 10 ∧ (P.extremePoints ℝ).encard = n} 44 := by
  refine ⟨?_, ?_⟩
  · obtain ⟨A, b, hp, hv⟩ := Primitive6D.exactTenMaximum.1
    obtain ⟨hc, hf⟩ := (exists_primitive_iff (m := 10)).mp ⟨A, b, hp, rfl⟩
    exact ⟨_, hc, by exact_mod_cast hf, hv⟩
  · rintro n ⟨P, hP, hf, rfl⟩
    obtain ⟨A, b, hp, rfl⟩ := (exists_primitive_iff (m := 10)).mpr ⟨hP, by exact_mod_cast hf⟩
    exact Primitive6D.exactTenMaximum.2 ⟨A, b, hp, rfl⟩

end Sharp

/-! ### The two published witnesses, read as sets -/

section Witnesses
open Primitive6D.Example (matrix offsets normalsTen boundTen normalsEleven boundEleven)

/-- The witness for 44 of `Primitive6D`, as it stands in the nonnegative orthant: a translate
of a primitive polytope with exactly ten facets and 44 vertices. Its ten rows are its ten
facets. -/
theorem tenWitness_intrinsic :
    (∃ c : Space 6, IsPrimitivePolytope
      {x | x + c ∈ body (matrix normalsTen) (offsets boundTen)}) ∧
    {F : Set (Space 6) | IsFacet (body (matrix normalsTen) (offsets boundTen)) F}.encard = 10 ∧
    ((body (matrix normalsTen) (offsets boundTen)).extremePoints ℝ).encard = 44 :=
  have h := Primitive6D.Example.tenSharp
  ⟨((exists_primitive_iff (m := 10)).mp ⟨_, _, h.1, rfl⟩).1,
    by exact_mod_cast encard_facets_body h.1, h.2⟩

/-- The witness for 48 of `Primitive6D`: a translate of a primitive polytope with exactly
eleven facets and 48 vertices, and not an affine cube. -/
theorem elevenWitness_intrinsic :
    (∃ c : Space 6, IsPrimitivePolytope
      {x | x + c ∈ body (matrix normalsEleven) (offsets boundEleven)}) ∧
    {F : Set (Space 6) |
      IsFacet (body (matrix normalsEleven) (offsets boundEleven)) F}.encard = 11 ∧
    ((body (matrix normalsEleven) (offsets boundEleven)).extremePoints ℝ).encard = 48 ∧
    ¬ ∃ f : Space 6 ≃ᵃ[ℝ] Space 6,
      body (matrix normalsEleven) (offsets boundEleven) = f '' Icc (0 : Space 6) 1 :=
  have h := Primitive6D.Example.elevenSharp
  ⟨((exists_primitive_iff (m := 11)).mp ⟨_, _, h.1, rfl⟩).1,
    by exact_mod_cast encard_facets_body h.1, h.2,
    fun hc => absurd ((Primitive6D.affineCubeVertexCount hc).symm.trans h.2) (by decide)⟩

end Witnesses

end IvanovSixBridge
