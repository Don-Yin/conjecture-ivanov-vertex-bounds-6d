import IvanovSixBridge.Scope

/-! Affine equivalences, and all affine cubes.

`Scope` shows that the cube `[-1,1]^6` is a primitive polytope and that a primitive polytope
which is an affine cube has twelve facets and 64 vertices. Here the converse is added: every
affine cube that contains the origin in its interior is a primitive polytope. So the
polytopes left out of the theorem with 48 are exactly those cubes. The reason is that the
notion is affine: pulling a system of inequalities back along an affine equivalence keeps it
primitive, as long as the origin stays inside. -/
namespace IvanovSixBridge
open Set
open IvanovVertices.Staircase (Space cut Primitive IsPrimitivePolytope IsFacet
  isPrimitivePolytope_iff)

section Affine
variable {d : ℕ}

/-- An affine equivalence is its linear part followed by a translation. -/
theorem affineEquiv_apply (φ : Space d ≃ᵃ[ℝ] Space d) (y : Space d) :
    φ y = φ.linear y + φ 0 := by
  simpa using φ.map_vadd 0 y

/-- A linear equivalence of `ℝ^d` carries bounded sets to bounded sets, in both directions. -/
theorem isBounded_preimage_linearEquiv (L : Space d ≃ₗ[ℝ] Space d) {T : Set (Space d)} :
    Bornology.IsBounded (L ⁻¹' T) ↔ Bornology.IsBounded T := by
  constructor
  · intro h
    have key := L.toContinuousLinearEquiv.lipschitz.isBounded_image h
    have e : (L.toContinuousLinearEquiv : Space d → Space d) '' (L ⁻¹' T) = T :=
      L.surjective.image_preimage T
    rwa [e] at key
  · exact fun h => L.toContinuousLinearEquiv.antilipschitz.isBounded_preimage h

/-- So does an affine equivalence. -/
theorem isBounded_preimage_affineEquiv (φ : Space d ≃ᵃ[ℝ] Space d) {S : Set (Space d)} :
    Bornology.IsBounded (φ ⁻¹' S) ↔ Bornology.IsBounded S := by
  have e : φ ⁻¹' S = φ.linear ⁻¹' {z | z + φ 0 ∈ S} := by
    ext y
    show φ y ∈ S ↔ φ.linear y + φ 0 ∈ S
    rw [affineEquiv_apply]
  rw [e, isBounded_preimage_linearEquiv, isBounded_translate]

/-- An affine equivalence of `ℝ^d` is a homeomorphism: it respects interiors. -/
theorem mem_interior_preimage_affineEquiv (φ : Space d ≃ᵃ[ℝ] Space d) {S : Set (Space d)}
    {y : Space d} : y ∈ interior (φ ⁻¹' S) ↔ φ y ∈ interior S :=
  (Set.ext_iff.mp ((AffineEquiv.toContinuousAffineEquiv φ).toHomeomorph.preimage_interior S)
    y).symm

variable {ι : Type} {a : ι → Space d →ₗ[ℝ] ℝ} {b : ι → ℝ}

/-- Pulling a system back along an affine equivalence: compose the normals with its linear
part and move the right-hand sides. -/
theorem cut_comp_affine (a : ι → Space d →ₗ[ℝ] ℝ) (b : ι → ℝ) (φ : Space d ≃ᵃ[ℝ] Space d) :
    cut (fun i => (a i).comp (φ.linear : Space d →ₗ[ℝ] Space d)) (fun i => b i - a i (φ 0)) =
      φ ⁻¹' cut a b :=
  Set.ext fun y => forall_congr' fun i => by
    show a i (φ.linear y) ≤ b i - a i (φ 0) ↔ a i (φ y) ≤ b i
    rw [affineEquiv_apply φ y]
    exact row_sub_iff (a i) (b i) (φ 0) (φ.linear y)

/-- The pulled-back system is `Primitive` exactly when the original one has the image of
the origin in its interior and the other two properties. For a translation this is
`primitive_sub_iff`. -/
theorem primitive_comp_affine_iff [Fintype ι] (φ : Space d ≃ᵃ[ℝ] Space d) :
    Primitive (fun i => (a i).comp (φ.linear : Space d →ₗ[ℝ] Space d))
        (fun i => b i - a i (φ 0)) ↔
      φ 0 ∈ interior (cut a b) ∧ Bornology.IsBounded (cut a b) ∧
        ∀ i, ¬ Bornology.IsBounded {x | ∀ j, j ≠ i → a j x ≤ b j} := by
  have hdel (i : ι) : {y : Space d | ∀ j, j ≠ i →
      ((a j).comp (φ.linear : Space d →ₗ[ℝ] Space d)) y ≤ b j - a j (φ 0)} =
      φ ⁻¹' {x : Space d | ∀ j, j ≠ i → a j x ≤ b j} :=
    Set.ext fun y => forall₂_congr fun j _ => by
      show a j (φ.linear y) ≤ b j - a j (φ 0) ↔ a j (φ y) ≤ b j
      rw [affineEquiv_apply φ y]
      exact row_sub_iff (a j) (b j) (φ 0) (φ.linear y)
  unfold Primitive
  rw [cut_comp_affine, mem_interior_preimage_affineEquiv, isBounded_preimage_affineEquiv]
  refine and_congr_right fun _ => and_congr_right fun _ => forall_congr' fun i => ?_
  rw [hdel i, isBounded_preimage_affineEquiv]

/-- **Primitive polytopes are an affine notion.** The preimage of a primitive polytope under
an affine equivalence is a primitive polytope, as long as the origin stays inside. -/
theorem isPrimitivePolytope_preimage_affineEquiv {P : Set (Space d)}
    (hP : IsPrimitivePolytope P) (φ : Space d ≃ᵃ[ℝ] Space d) (h0 : φ 0 ∈ interior P) :
    IsPrimitivePolytope (φ ⁻¹' P) := by
  obtain ⟨ι, _, a, b, h, rfl⟩ := isPrimitivePolytope_iff.mp hP
  rw [← cut_comp_affine]
  exact ((primitive_comp_affine_iff φ).mpr ⟨h0, h.2.1, h.2.2⟩).isPrimitivePolytope

end Affine

/-! ### All affine cubes -/

section AllCubes
variable {P : Set (Space 6)}

/-- Every affine cube in six-space that contains the origin in its interior is a primitive
polytope: it is the preimage of `[-1,1]^6` under an affine equivalence. -/
theorem isPrimitivePolytope_of_isAffineCube
    (hc : ∃ f : Space 6 ≃ᵃ[ℝ] Space 6, P = f '' Icc (0 : Space 6) 1)
    (h0 : (0 : Space 6) ∈ interior P) : IsPrimitivePolytope P := by
  obtain ⟨f, rfl⟩ := hc
  obtain ⟨g, hg⟩ := cube_isAffineCube
  have e : f '' Icc (0 : Space 6) 1 = (f.symm.trans g) ⁻¹' Icc (-1 : Space 6) 1 := by
    ext y
    rw [hg]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, hx, by simp⟩
    · rintro ⟨x, hx, hxy⟩
      have hx' : x = f.symm y := g.injective (by simpa using hxy)
      exact ⟨x, hx, by rw [hx']; simp⟩
  rw [e] at h0 ⊢
  exact isPrimitivePolytope_preimage_affineEquiv cube_isPrimitivePolytope _
    ((mem_interior_preimage_affineEquiv _).mp h0)

/-- **The case of equality.** The primitive polytopes in six-space with 64 vertices are
exactly the affine cubes that contain the origin in their interior. -/
theorem isPrimitivePolytope_sixtyFour_iff :
    (IsPrimitivePolytope P ∧ (P.extremePoints ℝ).encard = 64) ↔
      (∃ f : Space 6 ≃ᵃ[ℝ] Space 6, P = f '' Icc (0 : Space 6) 1) ∧
        (0 : Space 6) ∈ interior P :=
  ⟨fun h => ⟨(isAffineCube_iff_sixtyFour h.1).mpr h.2, h.1.zero_mem_interior⟩, fun h =>
    have hP := isPrimitivePolytope_of_isAffineCube h.1 h.2
    ⟨hP, (isAffineCube_iff_sixtyFour hP).mp h.1⟩⟩

/-- The primitive polytopes in six-space with twelve facets are the same cubes. -/
theorem isPrimitivePolytope_twelve_iff :
    (IsPrimitivePolytope P ∧ {F : Set (Space 6) | IsFacet P F}.encard = 12) ↔
      (∃ f : Space 6 ≃ᵃ[ℝ] Space 6, P = f '' Icc (0 : Space 6) 1) ∧
        (0 : Space 6) ∈ interior P :=
  ⟨fun h => ⟨(isAffineCube_iff_twelve_facets h.1).mpr h.2, h.1.zero_mem_interior⟩, fun h =>
    have hP := isPrimitivePolytope_of_isAffineCube h.1 h.2
    ⟨hP, (isAffineCube_iff_twelve_facets hP).mp h.1⟩⟩

/-- **The scope of the theorem with 48, exactly.** A primitive polytope in six-space has at
most 48 vertices unless it is an affine cube, and the affine cubes with the origin inside
are all primitive polytopes with 64 vertices. -/
theorem fortyEight_or_cube (hP : IsPrimitivePolytope P) :
    (P.extremePoints ℝ).encard ≤ 48 ∨
      ((∃ f : Space 6 ≃ᵃ[ℝ] Space 6, P = f '' Icc (0 : Space 6) 1) ∧
        (P.extremePoints ℝ).encard = 64) := by
  rcases cube_or_small hP with h | h
  · exact .inr ⟨h.2.2, h.2.1⟩
  · exact .inl h.2.1

end AllCubes

end IvanovSixBridge
