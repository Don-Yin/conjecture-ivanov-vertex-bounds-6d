import IvanovVertices

/-! The cube `[-1,1]^6` in the vocabulary of `IvanovVertices` alone.

This module imports that package and Mathlib and nothing else, so no statement here can rest
on `Primitive6D`. The cube is a primitive polytope by its twelve inequalities, it has twelve
facets by the facet dictionary of `IvanovVertices`, and it has 64 vertices by the product
formula for extreme points. `Scope` compares these three facts with what the transferred
theorems say about it. -/
namespace IvanovSixBridge
open Set
open IvanovVertices.Staircase (Space cut Primitive IsPrimitivePolytope IsFacet)

/-- A set that contains a ray from the origin is unbounded. -/
theorem not_isBounded_of_ray {d : ℕ} {S : Set (Space d)} {v : Space d} (hv : v ≠ 0)
    (h : ∀ t : ℝ, 0 ≤ t → t • v ∈ S) : ¬ Bornology.IsBounded S := by
  intro hb
  obtain ⟨C, hC⟩ := hb.exists_norm_le
  have hpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have key := hC _ (h ((|C| + 1) / ‖v‖) (by positivity))
  rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hpos.ne'] at key
  linarith [le_abs_self C]

/-- The twelve inequalities of the cube `[-1,1]^6`: `x i ≤ 1` and `-x i ≤ 1`. -/
def cubeRows : Fin 6 ⊕ Fin 6 → Space 6 →ₗ[ℝ] ℝ :=
  Sum.elim (fun i => LinearMap.proj i) (fun i => -LinearMap.proj i)

theorem cut_cubeRows : cut cubeRows (fun _ => (1 : ℝ)) = Icc (-1 : Space 6) 1 := by
  ext x
  constructor
  · intro h
    refine ⟨fun i => ?_, fun i => h (Sum.inl i)⟩
    have hi : -x i ≤ 1 := h (Sum.inr i)
    show -1 ≤ x i
    linarith
  · rintro ⟨h1, h2⟩ (i | i)
    · exact h2 i
    · have hi : -1 ≤ x i := h1 i
      show -x i ≤ 1
      linarith

/-- The twelve inequalities form a primitive system: deleting one lets a coordinate escape. -/
theorem cubeRows_primitive : Primitive cubeRows (fun _ => (1 : ℝ)) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [cut_cubeRows]
    exact mem_interior_iff_mem_nhds.mpr
      (pi_Icc_mem_nhds (fun _ => by norm_num) (fun _ => by norm_num))
  · rw [cut_cubeRows]
    exact Metric.isBounded_Icc _ _
  · rintro (i | i)
    · refine not_isBounded_of_ray (v := Pi.single i 1) (by simp) fun t ht => ?_
      rintro (k | k) hk
      · have hki : k ≠ i := fun e => hk (e ▸ rfl)
        show (t • (Pi.single i 1 : Space 6)) k ≤ 1
        simp [hki]
      · show -(t • (Pi.single i 1 : Space 6)) k ≤ 1
        by_cases hki : k = i
        · subst hki; simp; linarith
        · simp [hki]
    · refine not_isBounded_of_ray (v := -Pi.single i 1) (by simp) fun t ht => ?_
      rintro (k | k) hk
      · show (t • (-Pi.single i 1 : Space 6)) k ≤ 1
        by_cases hki : k = i
        · subst hki; simp; linarith
        · simp [hki]
      · have hki : k ≠ i := fun e => hk (e ▸ rfl)
        show -(t • (-Pi.single i 1 : Space 6)) k ≤ 1
        simp [hki]

/-- **The cube is in scope.** `[-1,1]^6` is a primitive polytope. -/
theorem cube_isPrimitivePolytope : IsPrimitivePolytope (Icc (-1 : Space 6) 1) :=
  cut_cubeRows ▸ cubeRows_primitive.isPrimitivePolytope

/-- It has twelve facets, counted by `IsFacet`. -/
theorem cube_facets : {F : Set (Space 6) | IsFacet (Icc (-1 : Space 6) 1) F}.encard = 12 := by
  have h := cubeRows_primitive.encard_facets
  rw [cut_cubeRows] at h
  rw [h]
  rfl

/-- It has 64 vertices, by the product formula for extreme points. -/
theorem cube_vertices : ((Icc (-1 : Space 6) 1).extremePoints ℝ).encard = 64 := by
  rw [← pi_univ_Icc, extremePoints_pi, encard_pi_eq_prod_encard]
  norm_num [extremePoints_Icc, encard_pair]

end IvanovSixBridge
