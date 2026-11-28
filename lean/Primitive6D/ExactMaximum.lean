import Primitive6D.FacetRange
import Primitive6D.Witnesses

namespace Primitive6D
open Set Function

/-- The sharp upper bound for all full-dimensional primitive noncubes in the original model. -/
theorem sixNoncube {m : ℕ} {A : E6 →ₗ[ℝ] Vect m} {b} (hp : primitive A b) (hn : ¬ isAffineCube (body A b)) :
    ((body A b).extremePoints ℝ).encard ≤ 48 := by
  obtain ⟨lo,hi⟩ := noncubeRange hp hn
  interval_cases m
  · exact (seven hp).trans (by decide)
  · exact (eight hp).trans (by decide)
  · exact (nine hp).trans (by decide)
  · exact (ten hp).trans (by decide)
  · exact eleven _ _ hp

/-- An affine cube has exactly the product of the six interval endpoint counts. -/
theorem affineCubeVertexCount {P : Set E6} (h : isAffineCube P) : (P.extremePoints ℝ).encard = 64 := by
  obtain ⟨f,rfl⟩ := h
  rw [← vertexCount_congr f (P := Icc 0 1) (fun x => f.injective.mem_set_image.symm),
    ← pi_univ_Icc, extremePoints_pi, encard_pi_eq_prod_encard]
  norm_num [extremePoints_Icc, encard_pair]

/-- The twelve signed coordinate halfspaces witness that the noncube hypothesis is necessary. -/
theorem primitiveCubeAttains64 : ∃ A : E6 →ₗ[ℝ] Vect 12, ∃ b, primitive A b ∧ isAffineCube (body A b) ∧
    ((body A b).extremePoints ℝ).encard = 64 := by
  let e (i : Fin 6) : Example.Row := fun j => if j = i then 1 else 0
  let a : Fin 12 → Example.Row := Fin.append (fun i => -e i) e
  let c : Fin 12 → ℤ := Fin.append (fun _ : Fin 6 => 0) (fun _ : Fin 6 => 1)
  have hp := Example.shapePrimitive (a := a) (b := c) (by decide +revert)
  have hc := twelveCube hp
  exact ⟨_,_,hp,hc,affineCubeVertexCount hc⟩

/-- Attainment is part of the theorem, not a separate unverified certificate. -/
theorem exactSixMaximum : IsGreatest
    {n : ℕ∞ | ∃ m, ∃ A : E6 →ₗ[ℝ] Vect m, ∃ b, primitive A b ∧ ¬ isAffineCube (body A b) ∧
      ((body A b).extremePoints ℝ).encard = n} 48 := by
  obtain ⟨hp,he⟩ := Example.elevenSharp
  refine ⟨⟨11,_,_,hp,?_,he⟩,?_⟩
  · intro h; exact (by decide : (48 : ℕ∞) ≠ 64) (he.symm.trans (affineCubeVertexCount h))
  · rintro n ⟨m,A,b,hp,hn,rfl⟩; exact sixNoncube hp hn

/-- The ten-facet subproblem has its own strictly smaller, attained maximum. -/
theorem exactTenMaximum : IsGreatest
    {n : ℕ∞ | ∃ A : E6 →ₗ[ℝ] Vect 10, ∃ b, primitive A b ∧ ((body A b).extremePoints ℝ).encard = n} 44 := by
  obtain ⟨hp,he⟩ := Example.tenSharp
  refine ⟨⟨_,_,hp,he⟩,?_⟩
  rintro n ⟨A,b,h,hv⟩; rw [← hv]; exact ten h

end Primitive6D
