import Primitive6D.ExactMaximum

namespace Primitive6D

/-- The two binomial coefficients in Ivanov's equation (3). -/
def cyclicBound (d n : ℕ) :=
  (n - (d+1)/2).choose (n-d) + (n - (d+2)/2).choose (n-d)

theorem dimensionFour (n : ℕ) (lo : 5 ≤ n) (hi : n ≤ 7) : cyclicBound 4 n ≤ 14 := by
  interval_cases n <;> decide

theorem dimensionFive (n : ℕ) (lo : 6 ≤ n) (hi : n ≤ 9) : cyclicBound 5 n ≤ 30 := by
  interval_cases n <;> decide

theorem smallSix (n : ℕ) (lo : 7 ≤ n) (hi : n ≤ 10) : cyclicBound 6 n ≤ 50 := by
  interval_cases n <;> decide

theorem cyclicEleven : cyclicBound 6 11 = 77 := by decide

/-- Historical comparison only. The assumptions of the older 50-vertex argument are explicit;
`exactSixMaximum` uses neither input. `noncubeRange` now proves the first one directly. -/
theorem sixFromClassicalInputs
    (facetRange : ∀ m (A : E6 →ₗ[ℝ] (Fin m → ℝ)) b,
      primitive A b → ¬ isAffineCube (body A b) → 7 ≤ m ∧ m ≤ 11)
    (upperBound : ∀ m (A : E6 →ₗ[ℝ] (Fin m → ℝ)) b, 7 ≤ m → m ≤ 10 →
      primitive A b → ((body A b).extremePoints ℝ).encard ≤ cyclicBound 6 m) :
    ∀ m (A : E6 →ₗ[ℝ] (Fin m → ℝ)) b,
      primitive A b → ¬ isAffineCube (body A b) → ((body A b).extremePoints ℝ).encard ≤ 50 := by
  intro m A b hp hc
  obtain ⟨lo,hi⟩ := facetRange _ _ _ hp hc
  rcases eq_or_lt_of_le hi with rfl | hm
  · exact (eleven _ _ hp).trans (by decide)
  · have hm' : m ≤ 10 := by omega
    exact (upperBound _ _ _ lo hm' hp).trans (by exact_mod_cast smallSix _ lo hm')

theorem ivanovSix : IvanovSix := fun _ _ _ hp hn => (sixNoncube hp hn).trans (by decide)

#print axioms exactTenMaximum
#print axioms exactSixMaximum
#print axioms sixNoncube
#print axioms ivanovSix
#print axioms Example.tenSharp
#print axioms Example.elevenSharp
#print axioms rowFacetPoint
#print axioms primitiveFacetRange
#print axioms noncubeRange
#print axioms affineCubeVertexCount
#print axioms primitiveCubeAttains64
#print axioms intervalBaseBound
#print axioms ten
#print axioms eleven
#print axioms fivePairs
#print axioms hasDiagram
#print axioms boxBound
#print axioms smallSix
#print axioms sixFromClassicalInputs

end Primitive6D
