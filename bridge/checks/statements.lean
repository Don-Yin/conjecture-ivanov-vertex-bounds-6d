import IvanovSixBridge

open Set IvanovVertices.Staircase

-- No row list, bound on the number of rows, or predetermined example is given.
example : IsGreatest
    {n : ℕ∞ | ∃ P : Set (Space 6), IsPrimitivePolytope P ∧
      (¬ ∃ f : Space 6 ≃ᵃ[ℝ] Space 6, P = f '' Icc (0 : Space 6) 1) ∧
      (P.extremePoints ℝ).encard = n} 48 := IvanovSixBridge.sixNoncube_isGreatest

example : IsGreatest
    {n : ℕ∞ | ∃ P : Set (Space 6), IsPrimitivePolytope P ∧
      {F : Set (Space 6) | IsFacet P F}.encard = 10 ∧ (P.extremePoints ℝ).encard = n} 44 :=
  IvanovSixBridge.sixTenFacets_isGreatest

#print axioms IvanovSixBridge.sixNoncube_isGreatest
#print axioms IvanovSixBridge.sixTenFacets_isGreatest
#print axioms IvanovSixBridge.six_holds_twelve_fails
