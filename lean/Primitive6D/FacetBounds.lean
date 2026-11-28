import Primitive6D.IncidenceBudget

namespace Primitive6D
open scoped BigOperators

private def axisOnly {k r : ℕ} (s : Finset (Labels k r)) : Bool := decide (∀ i ∈ s, Sum.isLeft i = true)

/-- Charge the two axes six and the other four boundary lines two each. The two axes
intersect in a single point; that point receives four extra units, not two endpoint charges. -/
private def tenWeight (s : Finset (Labels 4 2)) : ℕ :=
  if s.card = 1 then (if axisOnly s then 6 else 2) else if s.card = 2 && axisOnly s then 4 else 0

private def nineWeight (s : Finset (Labels 3 3)) : ℕ :=
  if s.card = 2 then (if axisOnly s then 3 else 1) else 0

private def pointWeight {k r : ℕ} (s : Finset (Labels k r)) : ℕ :=
  if s.card = r then 2 ^ (Finset.univ.filter (fun i : Fin k => Sum.inr i ∉ s)).card else 0

set_option maxHeartbeats 0
set_option maxRecDepth 100000

private def tenBudget : IncidenceBudget 4 2 44 := ⟨tenWeight, by decide, by decide, by decide⟩
private def nineBudget : IncidenceBudget 3 3 42 := ⟨nineWeight, by decide, by decide, by decide⟩
private def eightBudget : IncidenceBudget 2 4 26 := ⟨pointWeight, by decide, by decide, by decide⟩
private def sevenBudget : IncidenceBudget 1 5 7 := ⟨pointWeight, by decide, by decide, by decide⟩

/-- No external polytope theorem is needed, including for nonsimple ten-facet inputs. -/
theorem ten {A : E6 →ₗ[ℝ] Vect 10} {b} (h : primitive A b) : ((body A b).extremePoints ℝ).encard ≤ 44 :=
  facetBudget rfl rfl tenBudget h

theorem nine {A : E6 →ₗ[ℝ] Vect 9} {b} (h : primitive A b) : ((body A b).extremePoints ℝ).encard ≤ 42 :=
  facetBudget rfl rfl nineBudget h

theorem eight {A : E6 →ₗ[ℝ] Vect 8} {b} (h : primitive A b) : ((body A b).extremePoints ℝ).encard ≤ 26 :=
  facetBudget rfl rfl eightBudget h

theorem seven {A : E6 →ₗ[ℝ] Vect 7} {b} (h : primitive A b) : ((body A b).extremePoints ℝ).encard ≤ 7 :=
  facetBudget rfl rfl sevenBudget h

end Primitive6D
