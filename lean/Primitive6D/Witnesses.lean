import Primitive6D.IntegerPrimitive
import Primitive6D.FacetBounds
import Primitive6D.Eleven

namespace Primitive6D.Example
open Set Function

private def lowerRow (i : Fin 6) : Row := fun j => if j=i then -1 else 0

/-- Coordinates t,u,x₀,…,x₃. Four upper rows have slopes 1,2,3,4 in the base. -/
def normalsTen : Fin 10 → Row := Fin.append lowerRow
  ![![1,1,1,0,0,0], ![2,1,0,1,0,0], ![3,1,0,0,1,0], ![4,1,0,0,0,1]]

def boundTen : Fin 10 → ℤ := Fin.append (fun _ : Fin 6 => 0) (![10,11,13,16] : Fin 4 → ℤ)

private def pointsTen : Finset Row :=
  let base : Finset (ℤ × ℤ) := {(0,0),(0,10),(1,9),(2,7),(3,4),(4,0)}
  base.biUnion fun (t,u) => (Finset.univ : Finset (Fin 4 → Bool)).image fun s =>
    Fin.append (![t,u] : Fin 2 → ℤ) (fun i : Fin 4 => if s i then ![10,11,13,16] i - (i.val+1:ℤ)*t-u else 0)

/-- Coordinates t,x₀,…,x₄. This is the triangle t+x₀≤1 times [0,2]^4 in the nonnegative orthant. -/
def normalsEleven : Fin 11 → Row := Fin.append lowerRow
  ![![1,1,0,0,0,0], ![0,0,1,0,0,0], ![0,0,0,1,0,0], ![0,0,0,0,1,0], ![0,0,0,0,0,1]]

def boundEleven : Fin 11 → ℤ := Fin.append (fun _ : Fin 6 => 0) (![1,2,2,2,2] : Fin 5 → ℤ)

private def pointsEleven : Finset Row :=
  let base : Finset (ℤ × ℤ) := {(0,0),(1,0),(0,1)}
  base.biUnion fun (t,x) => (Finset.univ : Finset (Fin 4 → Bool)).image fun s =>
    Fin.append (![t,x] : Fin 2 → ℤ) (fun i : Fin 4 => if s i then 2 else 0)

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem tenSharp : primitive (matrix normalsTen) (offsets boundTen) ∧
    ((body (matrix normalsTen) (offsets boundTen)).extremePoints ℝ).encard = 44 := by
  have hp := shapePrimitive (a := normalsTen) (b := boundTen) (by decide)
  have hl := certifiedCount (a := normalsTen) (b := boundTen) pointsTen (by decide)
  rw [show pointsTen.card = 44 by decide] at hl
  exact ⟨hp,(ten hp).antisymm hl⟩

theorem elevenSharp : primitive (matrix normalsEleven) (offsets boundEleven) ∧
    ((body (matrix normalsEleven) (offsets boundEleven)).extremePoints ℝ).encard = 48 := by
  have hp := shapePrimitive (a := normalsEleven) (b := boundEleven) (by decide)
  have hl := certifiedCount (a := normalsEleven) (b := boundEleven) pointsEleven (by decide)
  rw [show pointsEleven.card = 48 by decide] at hl
  exact ⟨hp,(eleven _ _ hp).antisymm hl⟩

end Primitive6D.Example
