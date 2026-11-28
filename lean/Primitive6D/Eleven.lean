import Primitive6D.Box
import Primitive6D.Gale
import Primitive6D.IncidenceBudget

namespace Primitive6D
open scoped BigOperators

/-- With `k+1` interval fibres over a line, an endpoint selected by a vanishing
width contributes at most `2^k` corners. Only the coordinate wall `t=0` can add
another `2^k`. The empty constraint set represents the whole base line. -/
private def endpointWeight (k : ℕ) (s : Finset (Labels (k+1) 1)) : ℕ :=
  (if s = ∅ then 2^k else 0) + (if s = {Sum.inl 0} then 2^k else 0)

private def endpointBudget (k : ℕ) : IncidenceBudget (k+1) 1 (2^(k+1) + 2^k) where
  weight := endpointWeight k
  cover b hb := by
    classical
    have split (s : Finset (Labels (k+1) 1)) :
        (if s ⊆ b then endpointWeight k s else 0) =
        (if s = ∅ then 2^k else 0) +
          (if s = {Sum.inl 0} then if Sum.inl 0 ∈ b then 2^k else 0 else 0) := by
      by_cases h0 : s = ∅ <;> by_cases h1 : s = {Sum.inl 0} <;> simp_all [endpointWeight]
    simp_rw [split]
    rw [Finset.sum_add_distrib]
    obtain ⟨j,rfl⟩ := Finset.card_eq_one.mp hb
    cases j with
    | inl j => have : j = 0 := Subsingleton.elim ..; subst j; simp [pow_succ, Nat.mul_two]
    | inr j => simp [Finset.filter_ne']
  support s hs := by
    by_cases he : s = ∅
    · simp [he]
    by_cases hp : s = {Sum.inl 0}
    · simp [hp]
    simp [endpointWeight,he,hp] at hs
  total := by
    simp only [endpointWeight, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, if_true, Finset.card_empty, Finset.card_singleton]
    simp [pow_succ, Nat.mul_two]

/-- A base line has at most two extreme points; at most one lies at the origin.
This bound requires no sign assumption on the slopes of the affine widths. -/
theorem intervalBaseBound {k : ℕ} (w : Fin (k+1) → Wall 1) :
    ((pairBody w).extremePoints ℝ).encard ≤ ((2^(k+1) + 2^k : ℕ) : ℕ∞) :=
  budgetBound (endpointBudget k) w

/-- Five paired coordinates leave one base coordinate. The same corner-incidence
count as in the ten-facet case now gives `2*16 + 16 = 48`. -/
theorem eleven : ElevenBound := fun _ _ hp => facetBudget rfl rfl (endpointBudget 4) hp

end Primitive6D
