import Mathlib

/-! The geometric target, stated independently of the classification or a choice of coordinates. -/
namespace Primitive6D
open Set
abbrev E6 := Fin 6 → ℝ

def body {m : ℕ} (A : E6 →ₗ[ℝ] (Fin m → ℝ)) (b : Fin m → ℝ) : Set E6 :=
  {x | ∀ i, A x i ≤ b i}

def primitive {m : ℕ} (A : E6 →ₗ[ℝ] (Fin m → ℝ)) (b : Fin m → ℝ) : Prop :=
  (interior (body A b)).Nonempty ∧ Bornology.IsBounded (body A b) ∧
    ∀ i, ¬ Bornology.IsBounded {x | ∀ j, j ≠ i → A x j ≤ b j}

def isAffineCube (P : Set E6) : Prop :=
  ∃ f : E6 ≃ᵃ[ℝ] E6, P = f '' Set.Icc (0 : E6) 1

/-- `encard`, unlike `ncard`, does not count an infinite vertex set as zero. -/
def IvanovSix : Prop := ∀ (m : ℕ) (A : E6 →ₗ[ℝ] (Fin m → ℝ)) b,
  primitive A b → ¬ isAffineCube (body A b) → ((body A b).extremePoints ℝ).encard ≤ 63

def ElevenBound : Prop := ∀ (A : E6 →ₗ[ℝ] (Fin 11 → ℝ)) b,
  primitive A b → ((body A b).extremePoints ℝ).encard ≤ 48

end Primitive6D
