import Primitive6D.PairedBasis

namespace Primitive6D
open Set Function Module
open scoped BigOperators

abbrev PairParam (k r : ℕ) := Vect r × Vect k

def pairBody {k r : ℕ} (w : Fin k → Vect r →ᵃ[ℝ] ℝ) : Set (PairParam k r) :=
  {p | (∀ j, 0 ≤ p.1 j) ∧ ∀ i, p.2 i ∈ Icc 0 (w i p.1)}

/-- Keep the unpaired slacks and one coordinate from each doubled basis column. The other
slack in a pair is determined by its affine total. This is a global affine equivalence. -/
theorem pairCoordinates {m k r : ℕ} (hm : m = k+6) (hr : k+r=6)
    {A : E6 →ₗ[ℝ] Vect m} {b} (hp : primitive A b) :
    ∃ (w : Fin k → Vect r →ᵃ[ℝ] ℝ) (f : E6 ≃ᵃ[ℝ] PairParam k r),
      ∀ x, x ∈ body A b ↔ f x ∈ pairBody w := by
  classical
  obtain ⟨D⟩ := hasDiagram hm hp
  obtain ⟨B,e,pairs⟩ := splitBasis (r := r) (by omega) D
  let p (i : Fin k) (u : Bool) := e (.inl (i,u))
  let q (j : Fin r) := e (.inr j)
  let sf (j : Fin m) : E6 →ᵃ[ℝ] ℝ := D.w j • (AffineMap.const ℝ E6 (b j) - ((LinearMap.proj j).comp A).toAffineMap)
  let y (x : E6) (j : Fin m) := D.w j * (b j - A x j)
  let rhs := ∑ j, (D.w j * b j) • D.g j
  let a (i : Fin k) (j : Fin r) := B.coord i (D.g (q j))
  let coeff (i : Fin k) : Vect r →ₗ[ℝ] ℝ := ∑ j, a i j • LinearMap.proj j
  let w (i : Fin k) : Vect r →ᵃ[ℝ] ℝ := AffineMap.const ℝ _ (B.coord i rhs) - (coeff i).toAffineMap
  let f : E6 →ᵃ[ℝ] PairParam k r := (AffineMap.pi fun j => sf (q j)).prod (AffineMap.pi fun i => sf (p i false))
  have fst (x : E6) (j : Fin r) : (f x).1 j = y x (q j) := rfl
  have snd (x : E6) (i : Fin k) : (f x).2 i = y x (p i false) := rfl
  have split (F : Fin m → Vect k) : ∑ j, F j = (∑ i, (F (p i false) + F (p i true))) + ∑ j, F (q j) := by
    rw [← e.sum_comp F,Fintype.sum_sum_type,Fintype.sum_prod_type]; simp [p,q,add_comm]
  have totals (x : E6) (i : Fin k) : y x (p i false) + y x (p i true) = w i (f x).1 := by
    have H : ∑ j, y x j • D.g j = rhs := by simp [y, mul_sub, sub_smul, Finset.sum_sub_distrib, D.rel, rhs]
    rw [split] at H
    simp only [p,pairs,← add_smul] at H
    have H' := congrArg (B.coord i) H
    simp only [map_add, map_sum, map_smul, smul_eq_mul, Basis.coord_apply,
      Basis.repr_self, Finsupp.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, if_true] at H'
    change _ = B.coord i rhs - coeff i (f x).1
    rw [eq_sub_iff_add_eq]
    simpa [coeff, LinearMap.sum_apply, LinearMap.smul_apply, a, fst, smul_eq_mul, mul_comm, p] using H'
  have inj : Injective f := by
    intro x z he
    apply D.inj; ext j
    have hy : y x j = y z j := by
      obtain ⟨j,rfl⟩ := e.surjective j
      rcases j with ⟨i,u⟩|j
      · have hl := congrArg (fun (p' : PairParam k r) => p'.2 i) he
        change y x (p i false) = y z (p i false) at hl
        cases u
        · exact hl
        · change y x (p i true) = y z (p i true)
          have ht := totals x i; rw [he] at ht; linarith [totals z i]
      · exact congrArg (fun (p' : PairParam k r) => p'.1 j) he
    have hh := (mul_right_inj' (D.pos j).ne').mp hy; linarith
  have dims : finrank ℝ E6 = finrank ℝ (PairParam k r) := by simp [E6,PairParam,Vect,Module.finrank_prod]; omega
  have surj : Surjective f := f.linear_surjective_iff.mp
    ((LinearEquiv.ofInjectiveOfFinrankEq f.linear (f.linear_injective_iff.mpr inj) dims).surjective)
  refine ⟨w,AffineEquiv.ofBijective (φ := f) ⟨inj,surj⟩,fun x => ?_⟩
  change x ∈ body A b ↔ f x ∈ pairBody w
  have coord : x ∈ body A b ↔ ∀ j, 0 ≤ y x j := by simp [body,y,mul_nonneg_iff_of_pos_left (D.pos _)]
  rw [coord]
  constructor
  · intro hy
    refine ⟨fun j => hy _,fun i => ⟨hy _,?_⟩⟩; rw [snd,← totals]; exact le_add_of_nonneg_right (hy _)
  · rintro ⟨ht,hw⟩ j
    obtain ⟨j,rfl⟩ := e.surjective j
    rcases j with ⟨i,u⟩|j
    · cases u
      · exact (hw i).1
      · have hh := (hw i).2; rw [snd,← totals] at hh; exact nonneg_of_le_add_right hh
    · exact ht j

end Primitive6D
