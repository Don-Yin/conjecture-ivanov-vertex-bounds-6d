import Primitive6D.IntegerVertices

namespace Primitive6D.Example
open Set Function
open scoped BigOperators

variable {m : ℕ}

/-- Sufficient, explicitly decidable witnesses appropriate to the two examples. The
positive interior point has every coordinate 1/8. The enclosing box is [0,16]^6. -/
def shape (a : Fin m → Row) (b : Fin m → ℤ) : Prop :=
  (∀ i, 0 ≤ b i ∧ dotZ (a i) 1 < 8 * b i) ∧
  (∀ j, ∃ i, a i = (fun x => if x = j then -1 else 0) ∧ b i = 0) ∧
  (∀ j, ∃ i, 1 ≤ a i j ∧ (∀ l, 0 ≤ a i l) ∧ b i ≤ 16) ∧
  ∀ i, ∃ j, ∃ s : Bool, ∀ k, k ≠ i → a k j * (if s then 1 else -1) ≤ 0

instance (a : Fin m → Row) (b : Fin m → ℤ) : Decidable (shape a b) := by unfold shape; infer_instance

theorem shapePrimitive {a : Fin m → Row} {b : Fin m → ℤ} (h : shape a b) : primitive (matrix a) (offsets b) := by
  classical
  obtain ⟨h0,lo,up,del⟩ := h
  let U := {x : E6 | ∀ i, lin (a i) x < offsets b i}
  have hopen : IsOpen U := by
    change IsOpen {x : E6 | ∀ i, _}; rw [ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_lt (lin (a i)).continuous_of_finiteDimensional continuous_const
  have sub : U ⊆ body (matrix a) (offsets b) := fun _ h i => (h i).le
  refine ⟨⟨(1/8:ℝ) • liftZ 1, hopen.subset_interior_iff.mpr sub ?_⟩,?_,?_⟩
  · intro i
    change lin (a i) ((1/8:ℝ) • liftZ 1) < (b i : ℝ)
    rw [map_smul,smul_eq_mul,lin_lift]
    have H : (dotZ (a i) 1 : ℝ) < 8 * (b i : ℝ) := by exact_mod_cast (h0 i).2
    linarith
  · apply (isCompact_Icc (a := (0:E6)) (b := fun _ => 16)).isBounded.subset
    intro x hx
    have hl j : 0 ≤ x j := by
      obtain ⟨i,hi,hb⟩ := lo j
      have H : lin (a i) x ≤ (b i : ℝ) := hx i
      simpa [lin_apply,hi,hb,ite_mul] using H
    refine ⟨hl,fun j => ?_⟩
    obtain ⟨i,hj,hn,hb⟩ := up j
    have he : x j ≤ (a i j : ℝ) * x j := le_mul_of_one_le_left (hl j) (by exact_mod_cast hj)
    have ht : (a i j : ℝ) * x j ≤ lin (a i) x := by
      rw [lin_apply]; exact Finset.single_le_sum (f := fun l => (a i l : ℝ) * x l)
        (fun l _ => mul_nonneg (by exact_mod_cast hn l) (hl l)) (Finset.mem_univ j)
    exact (he.trans (ht.trans (hx i))).trans (by change (b i : ℝ) ≤ 16; exact_mod_cast hb)
  · intro i H
    obtain ⟨j,s,hd⟩ := del i
    obtain ⟨C,hC⟩ := H.exists_norm_le
    let sign : ℤ := if s then 1 else -1
    let t := |C| + 1
    have ht : 0 ≤ t := by dsimp [t]; positivity
    let x : E6 := Pi.single j ((sign : ℝ)*t)
    have mem (k) (hki : k ≠ i) : matrix a x k ≤ offsets b k := by
      change lin (a k) x ≤ (b k : ℝ)
      have hv : lin (a k) x = ((a k j : ℝ) * sign) * t := by simp [lin_apply,x,Pi.single_apply,mul_ite,mul_assoc]
      rw [hv]; exact (mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hd k hki) ht).trans (by exact_mod_cast (h0 k).1)
    have normj := norm_le_pi_norm x j
    have hn : ‖x j‖ = t := by cases s <;> simp [x,sign,Real.norm_eq_abs,abs_of_nonneg ht]
    rw [hn] at normj
    have bad := normj.trans (hC x mem); dsimp [t] at bad; linarith [le_abs_self C]

end Primitive6D.Example
