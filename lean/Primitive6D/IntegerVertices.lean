import Primitive6D.Challenge

/-! A fraction-free elimination checker for explicit integer vertices in six dimensions.
The Boolean checks concern integers only; their conclusions concern real extreme points. -/
namespace Primitive6D.Example
open Set Function
open scoped BigOperators

abbrev Row := Fin 6 → ℤ

def dotZ (a p : Row) := ∑ i, a i * p i

def lin (a : Row) : E6 →ₗ[ℝ] ℝ := ∑ i, (a i : ℝ) • LinearMap.proj i

theorem lin_apply (a : Row) (x : E6) : lin a x = ∑ i, (a i : ℝ) * x i := by
  simp [lin,LinearMap.sum_apply,smul_eq_mul]

def liftZ (p : Row) : E6 := fun i => (p i : ℝ)

theorem lin_lift (a p : Row) : lin a (liftZ p) = (dotZ a p : ℤ) := by
  simp [lin_apply,liftZ,dotZ]

def eliminate (i : Fin 6) (p a : Row) : Row := fun j => p i * a j - a i * p j

def pivots : List (Fin 6) → List Row → Bool
  | [], _ => true
  | i::rest, rows => match rows.find? (fun a => a i != 0) with
    | none => false
    | some p => pivots rest (rows.map (eliminate i p))

/-- Row elimination preserves the zero equations on a real kernel vector. -/
private theorem elim_zero {i : Fin 6} {p a : Row} {d : E6} (hp : lin p d = 0) (ha : lin a d = 0) :
    lin (eliminate i p a) d = 0 := by
  suffices lin (eliminate i p a) d = (p i : ℝ) * lin a d - (a i : ℝ) * lin p d by simp [this,hp,ha]
  simp only [lin_apply,eliminate,Int.cast_sub,Int.cast_mul,sub_mul,Finset.sum_sub_distrib,Finset.mul_sum,mul_assoc]

private theorem pins (J : List (Fin 6)) (rows : List Row) (d : E6)
    (ok : pivots J rows = true) (orth : ∀ a ∈ rows, lin a d = 0)
    (supp : ∀ a ∈ rows, ∀ i ∉ J, a i = 0) : ∀ i ∈ J, d i = 0 := by
  induction J generalizing rows with
  | nil => simp
  | cons i J IH =>
    cases hp : rows.find? (fun a => a i != 0) with
    | none => simp [pivots,hp] at ok
    | some p =>
      have hpm := List.mem_of_find?_eq_some hp
      have hpi : p i ≠ 0 := by simpa using List.find?_some hp
      have sub := IH (rows.map (eliminate i p)) (by simpa [pivots,hp] using ok)
        (by intro a ha; obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ha; exact elim_zero (orth p hpm) (orth u hu))
        (by intro a ha j hj; obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ha
            by_cases he : j = i
            · subst j; simp [eliminate,mul_comm]
            · have hnot : j ∉ i::J := by simp [he,hj];
              simp [eliminate,supp u hu j hnot,supp p hpm j hnot])
      have hsum := orth p hpm
      rw [lin_apply, Finset.sum_eq_single i] at hsum
      · intro j hj
        rcases List.mem_cons.mp hj with rfl|hj
        · exact (mul_eq_zero.mp hsum).resolve_left (by exact_mod_cast hpi)
        · exact sub j hj
      · intro j _ hj
        by_cases h : j ∈ J
        · simp [sub j h]
        · simp [supp p hpm j (by simp [hj,h])]
      · simp

variable {m : ℕ}

def matrix (a : Fin m → Row) : E6 →ₗ[ℝ] (Fin m → ℝ) := LinearMap.pi fun i => lin (a i)

def offsets (b : Fin m → ℤ) : Fin m → ℝ := fun i => b i

def okVertex (a : Fin m → Row) (b : Fin m → ℤ) (p : Row) : Bool :=
  decide (∀ i, dotZ (a i) p ≤ b i) && pivots (List.finRange 6)
    (((List.finRange m).filter (fun i => dotZ (a i) p == b i)).map a)

/-- A checked feasible point with six independent tight equations is a real extreme point. -/
theorem checkedVertex {a : Fin m → Row} {b : Fin m → ℤ} {p : Row} (ok : okVertex a b p = true) :
    liftZ p ∈ (body (matrix a) (offsets b)).extremePoints ℝ := by
  simp only [okVertex,Bool.and_eq_true,decide_eq_true_eq] at ok
  refine ⟨fun i => ?_,fun x hx y hy ⟨u,v,hu,hv,huv,he⟩ => ?_⟩
  · change lin (a i) (liftZ p) ≤ (b i : ℝ); rw [lin_lift]; exact_mod_cast ok.1 i
  · let rows := ((List.finRange m).filter (fun i => dotZ (a i) p == b i)).map a
    have hzero (q : Row) (hq : q ∈ rows) : lin q (x-liftZ p) = 0 := by
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hq
      have ht : dotZ (a i) p = b i := by simpa using (List.mem_filter.mp hi).2
      have ho := congrArg (lin (a i)) he
      rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,lin_lift,ht] at ho
      have h₁ : lin (a i) x ≤ (b i : ℝ) := hx i
      have h₂ : lin (a i) y ≤ (b i : ℝ) := hy i
      have h₃ : lin (a i) x = (b i : ℝ) := by
        apply h₁.antisymm; by_contra! hlt
        nlinarith only [ho, mul_lt_mul_of_pos_left hlt hu, mul_le_mul_of_nonneg_left h₂ hv.le,congrArg (fun t : ℝ => t * b i) huv]
      simp [map_sub,h₃,lin_lift,ht]
    have H := pins (List.finRange 6) rows (x-liftZ p) ok.2 hzero (by simp)
    exact sub_eq_zero.mp (funext fun i => H i (by simp))

theorem certifiedCount {a : Fin m → Row} {b : Fin m → ℤ} (pts : Finset Row)
    (ok : ∀ p ∈ pts, okVertex a b p = true) : (pts.card : ℕ) ≤ ((body (matrix a) (offsets b)).extremePoints ℝ).encard := by
  have hi : Injective liftZ := fun x y h => funext fun i => by
    exact Int.cast_injective (α := ℝ) (congrFun h i)
  have hh := encard_le_encard_of_injOn (s := (pts : Set Row)) (f := liftZ) (fun p hp => checkedVertex (ok p hp)) hi.injOn
  simpa using hh

end Primitive6D.Example
