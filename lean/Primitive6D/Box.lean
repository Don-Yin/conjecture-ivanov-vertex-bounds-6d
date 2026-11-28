import Primitive6D.Challenge

namespace Primitive6D
open Set Function
abbrev Param := ℝ × (Fin 5 → ℝ)

def box (a b : Fin 5 → ℝ) : Set Param :=
  {x | 0 ≤ x.1 ∧ ∀ i, 0 ≤ x.2 i ∧ x.2 i ≤ b i - a i * x.1}

def corner (a b : Fin 5 → ℝ) (s : Fin 5 → Bool) (t : ℝ) : Param :=
  (t, fun i => if s i then b i - a i*t else 0)

/-- Within each fibre every extreme point is a corner of the five intervals. -/
private theorem extreme_corner {a b : Fin 5 → ℝ} {p : Param}
    (hp : p ∈ (box a b).extremePoints ℝ) : ∃ s, p = corner a b s p.1 := by
  classical
  obtain ⟨t,x⟩ := p
  have hx := hp.1.2
  have ends (i : Fin 5) : x i = 0 ∨ x i = b i - a i*t := by
    by_contra! h
    let d := min (x i) (b i - a i*t - x i)
    have hd : 0 < d := lt_min (lt_of_le_of_ne (hx i).1 h.1.symm)
      (sub_pos.mpr (lt_of_le_of_ne (hx i).2 h.2))
    let lo : Param := (t, update x i (x i - d))
    let hi : Param := (t, update x i (x i + d))
    have hlo : lo ∈ box a b := by
      refine ⟨hp.1.1, fun j => ?_⟩
      by_cases hji : j = i
      · subst j; simp only [lo, update_self]; exact ⟨sub_nonneg.mpr (min_le_left _ _), by linarith [(hx i).2]⟩
      · simpa [lo, update_of_ne hji] using hx j
    have hhi : hi ∈ box a b := by
      refine ⟨hp.1.1, fun j => ?_⟩
      by_cases hji : j = i
      · subst j; simp only [hi, update_self]; exact ⟨by linarith [(hx i).1], by linarith [show d ≤ _ from min_le_right (x i) (b i - a i*t - x i)]⟩
      · simpa [hi, update_of_ne hji] using hx j
    have eq := hp.2 hlo hhi (by
      refine ⟨1/2, 1/2, by norm_num, by norm_num, by norm_num, ?_⟩
      refine Prod.ext (by change (1/2:ℝ)*t + (1/2)*t = t; ring) (funext fun j => ?_)
      change (1/2:ℝ) * update x i (x i - d) j + (1/2) * update x i (x i + d) j = x j
      by_cases hji : j = i <;> simp [hji, update_of_ne] <;> ring)
    have bad := congrArg (fun (v : Param) => v.2 i) eq
    simp [lo] at bad
    linarith
  refine ⟨fun i => decide (x i ≠ 0), Prod.ext rfl (funext fun i => ?_)⟩
  rcases ends i with h|h
  · simp [corner, h]
  · by_cases hz : x i = 0 <;> simp_all [corner]

/-- Once a fibre width vanishes at the upper end, only four high/low choices remain there. -/
theorem boxBound {a b : Fin 5 → ℝ} (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (hpos : ∃ i, 0 < a i) : ((box a b).extremePoints ℝ).encard ≤ 48 := by
  classical
  let I := Finset.univ.filter (fun i => 0 < a i)
  have hI : I.Nonempty := by obtain ⟨i,hi⟩ := hpos; exact ⟨i, by simp [I,hi]⟩
  obtain ⟨k, hk, hmin⟩ := Finset.exists_min_image I (fun i => b i/a i) hI
  have hak : 0 < a k := (Finset.mem_filter.mp hk).2
  let T := b k / a k
  have hT : 0 ≤ T := div_nonneg (hb k) hak.le
  have hmax (i : Fin 5) : a i * T ≤ b i := by
    rcases (ha i).eq_or_lt with hz|h
    · simpa [← hz] using hb i
    · rw [mul_comm, ← le_div_iff₀ h]; exact hmin i (by simp [I,h])
  have heq : b k - a k*T = 0 := by dsimp [T]; field_simp; ring
  have memc (s : Fin 5 → Bool) (t : ℝ) (ht : 0 ≤ t) (hm : ∀ i, a i*t ≤ b i) : corner a b s t ∈ box a b := by
    refine ⟨ht, fun i => ?_⟩; cases h : s i <;> simp [corner,h,sub_nonneg.mpr (hm i)]
  let short (s : {i : Fin 5 // i ≠ k} → Bool) : Fin 5 → Bool := fun i => if h : i = k then false else s ⟨i,h⟩
  let labels := (Fin 5 → Bool) ⊕ ({i : Fin 5 // i ≠ k} → Bool)
  let code : labels → Param := Sum.elim (fun s => corner a b s 0) (fun s => corner a b (short s) T)
  have hc : (box a b).extremePoints ℝ ⊆ range code := by
    rintro ⟨t,x⟩ hp
    obtain ⟨s,hs⟩ := extreme_corner hp
    have ht : 0 ≤ t := hp.1.1
    have htT : t ≤ T := (le_div_iff₀ hak).2 (by have := hp.1.2 k; dsimp at this; linarith)
    have hl : corner a b s 0 ∈ box a b := memc _ _ le_rfl (by simpa using hb)
    have hr : corner a b s T ∈ box a b := memc _ _ hT hmax
    have seg : (t,x) ∈ segment ℝ (corner a b s 0) (corner a b s T) := by
      by_cases htz : T = 0
      · have ht0 : t = 0 := by linarith
        change (t,x) = corner a b s t at hs
        rw [hs, ht0]; exact left_mem_segment ..
      · have hT' := lt_of_le_of_ne hT (Ne.symm htz)
        refine ⟨1-t/T, t/T, by linarith [(div_le_one hT').2 htT], div_nonneg ht hT, by ring, ?_⟩
        calc _ = corner a b s t := by
               apply Prod.ext
               · change (1-t/T)*0+(t/T)*T=t; field_simp; ring
               · ext i; cases h : s i <;> simp [corner, h, smul_eq_mul] <;> field_simp <;> ring
             _ = _ := hs.symm
    rcases (mem_extremePoints_iff_forall_segment.mp hp).2 _ hl _ hr seg with h | h
    · exact ⟨Sum.inl s,h⟩
    · refine ⟨Sum.inr (fun i => s i), ?_⟩
      change corner a b (short (fun i => s i.val)) T = (t,x)
      rw [← h]; refine Prod.ext (by rfl) (funext fun i => ?_)
      by_cases hi : i = k
      · subst i; simp [corner, short, heq]
      · simp [corner, short, hi]
  calc ((box a b).extremePoints ℝ).encard ≤ (range code).encard := encard_le_encard hc
       _ ≤ ENat.card labels := by rw [encard, ENat.card_eq_coe_fintype_card, ENat.card_eq_coe_fintype_card]; exact_mod_cast Fintype.card_range_le code
       _ = 48 := by
         rw [ENat.card_eq_coe_fintype_card]; simp [labels, Fintype.card_subtype_compl]

end Primitive6D
