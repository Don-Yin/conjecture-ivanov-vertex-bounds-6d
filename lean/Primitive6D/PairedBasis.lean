import Primitive6D.Reduction

namespace Primitive6D
open Set Function Module
open scoped BigOperators

/-- The hull vertices span the quotient. Select a linear basis among them; deletion invariance
provides two disjoint labels for each basis point. Other hull vertices need not lie in its cone. -/
theorem pairedBasis {m k : ℕ} {A : E6 →ₗ[ℝ] Vect m} (D : Diagram (k := k) A) :
    ∃ (B : Basis (Fin k) ℝ (Vect k)) (j : Fin k × Bool → Fin m), Injective j ∧
      ∀ i u, D.g (j (i,u)) = B i := by
  classical
  let K := convexHull ℝ (range D.g)
  let V := K.extremePoints ℝ
  have hf : V.Finite := (finite_range D.g).subset extremePoints_convexHull_subset
  have hK : convexHull ℝ V = K := by
    rw [← (hf.isClosed_convexHull ℝ).closure_eq]
    exact closure_convexHull_extremePoints ((finite_range D.g).isCompact_convexHull ℝ) (convex_convexHull ..)
  have HV : Submodule.span ℝ V = ⊤ := by
    apply top_unique
    rw [← D.spans, Submodule.span_le]
    intro x hx
    apply convexHull_min (Submodule.subset_span (R := ℝ) (s := V)) (Submodule.convex _)
    rw [hK]; exact subset_convexHull ℝ _ hx
  have H := Submodule.exists_fun_fin_finrank_span_eq ℝ V
  rw [HV, finrank_top, finrank_fin_fun] at H
  obtain ⟨f,hV,hs,hi⟩ := H
  let B := basisOfTopLeSpanOfCardEqFinrank f hs.ge (by simp [Vect])
  have hB : ⇑B = f := coe_basisOfTopLeSpanOfCardEqFinrank _ _ _
  have hpair (i : Fin k) : ∃ a b, a ≠ b ∧ D.g a = f i ∧ D.g b = f i := by
    obtain ⟨a,ha⟩ := extremePoints_convexHull_subset (hV i)
    have h : f i ∈ (convexHull ℝ (D.g '' {j | j ≠ a})).extremePoints ℝ := by
      rw [D.del]; exact hV i
    obtain ⟨b,hb,hgb⟩ := extremePoints_convexHull_subset h
    exact ⟨a,b,Ne.symm hb,ha,hgb⟩
  choose a b hab ha hb using hpair
  let j : Fin k × Bool → Fin m := fun (i,u) => if u then b i else a i
  have val (i : Fin k) (u : Bool) : D.g (j (i,u)) = f i := by cases u <;> simp [j, ha, hb]
  refine ⟨B,j,?_,by simpa [hB] using val⟩
  rintro ⟨i,u⟩ ⟨j',v⟩ h
  have hij : i = j' := hi.injective ((val i u).symm.trans ((congrArg D.g h).trans (val j' v)))
  subst j'
  cases u <;> cases v
  · rfl
  · exact False.elim (hab i h)
  · exact False.elim (hab i h.symm)
  · rfl

/-- Fix the pairs first, then label the remaining columns without restrictions. -/
theorem splitBasis {m k r : ℕ} (hm : 2*k+r=m) {A : E6 →ₗ[ℝ] Vect m} (D : Diagram (k := k) A) :
    ∃ (B : Basis (Fin k) ℝ (Vect k)) (e : (Fin k × Bool) ⊕ Fin r ≃ Fin m),
      ∀ i u, D.g (e (.inl (i,u))) = B i := by
  classical
  obtain ⟨B,j,hj,hB⟩ := pairedBasis D
  let ej := Equiv.ofInjective j hj
  let C := (range j)ᶜ
  have hc : Fintype.card C = r := by
    change Fintype.card {x // x ∉ range j} = r
    rw [Fintype.card_subtype_compl, ← Fintype.card_congr ej]
    simp; omega
  let ec : Fin r ≃ C := Fintype.equivOfCardEq (by simp [hc])
  exact ⟨B,(ej.sumCongr ec).trans (Equiv.Set.sumCompl (range j)),hB⟩

end Primitive6D
