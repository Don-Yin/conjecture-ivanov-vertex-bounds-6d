import Primitive6D.Challenge

namespace Primitive6D
open Set Function Module
open scoped BigOperators

abbrev Five := Fin 5
abbrev Slots := (Five × Bool) ⊕ Unit

/-- In a spanning rank-five normalized Gale diagram, primitivity preserves the hull after
any single label is removed. Five disjoint pairs of equal columns must form a basis. -/
theorem fivePairs {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (g : Fin 11 → E) (hd : finrank ℝ E = 5)
    (hs : Submodule.span ℝ (range g) = ⊤)
    (hdel : ∀ i, convexHull ℝ (g '' {j | j ≠ i}) = convexHull ℝ (range g)) :
    ∃ (B : Basis Five ℝ E) (e : Slots ≃ Fin 11),
      (∀ i u, g (e (.inl (i, u))) = B i) ∧
      g (e (.inr ())) ∈ convexHull ℝ (range B) := by
  classical
  let K := convexHull ℝ (range g)
  let V := K.extremePoints ℝ
  have hf : V.Finite := (finite_range g).subset extremePoints_convexHull_subset
  let := hf.fintype
  have hK : convexHull ℝ V = K := by
    rw [← (hf.isClosed_convexHull ℝ).closure_eq]
    exact closure_convexHull_extremePoints ((finite_range g).isCompact_convexHull ℝ)
      (convex_convexHull ℝ _)
  have HV : Submodule.span ℝ V = ⊤ := by
    apply top_unique
    rw [← hs, Submodule.span_le]
    intro x hx
    apply convexHull_min (Submodule.subset_span (R := ℝ) (s := V)) (Submodule.convex _) 
    rw [hK]
    exact subset_convexHull ℝ _ hx
  have hlow := finrank_span_le_card (R := ℝ) V
  rw [HV, finrank_top, Set.toFinset_card, hd] at hlow
  have hpair (v : V) : ∃ a b, a ≠ b ∧ g a = v ∧ g b = v := by
    obtain ⟨a, ha⟩ := extremePoints_convexHull_subset v.property
    have h : (v : E) ∈ (convexHull ℝ (g '' {j | j ≠ a})).extremePoints ℝ := by
      rw [hdel]; exact v.property
    obtain ⟨b, hb, hgb⟩ := extremePoints_convexHull_subset h
    exact ⟨a, b, Ne.symm hb, ha, hgb⟩
  choose a b hab ha hb using hpair
  let pair : V × Bool → Fin 11 := fun (v, u) => if u then b v else a v
  have hpval (v : V) (u : Bool) : g (pair (v,u)) = v := by cases u <;> simp [pair, ha, hb]
  have hp : Injective pair := by
    rintro ⟨v,u⟩ ⟨w,t⟩ h
    have hvw : v = w := Subtype.ext <| (hpval v u).symm.trans ((congrArg g h).trans (hpval w t))
    subst w
    cases u <;> cases t
    · rfl
    · exact False.elim (hab v h)
    · exact False.elim (hab v h.symm)
    · rfl
  have hhigh := Fintype.card_le_of_injective _ hp
  simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin] at hhigh
  have hcard : Fintype.card V = 5 := by omega
  let v : Five ≃ V := Fintype.equivOfCardEq (by simpa [Five] using hcard.symm)
  let f : Five → E := fun i => v i
  have hVrange : range f = V := by
    ext x; constructor
    · rintro ⟨i,rfl⟩; exact (v i).prop
    · intro hx; exact ⟨v.symm ⟨x,hx⟩, congrArg Subtype.val (v.apply_symm_apply _)⟩
  let B := basisOfTopLeSpanOfCardEqFinrank f (by rw [hVrange, HV]) (by simp [Five, hd])
  let j : Five × Bool → Fin 11 := fun p => pair (v p.1, p.2)
  have hj : Injective j := by
    rintro ⟨i,u⟩ ⟨k,w⟩ h
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj (hp h)
    exact Prod.ext (v.injective h₁) h₂
  let ej := Equiv.ofInjective j hj
  let C := (range j)ᶜ
  have hc : Fintype.card C = 1 := by
    change Fintype.card {x // x ∉ range j} = 1
    rw [Fintype.card_subtype_compl, ← Fintype.card_congr ej]
    decide
  let ec : Unit ≃ C := Fintype.equivOfCardEq (by simp [hc])
  let e : Slots ≃ Fin 11 := (ej.sumCongr ec).trans (Equiv.Set.sumCompl (range j))
  have hB : ⇑B = f := coe_basisOfTopLeSpanOfCardEqFinrank _ _ _
  refine ⟨B, e, ?_, ?_⟩
  · intro i u; rw [hB]; exact hpval (v i) u
  · rw [hB, hVrange, hK]; exact subset_convexHull ℝ _ (mem_range_self _)

end Primitive6D
