import Primitive6D.PairCoordinates

namespace Primitive6D
open Set Function Module Filter
open scoped Topology

/-- Every row has a boundary point where it alone is tight. In particular the row count
is not inflated by duplicated inequalities or by inequalities supporting only a lower face. -/
theorem rowFacetPoint {m : ℕ} {A : E6 →ₗ[ℝ] Vect m} {b} (h : primitive A b) (i : Fin m) :
    ∃ p, A p i = b i ∧ ∀ j, j ≠ i → A p j < b j := by
  obtain ⟨x,hx⟩ := h.1
  have strict (j : Fin m) : A x j < b j := by
    obtain ⟨v,hv,-⟩ := escape h j
    have hc : Continuous (fun t : ℝ => x + t • v) := by fun_prop
    have near : ∀ᶠ t in 𝓝 (0:ℝ), x + t • v ∈ body A b :=
      hc.continuousAt.preimage_mem_nhds (by simpa using mem_interior_iff_mem_nhds.mp hx)
    obtain ⟨t,hmem,ht⟩ := ((near.filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin : Ioi (0:ℝ) ∈ 𝓝[>] 0)).exists
    have hle : A x j + t * A v j ≤ b j := by simpa using hmem j
    exact lt_of_lt_of_le (lt_add_of_pos_right _ (mul_pos ht hv)) hle
  obtain ⟨v,hv,hother⟩ := escape h i
  let t := (b i - A x i) / A v i
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr (strict i).le) hv.le
  refine ⟨x + t • v, ?_, fun j hj => ?_⟩
  · simp [t, div_mul_cancel₀ _ hv.ne']
  · simpa using (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos ht (hother j hj))).trans_lt (strict j)

/-- At twelve facets the six paired slack totals are all constant. Nonempty interior
makes every interval nondegenerate, so their product is an affine image of the unit cube. -/
theorem twelveCube {A : E6 →ₗ[ℝ] Vect 12} {b} (hp : primitive A b) : isAffineCube (body A b) := by
  classical
  obtain ⟨w,f,hf⟩ := pairCoordinates (k := 6) (r := 0) rfl rfl hp
  let proj : PairParam 6 0 →ₗ[ℝ] E6 := LinearMap.snd ..
  let p : PairParam 6 0 ≃ₗ[ℝ] E6 := LinearEquiv.ofBijective proj
    ⟨fun _ _ h => Prod.ext (Subsingleton.elim ..) h,fun y => ⟨(0,y),rfl⟩⟩
  let g := f.trans p.toAffineEquiv
  let v : E6 := fun i => w i 0
  have iffbox (x : E6) : x ∈ body A b ↔ g x ∈ Icc 0 v := by
    rw [hf]; change ((∀ j : Fin 0, _) ∧ (∀ i, (f x).2 i ∈ Icc 0 (w i (f x).1))) ↔ (0 ≤ (f x).2 ∧ (f x).2 ≤ v)
    have h0 : (f x).1 = 0 := Subsingleton.elim ..
    simp only [h0, IsEmpty.forall_iff, true_and, mem_Icc, forall_and]; rfl
  have him : g '' body A b = Icc 0 v := by ext y; obtain ⟨x,rfl⟩ := g.surjective y; rw [g.injective.mem_set_image,iffbox]
  let gh := (AffineEquiv.toContinuousAffineEquiv g).toHomeomorph
  have hnt : (interior (Icc (0:E6) v)).Nonempty := by
    rw [← him, show g '' body A b = gh '' body A b from rfl, ← gh.image_interior]; exact hp.1.image _
  rw [← pi_univ_Icc,interior_pi_set finite_univ] at hnt
  obtain ⟨x,hx⟩ := hnt
  have hv (i : Fin 6) : 0 < v i := by
    have H := mem_univ_pi.mp hx i; rw [interior_Icc] at H; exact H.1.trans H.2
  let scale : E6 →ₗ[ℝ] E6 := LinearMap.pi fun i => v i • LinearMap.proj i
  have val (x : E6) (i : Fin 6) : scale x i = v i * x i := rfl
  have hi : Injective scale := fun x y h => funext fun i => (mul_right_inj' (hv i).ne').mp (congrFun h i)
  let e := LinearEquiv.ofInjectiveOfFinrankEq scale hi rfl
  refine ⟨e.toAffineEquiv.trans g.symm,?_⟩
  ext y; rw [iffbox]; constructor
  · intro hy
    let x : E6 := fun i => g y i / v i
    refine ⟨x,⟨fun i => div_nonneg (hy.1 i) (hv i).le,fun i => (div_le_one (hv i)).mpr (hy.2 i)⟩,?_⟩
    apply g.injective
    change g (g.symm (e x)) = g y; rw [g.apply_symm_apply]; ext i
    change v i * (g y i / v i) = g y i; field_simp [(hv i).ne']
  · rintro ⟨x,hx,rfl⟩
    change g (g.symm (e x)) ∈ Icc 0 v; rw [g.apply_symm_apply]
    exact ⟨fun i => mul_nonneg (hv i).le (hx.1 i), fun i => (mul_le_mul_of_nonneg_left (hx.2 i) (hv i).le).trans_eq (mul_one _)⟩

/-- No recession directions force at least seven rows. The `m-6` basis columns of the
quotient diagram each need two distinct rows, so `2*(m-6) ≤ m`, or `m ≤ 12`. -/
theorem primitiveFacetRange {m : ℕ} {A : E6 →ₗ[ℝ] Vect m} {b} (h : primitive A b) :
    7 ≤ m ∧ m ≤ 12 := by
  have inj : Injective A := by
    apply (injective_iff_map_eq_zero' A).mpr
    intro x; constructor
    · intro hx; exact noEscape h (by simp [hx])
    · rintro rfl; exact map_zero A
  have hm := LinearMap.finrank_le_finrank_of_injective inj
  change finrank ℝ (Fin 6 → ℝ) ≤ finrank ℝ (Fin m → ℝ) at hm
  simp only [finrank_fin_fun] at hm
  have h7 : 7 ≤ m := by
    by_contra! h6
    have he : m=6 := by omega
    subst m
    obtain ⟨x,hx⟩ := (LinearEquiv.ofInjectiveOfFinrankEq A inj rfl).surjective (-1)
    change A x = -1 at hx
    have hx0 := noEscape h (v := x) (fun i => by simp [hx])
    have H := congrFun hx 0; simp [hx0] at H
  obtain ⟨D⟩ := hasDiagram (k := m-6) (by omega) h
  obtain ⟨_,j,hj,_⟩ := pairedBasis D
  have hc := Fintype.card_le_of_injective j hj
  simp only [Fintype.card_prod,Fintype.card_fin,Fintype.card_bool] at hc
  exact ⟨h7, by omega⟩

/-- Excluding affine cubes removes the endpoint twelve, not any of the smaller row counts. -/
theorem noncubeRange {m : ℕ} {A : E6 →ₗ[ℝ] Vect m} {b} (h : primitive A b) (hn : ¬ isAffineCube (body A b)) :
    7 ≤ m ∧ m ≤ 11 := by
  obtain ⟨lo,hi⟩ := primitiveFacetRange h
  refine ⟨lo,?_⟩; by_contra! high
  have he : m = 12 := by omega
  subst m; exact hn (twelveCube h)

end Primitive6D
