import Primitive6D.Challenge

namespace Primitive6D
open Set Function Module Filter
open scoped Topology BigOperators

/-- A bounded, nonempty intersection of halfspaces has no nonzero recession direction. -/
theorem noEscape {m : ℕ} {A : E6 →ₗ[ℝ] (Fin m → ℝ)} {b} (h : primitive A b)
    {v : E6} (hv : ∀ i, A v i ≤ 0) : v = 0 := by
  obtain ⟨x,hx'⟩ := h.1
  have hx := interior_subset hx'
  obtain ⟨B,hB⟩ := h.2.1.exists_norm_le
  by_contra hn
  have hnv := norm_pos_iff.mpr hn
  let c := (|B| + ‖x‖ + 1) / ‖v‖
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hz : x + c • v ∈ body A b := by
    intro i
    simp only [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos hc (hv i))).trans (hx i)
  have H := norm_sub_le (x + c • v) x
  rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg hc] at H
  have hcn : c * ‖v‖ = |B| + ‖x‖ + 1 := div_mul_cancel₀ _ hnv.ne'
  linarith [hB _ hz, le_abs_self B]

/-- Unboundedness after deleting a facet supplies a genuine recession vector, by compactness
of the unit sphere. No rational realization or generic-position hypothesis is imposed. -/
theorem escape {m : ℕ} {A : E6 →ₗ[ℝ] (Fin m → ℝ)} {b} (h : primitive A b) (i : Fin m) :
    ∃ v, 0 < A v i ∧ ∀ j, j ≠ i → A v j ≤ 0 := by
  classical
  have H := h.2.2 i
  rw [isBounded_iff_forall_norm_le] at H
  push Not at H
  choose x hle hx using fun n : ℕ => H (n+1 : ℝ)
  have hp (n : ℕ) : 0 < ‖x n‖ := by linarith [hx n, Nat.cast_nonneg (α := ℝ) n]
  let y (n : ℕ) := ‖x n‖⁻¹ • x n
  have hy (n : ℕ) : y n ∈ Metric.sphere (0 : E6) 1 := by
    rw [Metric.mem_sphere, dist_zero_right]; simp [y, norm_smul, (hp n).ne']
  obtain ⟨w,hw,φ,hφ,hlim⟩ := (isCompact_sphere (0 : E6) 1).tendsto_subseq hy
  have hfar : Tendsto (fun n => ‖x n‖) atTop atTop := by
    apply tendsto_atTop_mono (fun (n : ℕ) => show (n : ℝ) ≤ ‖x n‖ by linarith [hx n]) tendsto_natCast_atTop_atTop
  have hrest (j) (hji : j ≠ i) : A w j ≤ 0 := by
    have hleft := ((continuous_apply j).comp A.continuous_of_finiteDimensional).continuousAt.tendsto.comp hlim
    have hright := (tendsto_inv_atTop_zero.comp (hfar.comp hφ.tendsto_atTop)).mul_const (b j)
    simp only [zero_mul] at hright
    refine le_of_tendsto_of_tendsto' hleft hright fun n => ?_
    change A (‖x (φ n)‖⁻¹ • x (φ n)) j ≤ ‖x (φ n)‖⁻¹ * b j
    rw [map_smul]; exact mul_le_mul_of_nonneg_left (hle _ j hji) (inv_nonneg.mpr (hp _).le)
  refine ⟨w, ?_, hrest⟩
  by_contra! hn
  have hz := noEscape h (v := w) (fun j => by by_cases hj : j = i; exact hj ▸ hn; exact hrest j hj)
  simp [hz] at hw

abbrev Vect (k : ℕ) := Fin k → ℝ

/-- Normalized columns of the linear quotient by the slack directions. -/
structure Diagram {m k : ℕ} (A : E6 →ₗ[ℝ] Vect m) where
  g : Fin m → Vect k
  w : Fin m → ℝ
  pos : ∀ i, 0 < w i
  spans : Submodule.span ℝ (range g) = ⊤
  del : ∀ i, convexHull ℝ (g '' {j | j ≠ i}) = convexHull ℝ (range g)
  rel : ∀ x, ∑ i, (w i * A x i) • g i = 0
  inj : Injective A

private theorem columns {m k : ℕ} (F : Vect m →ₗ[ℝ] Vect k) (z : Vect m) :
    ∑ i, z i • F (Pi.single i 1) = F z := by
  simp_rw [← map_smul]; rw [← map_sum]; congr 1; ext j; simp [Pi.single_apply, mul_ite]

/-- Construct the normalized Gale diagram from the geometric definition, via separation. -/
theorem hasDiagram {m k : ℕ} (hm : m = k+6) {A : E6 →ₗ[ℝ] Vect m} {b} (h : primitive A b) :
    Nonempty (Diagram (k := k) A) := by
  classical
  have inj : Injective A := by
    apply (injective_iff_map_eq_zero' A).mpr
    intro x; constructor
    · intro hx; exact noEscape h (by simp [hx])
    · rintro rfl; exact map_zero A
  let Q := Vect m ⧸ A.range
  have hd : finrank ℝ Q = k := by
    have H := A.range.finrank_quotient_add_finrank
    rw [LinearMap.finrank_range_of_inj inj] at H
    change finrank ℝ Q + finrank ℝ E6 = finrank ℝ (Vect m) at H
    have he6 : finrank ℝ E6 = 6 := finrank_fin_fun ℝ
    have hem : finrank ℝ (Vect m) = m := finrank_fin_fun ℝ
    rw [he6,hem] at H; omega
  let e : Q ≃ₗ[ℝ] Vect k := LinearEquiv.ofFinrankEq _ _ (by simpa [Vect] using hd)
  let F := e.toLinearMap.comp A.range.mkQ
  let c (i : Fin m) := F (Pi.single i 1)
  have ker (z : Vect m) : F z = 0 ↔ z ∈ A.range := by
    change e (A.range.mkQ z) = 0 ↔ z ∈ A.range
    rw [EmbeddingLike.map_eq_zero_iff]; exact Submodule.Quotient.mk_eq_zero _
  have h0 : (0 : Vect k) ∉ convexHull ℝ (range c) := by
    have HE : F '' stdSimplex ℝ (Fin m) = convexHull ℝ (range c) := by
      rw [← convexHull_rangle_single_eq_stdSimplex, F.image_convexHull, ← range_comp]; rfl
    rw [← HE]; rintro ⟨z,hz,hF⟩
    obtain ⟨v,hv⟩ := (ker z).mp hF
    have hneg : -v = 0 := noEscape h (fun i => by simpa [hv] using neg_nonpos.mpr (hz.1 i))
    have hv0 : v = 0 := neg_eq_zero.mp hneg
    have hz0 : z = 0 := by simpa [hv0] using hv.symm
    have := hz.2; simp [hz0] at this
  obtain ⟨l,u,hu,hl⟩ := geometric_hahn_banach_point_closed (convex_convexHull ℝ (range c))
    ((finite_range c).isClosed_convexHull ℝ) h0
  let w (i : Fin m) := l (c i)
  have hw (i) : 0 < w i := by simpa using hu.trans (hl _ (subset_convexHull ℝ _ (mem_range_self i)))
  let g (i : Fin m) := (w i)⁻¹ • c i
  have hc (i) : w i • g i = c i := by simp [g, smul_smul, (hw i).ne']
  have sumC (z : Vect m) : ∑ i, (w i*z i) • g i = F z := by
    rw [← columns F z]; exact Finset.sum_congr rfl fun i _ => by rw [mul_comm, mul_smul, hc]
  have rel (x) : ∑ i, (w i*A x i) • g i = 0 := (sumC _).trans ((ker _).2 ⟨x,rfl⟩)
  have ones (i) : l (g i) = 1 := by simp [g, w, (hw i).ne', smul_eq_mul]
  have hs : Submodule.span ℝ (range g) = ⊤ := by
    apply top_unique; intro p _
    obtain ⟨z,hz⟩ := (e.surjective.comp A.range.mkQ_surjective) p
    change F z = p at hz
    rw [← hz, ← sumC]; exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span (mem_range_self i))
  refine ⟨⟨g,w,hw,hs,fun i => ?_,rel,inj⟩⟩
  obtain ⟨v,hv,hr⟩ := escape h i
  let d (j : Fin m) := w j*A v j
  have di : 0 < d i := mul_pos (hw i) hv
  let t := Finset.univ.erase i
  have dt (j) (hj : j ∈ t) : 0 ≤ - d j := neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (hw j).le (hr j (Finset.ne_of_mem_erase hj)))
  have he : (∑ j ∈ t, d j • g j) + d i • g i = 0 := by
    rw [Finset.sum_erase_add _ _ (Finset.mem_univ i)]; exact rel v
  have lin : ∑ j ∈ t, (-d j) • g j = d i • g i := by
    simp only [neg_smul, Finset.sum_neg_distrib]; apply neg_eq_of_add_eq_zero_left; rwa [add_comm]
  have sum : ∑ j ∈ t, -d j = d i := by
    have he' := congrArg l lin; simpa [map_sum, map_smul, ones, smul_eq_mul] using he'
  have hmem : g i ∈ convexHull ℝ (g '' {j | j ≠ i}) := by
    have hc' := t.centerMass_mem_convexHull dt (sum ▸ di)
      (z := g) (s := g '' {j | j ≠ i}) (fun j hj => ⟨j,Finset.ne_of_mem_erase hj,rfl⟩)
    rw [Finset.centerMass, sum, lin, smul_smul, inv_mul_cancel₀ di.ne', one_smul] at hc'
    exact hc'
  apply (convexHull_mono (image_subset_range ..)).antisymm
  apply convexHull_min _ (convex_convexHull ..)
  rintro y ⟨j,rfl⟩; by_cases hj : j = i
  · simpa [hj] using hmem
  · exact subset_convexHull ℝ _ ⟨j,hj,rfl⟩

end Primitive6D
