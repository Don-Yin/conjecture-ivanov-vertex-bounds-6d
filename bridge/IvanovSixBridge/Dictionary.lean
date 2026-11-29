import Primitive6D
import IvanovVertices

/-! The dictionary between the two public packages.

`Primitive6D` (six dimensions) describes a polytope by one linear map `A : E6 →ₗ[ℝ] Vect m`
and a vector `b`, asks for some interior point, and calls the number `m` of rows the number
of facets. `IvanovVertices` describes it by a set `P`, asks for the origin in the interior,
and counts facets with `IsFacet`, which mentions no row. Three things differ, and each is
settled here by a theorem, with nothing assumed and no second notion of facet:

* one linear map against a list of functionals: `body_eq_cut`, `primitive_of_Primitive`;
* some interior point against the origin: `primitive_sub_iff`, `primitive_iff_exists`,
  `isPrimitivePolytope_recentre`;
* rows against facets: `irredundant_rows`, `rows_injective`, `encard_facets_body`. A
  `primitive` system has no redundant row, so its number of rows is the number of facets of
  its body. -/
namespace IvanovSixBridge
open Set
open Primitive6D (E6 Vect body primitive isAffineCube)
open IvanovVertices.Staircase (Space cut Primitive Irredundant StrictlyFeasible
  IsPrimitivePolytope IsFacet isPrimitivePolytope_iff)

/-! ### Moving a point to the origin -/

section Translate
variable {d : ℕ}

/-- The interior of a translate is the translate of the interior. -/
theorem interior_translate (S : Set (Space d)) (c : Space d) :
    interior {x | x + c ∈ S} = {x | x + c ∈ interior S} :=
  ((Homeomorph.addRight c).preimage_interior S).symm

theorem zero_mem_interior_translate {S : Set (Space d)} {c : Space d} :
    (0 : Space d) ∈ interior {x | x + c ∈ S} ↔ c ∈ interior S := by
  rw [interior_translate]
  exact iff_of_eq (congrArg (· ∈ interior S) (zero_add c))

/-- A set is bounded exactly when its translates are. -/
theorem isBounded_translate {S : Set (Space d)} {c : Space d} :
    Bornology.IsBounded {x | x + c ∈ S} ↔ Bornology.IsBounded S := by
  constructor
  · intro h
    refine ((IsometryEquiv.addRight (-c)).isometry.antilipschitz.isBounded_preimage h).subset
      fun y hy => ?_
    show y + -c + c ∈ S
    rwa [neg_add_cancel_right]
  · exact fun h => (IsometryEquiv.addRight c).isometry.antilipschitz.isBounded_preimage h

variable {ι : Type} {a : ι → Space d →ₗ[ℝ] ℝ} {b : ι → ℝ}

/-- Moving `c` to the origin changes the right-hand side of an inequality and not its
normal. -/
theorem row_sub_iff (f : Space d →ₗ[ℝ] ℝ) (t : ℝ) (c x : Space d) :
    f x ≤ t - f c ↔ f (x + c) ≤ t := by
  rw [map_add]; exact le_sub_iff_add_le

/-- The translated system cuts out the translated set. -/
theorem cut_sub (a : ι → Space d →ₗ[ℝ] ℝ) (b : ι → ℝ) (c : Space d) :
    cut a (fun i => b i - a i c) = {x | x + c ∈ cut a b} :=
  Set.ext fun x => forall_congr' fun i => row_sub_iff (a i) (b i) c x

/-- **The origin normalisation.** The translated system is `Primitive`, with the origin in
its interior, exactly when the original system has `c` in its interior and the other two
properties. Nothing else about the system changes. -/
theorem primitive_sub_iff [Fintype ι] {c : Space d} :
    Primitive a (fun i => b i - a i c) ↔
      c ∈ interior (cut a b) ∧ Bornology.IsBounded (cut a b) ∧
        ∀ i, ¬ Bornology.IsBounded {x | ∀ j, j ≠ i → a j x ≤ b j} := by
  have hdel (i : ι) : {x : Space d | ∀ j, j ≠ i → a j x ≤ b j - a j c} =
      {x | x + c ∈ {y : Space d | ∀ j, j ≠ i → a j y ≤ b j}} :=
    Set.ext fun x => forall₂_congr fun j _ => row_sub_iff (a j) (b j) c x
  unfold Primitive
  rw [cut_sub, zero_mem_interior_translate, isBounded_translate]
  refine and_congr_right fun _ => and_congr_right fun _ => forall_congr' fun i => ?_
  rw [hdel i, isBounded_translate]

/-- A primitive polytope stays one when any of its interior points is moved to the origin. -/
theorem isPrimitivePolytope_recentre {P : Set (Space d)} (hP : IsPrimitivePolytope P)
    {c : Space d} (hc : c ∈ interior P) : IsPrimitivePolytope {x | x + c ∈ P} := by
  obtain ⟨ι, _, a, b, h, rfl⟩ := isPrimitivePolytope_iff.mp hP
  rw [← cut_sub]
  exact (primitive_sub_iff.mpr ⟨hc, h.2.1, h.2.2⟩).isPrimitivePolytope

end Translate

/-! ### One linear map against a list of functionals -/

section Rows
variable {m : ℕ}

/-- The rows of a linear map into `ℝ^m`, as the list of functionals that `cut` expects. -/
def rows (A : E6 →ₗ[ℝ] Vect m) (i : Fin m) : Space 6 →ₗ[ℝ] ℝ := (LinearMap.proj i).comp A

@[simp] theorem rows_apply (A : E6 →ₗ[ℝ] Vect m) (i : Fin m) (x : Space 6) :
    rows A i x = A x i := rfl

/-- Packing the rows again gives back the map, and conversely: nothing is lost. -/
theorem pi_rows (A : E6 →ₗ[ℝ] Vect m) : LinearMap.pi (rows A) = A := rfl

theorem rows_pi (a : Fin m → Space 6 →ₗ[ℝ] ℝ) : rows (LinearMap.pi a) = a := rfl

/-- The two packages cut out the same set from the same inequalities. -/
theorem body_eq_cut (A : E6 →ₗ[ℝ] Vect m) (b : Vect m) : body A b = cut (rows A) b := rfl

/-- `primitive` is `Primitive` up to the choice of the interior point: the six-dimensional
package asks for some interior point `c`, the other for the origin, and moving `c` to the
origin changes only the right-hand sides. -/
theorem primitive_iff_exists {A : E6 →ₗ[ℝ] Vect m} {b : Vect m} :
    primitive A b ↔ ∃ c : E6, Primitive (rows A) (fun i => b i - A c i) :=
  ⟨fun h => h.1.elim fun c hc => ⟨c, primitive_sub_iff.mpr ⟨hc, h.2.1, h.2.2⟩⟩,
    fun ⟨c, h⟩ => have h' := primitive_sub_iff.mp h; ⟨⟨c, h'.1⟩, h'.2.1, h'.2.2⟩⟩

/-- The same with the interior point named. -/
theorem primitive_recentre {A : E6 →ₗ[ℝ] Vect m} {b : Vect m} (h : primitive A b) {c : E6}
    (hc : c ∈ interior (body A b)) : Primitive (rows A) (fun i => b i - A c i) :=
  primitive_sub_iff.mpr ⟨hc, h.2.1, h.2.2⟩

/-- On the same rows the two notions differ by one clause: `Primitive` asks that the origin
be an interior point. -/
theorem Primitive_rows_iff {A : E6 →ₗ[ℝ] Vect m} {b : Vect m} :
    Primitive (rows A) b ↔ primitive A b ∧ (0 : E6) ∈ interior (body A b) :=
  ⟨fun h => ⟨⟨⟨0, h.1⟩, h.2.1, h.2.2⟩, h.1⟩, fun h => ⟨h.2, h.1.2.1, h.1.2.2⟩⟩

/-- A row of a `primitive` system does not follow from the others: without it the
intersection is unbounded, with it bounded. So the list of rows has no repetition and no
redundant inequality. -/
theorem irredundant_rows {A : E6 →ₗ[ℝ] Vect m} {b : Vect m} (h : primitive A b) :
    Irredundant (rows A) b := by
  intro i
  by_contra! hcon
  refine h.2.2 i (h.2.1.subset fun y hy j => ?_)
  by_cases hj : j = i
  · rw [hj]; exact hcon y hy
  · exact hy j hj

/-- In particular no inequality of a `primitive` system is listed twice. -/
theorem rows_injective {A : E6 →ₗ[ℝ] Vect m} {b : Vect m} (h : primitive A b) :
    Function.Injective fun i : Fin m => (rows A i, b i) := by
  intro i j hij
  by_contra hne
  obtain ⟨y, hy, hlt⟩ := irredundant_rows h i
  have hj : rows A j y ≤ b j := hy j (Ne.symm hne)
  have h1 : rows A i = rows A j := congrArg Prod.fst hij
  have h2 : b i = b j := congrArg Prod.snd hij
  rw [h1, h2] at hlt
  exact absurd hj (not_le.mpr hlt)

theorem strictlyFeasible_rows {A : E6 →ₗ[ℝ] Vect m} {b : Vect m} (h : primitive A b) :
    StrictlyFeasible (rows A) b :=
  h.1.elim fun _ hc => (irredundant_rows h).strictlyFeasible hc

/-- **Rows are facets.** The number of rows of a `primitive` system is the number of facets
of its body in the sense of `IsFacet`, a notion that names no row. No translation is needed:
facets are counted on the body itself. -/
theorem encard_facets_body {A : E6 →ₗ[ℝ] Vect m} {b : Vect m} (h : primitive A b) :
    {F : Set (Space 6) | IsFacet (body A b) F}.encard = m := by
  have key := IvanovVertices.Staircase.encard_facets (strictlyFeasible_rows h) (irredundant_rows h)
  rwa [Fintype.card_fin] at key

/-- From `IvanovVertices` to `Primitive6D`. A `Primitive` system in six dimensions, with its
rows numbered in any way, is `primitive` and has the same body. -/
theorem primitive_of_Primitive {ι : Type} [Fintype ι] {a : ι → Space 6 →ₗ[ℝ] ℝ} {b : ι → ℝ}
    (h : Primitive a b) (e : Fin m ≃ ι) :
    primitive (LinearMap.pi fun i => a (e i)) (fun i => b (e i)) ∧
      body (LinearMap.pi fun i => a (e i)) (fun i => b (e i)) = cut a b := by
  have hb : body (LinearMap.pi fun i => a (e i)) (fun i => b (e i)) = cut a b :=
    IvanovVertices.Staircase.cut_comp_equiv e
  refine ⟨⟨hb ▸ ⟨0, h.1⟩, hb ▸ h.2.1, fun i hbd => h.2.2 (e i) (hbd.subset fun x hx j hj => ?_)⟩,
    hb⟩
  exact hx (e j) fun hne => hj (e.injective hne)

/-- Every primitive polytope in six dimensions is the body of a `primitive` system, whose
number of rows is its number of facets. -/
theorem exists_primitive_of_isPrimitivePolytope {P : Set (Space 6)}
    (hP : IsPrimitivePolytope P) :
    ∃ (m : ℕ) (A : E6 →ₗ[ℝ] Vect m) (b : Vect m), primitive A b ∧ body A b = P ∧
      {F : Set (Space 6) | IsFacet P F}.encard = m := by
  obtain ⟨ι, _, a, b, h, rfl⟩ := isPrimitivePolytope_iff.mp hP
  obtain ⟨hp, hb⟩ := primitive_of_Primitive h (Fintype.equivFin ι).symm
  exact ⟨_, _, _, hp, hb, hb ▸ encard_facets_body hp⟩

end Rows

end IvanovSixBridge
