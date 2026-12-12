module
public import Fuglede.Eliminate
public import Fuglede.BinaryCount

/-! A principal submatrix preserves the common defect when its links
to the omitted rows do not depend on the label. -/
@[expose] public section
namespace Independent
open Finset Matrix FugledeCyclic
open scoped MatrixOrder ComplexOrder

variable {ι κ τ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype τ]
variable {k : ℕ} {D : τ → Matrix ι ι ℂ}

theorem Defect.restrict (hd : Defect k D) (e : κ → ι) (he : Function.Injective e)
    (hout : ∀ i j x y, x ∉ Set.range e ∨ y ∉ Set.range e → D i x y = D j x y) :
    Defect k (fun t => (D t).submatrix e e) := by
  constructor
  · have hh := (Matrix.le_iff.mp hd.1).submatrix e
    change ((k : ℂ) • ((1 : Matrix ι ι ℂ).submatrix e e) - (∑ t, D t).submatrix e e).PosSemidef at hh
    rw [Matrix.submatrix_one e he] at hh
    have hsum : (∑ t, D t).submatrix e e = ∑ t, (D t).submatrix e e := by
      ext x y
      simp only [Matrix.sum_apply,Matrix.submatrix_apply]
    rw [hsum] at hh
    exact Matrix.le_iff.mpr hh
  intro i j
  ext x y
  have ht := congrFun (congrFun (hd.2 i j) (e x)) (e y)
  simp only [Matrix.sub_apply,Matrix.smul_apply,Matrix.mul_apply,Matrix.submatrix_apply] at ht ⊢
  have hsum :
      (∑ z, D i (e x) (e z) * D i (e z) (e y)) -
      (∑ z, D j (e x) (e z) * D j (e z) (e y)) =
      (∑ z, D i (e x) z * D i z (e y)) - (∑ z, D j (e x) z * D j z (e y)) := by
    rw [← sum_sub_distrib,← sum_sub_distrib]
    apply Fintype.sum_of_injective e he
    · intro z hz
      rw [hout i j _ _ (Or.inr hz),hout i j _ _ (Or.inl hz),sub_self]
    · exact fun _ => rfl
  linear_combination ht - hsum

variable {h r : ℕ} [NeZero h] [NeZero r] {X Y : ZMod r → Finset (ZMod h)}
variable {a : ZMod r} {f : ι → ZMod h} {M : ZMod r → Matrix ι ι ℂ}

omit [NeZero h] in
theorem exclusive_kernel (hc : CrossEq X Y)
    (hi : Function.Injective f) (hmem : ∀ z, f z ∈ X a) (hsur : ∀ z ∈ X a, ∃ u, f u = z)
    (he : ∀ t i j, M t i j = coeff (Y t) (f i-f j))
    (hd : Defect k M) (hm : ¬ ∀ s t, M s = M t) :
    Defect k (fun t => kernel (exclusive X a) (Y t)) ∧
      ¬ ∀ s t, kernel (exclusive X a) (Y s) = kernel (exclusive X a) (Y t) := by
  let U := exclusive X a
  choose e hv using (fun z : U => hsur z.val (mem_filter.mp z.property).1)
  have hin : Function.Injective e := by
    intro x y hxy
    exact Subtype.ext ((hv x).symm.trans ((congrArg f hxy).trans (hv y)))
  have hout (x : ι) (hx : x ∉ Set.range e) : ∃ i, i ≠ a ∧ f x ∈ X i := by
    by_contra! hh
    have hz : f x ∈ U := mem_filter.mpr ⟨hmem _,hh⟩
    exact hx ⟨⟨_,hz⟩,hi (hv ⟨_,hz⟩)⟩
  have hsame (i j : ZMod r) (x y : ι) (hxy : x ∉ Set.range e ∨ y ∉ Set.range e) :
      M i x y = M j x y := by
    rw [he,he]
    rcases hxy with hx|hy
    · obtain ⟨l,hl,hx'⟩ := hout _ hx
      exact hc l a hl _ hx' _ (hmem y) i j
    · obtain ⟨l,hl,hy'⟩ := hout _ hy
      exact hc a l hl.symm _ (hmem x) _ hy' i j
  have hker (t) : (M t).submatrix e e = kernel U (Y t) := by
    ext x y
    rw [Matrix.submatrix_apply,he,hv,hv,kernel_entry]
  constructor
  · have hr := hd.restrict e hin hsame
    simp only [hker] at hr
    exact hr
  intro heq
  apply hm
  intro i j
  ext x y
  by_cases hx : x ∈ Set.range e
  case neg => exact hsame i j _ _ (Or.inl hx)
  by_cases hy : y ∈ Set.range e
  case neg => exact hsame i j _ _ (Or.inr hy)
  obtain ⟨x,rfl⟩ := hx
  obtain ⟨y,rfl⟩ := hy
  exact congrFun (congrFun ((hker i).trans ((heq i j).trans (hker j).symm)) x) y

end Independent
