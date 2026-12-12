module
public import Fuglede.Axis

/-! A principal submatrix preserves the common defect when its links
to the omitted rows do not depend on the label. -/
@[expose] public section
namespace Independent
open Finset Matrix FugledeCyclic
open scoped MatrixOrder ComplexOrder

variable {ι κ τ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype τ]
variable {k : ℕ} {D : τ → Matrix ι ι ℂ}

theorem Defect.section (hd : Defect k D) (e : κ → ι) (he : Function.Injective e)
    (hout : ∀ i j x y, y ∉ Set.range e → D i (e x) y = D j (e x) y ∧ D i y (e x) = D j y (e x)) :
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
      rw [(hout i j x z hz).1,(hout i j y z hz).2,sub_self]
    · exact fun _ => rfl
  linear_combination ht - hsum

namespace Sizes
variable {h p q r s : ℕ} [NeZero h] [NeZero r] {U V : Finset (ZMod h)}
variable {F G : ZMod r → Finset (ZMod h)}

omit [NeZero r] in
theorem whole_vanish (_hp : p.Prime) (he : h = p*s)
    (hu : Whole s U) {x y : ZMod h} (hxy : red p x ≠ red p y) :
    coeff U (x-y) = 0 := by
  have : NeZero s := ⟨right_ne_zero_of_mul (he ▸ NeZero.ne h : p*s ≠ 0)⟩
  have hsum : ∑ b ∈ U, charPair h b (x-y) =
      ∑ i ∈ U.image (red s), ∑ b ∈ U.filter (fun z => red s z = i), charPair h b (x-y) :=
    (sum_fiberwise_of_maps_to (fun _ hb => mem_image_of_mem _ hb) _).symm
  rw [coeff,hsum]
  apply sum_eq_zero
  intro i hi
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hi
  have hf : U.filter (fun z => red s z = red s a) = fiber univ s a := by
    ext z
    simp only [fiber,mem_filter,mem_univ,true_and]
    exact and_iff_right_of_imp (hu a ha z)
  rw [hf,line_sum he]
  have heq (l : ℕ) : charPair h (a+l • (s : ZMod h)) (x-y) =
      charPair h a (x-y) * charPair h (x-y) (l • (s : ZMod h)) := by
    rw [charPair_comm, charPair_add,charPair_comm (x-y) a]
  simp only [heq,← mul_sum,char_orth_order (step_order he),ite_eq_right hxy,mul_zero]

omit [NeZero r] in
theorem whole_off (hq : q.Prime) (he : h = q*s)
    (hw : ∀ i j, Whole s (F i \ F j)) (i j : ZMod r) {x y : ZMod h}
    (hxy : red q x ≠ red q y) : coeff (F i) (x-y) = coeff (F j) (x-y) := by
  have h1 := whole_vanish hq he (hw i j) hxy
  have h2 := whole_vanish hq he (hw j i) hxy
  have hsum (i j) : coeff (F i) (x-y) =
      coeff (F i \ F j) (x-y) + coeff (F i ∩ F j) (x-y) := by
    rw [←sdiff_inter_self_left (F i) (F j),coeff,coeff,coeff,sum_sdiff (inter_subset_left ..)]
  rw [hsum i j,hsum j i,h1,h2,inter_comm]

theorem exceptional_section (hq : q.Prime) (he : h = q*s)
    (hw : ∀ i j, Whole s (G i \ G j)) (ha : Avoid F q)
    (hp : p.Prime) (hc : p.Coprime q) (hh : h = (p*q)^2)
    (hae : Case210.Exceptional k F G) :
    ∃ i : ZMod r, ∃ a : ZMod h, let V := sectionAt q (exclusive F i) a
      V.Nonempty ∧ V.card ≤ p^2 ∧ Defect k (fun t => kernel V (G t)) ∧
        ¬ ∀ b d, kernel V (G b) = kernel V (G d) := by
  obtain ⟨i,hD,hn⟩ := hae
  let U := exclusive F i
  push Not at hn
  obtain ⟨b,d,hbd⟩ := hn
  have hex : ∃ x y : U, kernel U (G b) x y ≠ kernel U (G d) x y := by
    by_contra! h
    exact hbd (Matrix.ext h)
  obtain ⟨x,y,hxy⟩ := hex
  have hsame : red q x.val = red q y.val := by
    by_contra h
    apply hxy
    rw [kernel_entry,kernel_entry,whole_off hq he hw b d h]
  let V := sectionAt q U x.val
  have hsub : V ⊆ U := filter_subset ..
  let e := fun z : V => (⟨z.val,hsub z.property⟩ : U)
  have hi : Function.Injective e := fun _ _ h => Subtype.ext (congrArg (fun z : U => z.val) h)
  have hvx : x.val ∈ V := mem_filter.mpr ⟨x.property,rfl⟩
  have hvy : y.val ∈ V := mem_filter.mpr ⟨y.property,hsame.symm⟩
  have hker (t) : (kernel U (G t)).submatrix e e = kernel V (G t) := by
    ext z z'
    rw [Matrix.submatrix_apply,kernel_entry,kernel_entry]
  refine ⟨i,x.val,⟨_,hvx⟩,section_limit hp hq hc hh
    (fun _ hx _ hy => ha i _ (mem_filter.mp hx).1 _ (mem_filter.mp hy).1) _,?_,?_⟩
  · have hd : Defect k (fun t => (kernel U (G t)).submatrix e e) := by
      apply hD.section e hi
      intro l j u v hn
      have hne : red q (e u).val ≠ red q v.val := by
        intro h
        have h' := h.symm.trans (mem_filter.mp u.property).2
        exact hn ⟨⟨v.val,mem_filter.mpr ⟨v.property,h'⟩⟩,rfl⟩
      simp only [kernel_entry]
      exact ⟨whole_off hq he hw l j hne,whole_off hq he hw l j hne.symm⟩
    simp only [hker] at hd
    exact hd
  · intro H
    apply hxy
    have hv := (hker b).trans ((H b d).trans (hker d).symm)
    exact congrFun (congrFun hv ⟨x.val,hvx⟩) ⟨y.val,hvy⟩

end Sizes
end Independent
