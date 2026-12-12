module
public import Fuglede.Integral
public import Fuglede.Orientation

@[expose] public section
namespace Independent
open Finset FugledeCyclic Matrix
open scoped MatrixOrder ComplexOrder

variable {h p s : ℕ} [NeZero h]
variable {U V : Finset (ZMod h)}

def Whole (s : ℕ) (U : Finset (ZMod h)) : Prop :=
  ∀ x ∈ U, ∀ y : ZMod h, red s y = red s x → y ∈ U

theorem Whole.sub (hu : Whole s U) {x} (hx : x ∈ U) : fiber univ s x ⊆ U :=
  fun y hy => hu x hx y (mem_filter.mp hy).2

omit [NeZero h] in
theorem Whole.restrict {d : ℕ} (hu : Whole s U) (hd : d ∣ s) (a : ZMod d) :
    Whole s (U.filter (fun z => red d z = a)) := by
  intro x hx y hxy
  obtain ⟨hx,hx'⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨hu x hx y hxy,
    ((red_eq_iff ..).mpr (((red_eq_iff ..).mp hxy).of_dvd hd)).trans hx'⟩

theorem Whole.dvd (he : h = p*s) (hu : Whole s U) : p ∣ U.card := by
  have : NeZero s := ⟨right_ne_zero_of_mul (he ▸ NeZero.ne h : p*s ≠ 0)⟩
  rw [card_eq_sum_card_fiberwise (f := red s) (t := U.image (red s))
    (fun x hx => mem_image_of_mem _ hx)]
  apply Finset.dvd_sum
  intro i hi
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
  have hf : U.filter (fun y => red s y = red s x) = fiber univ s x := by
    ext y
    simp only [fiber,mem_filter,mem_univ,true_and]
    exact and_iff_right_of_imp (hu x hx y)
  rw [hf,box_size he]

theorem step_order (he : h = p*s) : addOrderOf (s : ZMod h) = p := by
  have hp := Nat.pos_of_mul_pos_right (he ▸ NeZero.pos h : 0 < p*s)
  have ho := order_div (show p ∣ h from ⟨s,he⟩)
  rwa [show h/p=s by rw [he,Nat.mul_div_cancel_left _ hp]] at ho

theorem line_sum (he : h = p*s) (x : ZMod h) (f : ZMod h → ℂ) :
    ∑ y ∈ fiber univ s x, f y = ∑ l ∈ range p, f (x + l • (s : ZMod h)) := by
  let g := fun l : ℕ => x + l • (s : ZMod h)
  have hd : s ∣ h := by rw [he]; exact dvd_mul_left ..
  have hdp : p ∣ h := ⟨_,he⟩
  have hi : Set.InjOn g ↑(range p) := by
    intro i hi j hj hij
    have h1 : (i : ZMod h)*(s : ZMod h) = (j : ZMod h)*(s : ZMod h) := by
      simpa only [g,add_right_inj,nsmul_eq_mul] using hij
    have hv := (order_mod (step_order he) (a := (i : ZMod h)) (b := (j : ZMod h))).mp
      (by rw [sub_mul,sub_eq_zero]; exact h1)
    rw [red_cast hdp,red_cast hdp,ZMod.natCast_eq_natCast_iff] at hv
    rwa [Nat.ModEq,Nat.mod_eq_of_lt (mem_range.mp hi),Nat.mod_eq_of_lt (mem_range.mp hj)] at hv
  have hbot : (range p).image g = fiber univ s x := by
    apply eq_of_subset_of_card_le
    · intro y hy
      obtain ⟨l,_,rfl⟩ := mem_image.mp hy
      apply mem_filter.mpr
      refine ⟨mem_univ _,?_⟩
      simp only [g,red_eq hd,map_add,map_nsmul,map_natCast,ZMod.natCast_self,smul_zero,add_zero]
    · rw [box_size he,card_image_of_injOn hi,card_range]
  rw [← hbot,sum_image hi]

noncomputable def kernel (U V : Finset (ZMod h)) : Matrix U U ℂ :=
  ∑ z ∈ V, atomGram (fun x : U => x.val) z

omit [NeZero h] in
theorem kernel_entry (U V : Finset (ZMod h)) (x y : U) :
    kernel U V x y = coeff V (x.val-y.val) := by
  rw [kernel,Matrix.sum_apply]
  rfl

theorem kernel_diag (U V : Finset (ZMod h)) (x : U) :
    kernel U V x x = (V.card : ℂ) := by simp [kernel_entry,coeff]

theorem kernel_trace (U V : Finset (ZMod h)) :
    (kernel U V).trace = (↑(U.card * V.card) : ℂ) := by
  simp [Matrix.trace, kernel_diag]

theorem kernel_pos (U V : Finset (ZMod h)) : (kernel U V).PosSemidef :=
  Matrix.nonneg_iff_posSemidef.mp (sum_nonneg fun z _ => (atom_psd _ z).nonneg)

noncomputable def lineOp (s : ℕ) (U : Finset (ZMod h)) (a : ZMod h) : Matrix U U ℂ :=
  Matrix.of fun x y => if red s x.val = red s y.val then charPair h a (x.val-y.val) else 0

theorem line_hermitian (s : ℕ) (U : Finset (ZMod h)) (a : ZMod h) :
    (lineOp s U a)ᴴ = lineOp s U a := by
  ext x y
  by_cases he : red s x.val = red s y.val
  · simp only [lineOp,Matrix.conjTranspose_apply,Matrix.of_apply,he,↓reduceIte,
      charPair_sub,star_mul,star_star]
  · simp only [lineOp,Matrix.conjTranspose_apply,Matrix.of_apply,he,Ne.symm he,↓reduceIte,star_zero]

theorem line_atom (he : h = p*s) (hu : Whole s U) (a b : ZMod h) :
    let V := atomGram (fun x : U => x.val) b
    lineOp s U a * V = if red p b = red p a then (p : ℂ) • V else 0 := by
  intro V
  ext x y
  let f := fun z => charPair h a (x.val-z) * charPair h b (z-y.val)
  have hf : (lineOp s U a * V) x y = ∑ z ∈ fiber univ s x.val, f z := by
    have heq : U.filter (fun z => red s x.val = red s z) = fiber univ s x.val := by
      ext z
      simp only [fiber,mem_filter,mem_univ,true_and]
      exact ⟨fun h => h.2.symm,fun h => ⟨hu _ x.property z h,h.symm⟩⟩
    rw [Matrix.mul_apply,← heq,sum_filter,← sum_coe_sort U]
    simp only [V,f,lineOp,atomGram,Matrix.of_apply,ite_mul,zero_mul]
  have ht (l : ℕ) : f (x.val + l • (s : ZMod h)) =
      charPair h (b-a) (l • (s : ZMod h)) * V x y := by
    simp only [f,V,atomGram,Matrix.of_apply,charPair_std,← AddChar.map_add_eq_mul]
    congr 1
    ring
  rw [hf,line_sum he]
  simp only [ht,← sum_mul,char_orth_order (step_order he)]
  split <;> simp

theorem line_square (he : h = p*s) (hu : Whole s U) (a : ZMod h) :
    lineOp s U a * lineOp s U a = (p : ℂ) • lineOp s U a := by
  let V := atomGram (fun x : U => x.val) a
  let Z := lineOp s U a
  have hz : Z*V = (p : ℂ) • V := by
    simpa only [ite_true] using line_atom he hu a a
  ext x y
  by_cases hxy : red s x.val = red s y.val
  · have hxy' : (Z*Z) x y = (Z*V) x y := by
      rw [Matrix.mul_apply,Matrix.mul_apply]
      refine sum_congr rfl fun z _ => ?_
      by_cases h : red s z.val = red s y.val
      · rw [show Z z y = V z y by simp only [Z,V,lineOp,atomGram,Matrix.of_apply,h,↓reduceIte]]
      · simp only [Z,lineOp,Matrix.of_apply,hxy,h,Ne.symm h,↓reduceIte,zero_mul,mul_zero]
    change (Z*Z) x y = _
    rw [hxy',hz,Matrix.smul_apply,Matrix.smul_apply]
    simp only [V,lineOp,atomGram,Matrix.of_apply,hxy,↓reduceIte]
  · rw [Matrix.mul_apply,Matrix.smul_apply]
    simp only [lineOp,Matrix.of_apply,hxy,↓reduceIte,smul_zero]
    apply sum_eq_zero
    intro z _
    by_cases h1 : red s x.val = red s z.val
    · have h2 : red s z.val ≠ red s y.val := h1 ▸ hxy
      simp [h2]
    · simp [h1]

def sectionAt (p : ℕ) (V : Finset (ZMod h)) (a : ZMod h) :=
  V.filter (fun z => red p z = red p a)

theorem line_left (he : h = p*s) (hu : Whole s U) (V : Finset (ZMod h)) (a : ZMod h) :
    lineOp s U a * kernel U V = (p : ℂ) • kernel U (sectionAt p V a) := by
  simp only [kernel,Matrix.mul_sum,line_atom he hu,sectionAt,sum_filter,Finset.smul_sum,smul_ite,
    smul_zero]

theorem line_right (he : h = p*s) (hu : Whole s U) (V : Finset (ZMod h)) (a : ZMod h) :
    kernel U V * lineOp s U a = (p : ℂ) • kernel U (sectionAt p V a) := by
  have hh := congrArg Matrix.conjTranspose (line_left he hu V a)
  rwa [Matrix.conjTranspose_mul,(kernel_pos _ _).isHermitian.eq,line_hermitian,
    Matrix.conjTranspose_smul,star_natCast,(kernel_pos _ _).isHermitian.eq] at hh

end Independent
