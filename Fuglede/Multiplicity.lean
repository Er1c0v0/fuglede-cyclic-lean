module
public import Fuglede.Rigidity

@[expose] public section

namespace Independent
open Matrix Finset FugledeCyclic
open scoped MatrixOrder ComplexOrder

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

theorem bound_flip (W : Matrix ι κ ℂ) {b : ℕ} (hb : 0 < b)
    (h : Wᴴ * W ≤ (b : ℂ) • (1 : Matrix κ κ ℂ)) :
    W * Wᴴ ≤ (b : ℂ) • (1 : Matrix ι ι ℂ) := by
  let X := (b : ℂ) • (1 : Matrix ι ι ℂ) - W * Wᴴ
  have hx : Xᴴ = X := by simp [X]
  have hh := (posSemidef_conjTranspose_mul_self X).add
    ((Matrix.le_iff.mp h).mul_mul_conjTranspose_same W)
  have he : Xᴴ * X + W * ((b : ℂ) • (1 : Matrix κ κ ℂ) - Wᴴ * W) * Wᴴ =
      (b : ℂ) • X := by
    rw [hx]
    unfold X
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc, smul_sub]
    abel
  rw [he] at hh
  have hi := hh.smul (show (0 : ℂ) ≤ (b : ℂ)⁻¹ from inv_nonneg.mpr (Nat.cast_nonneg _))
  rw [inv_smul_smul₀ (Nat.cast_ne_zero.mpr hb.ne')] at hi
  exact Matrix.le_iff.mpr hi

variable {N h a b : ℕ} [NeZero h]

omit [DecidableEq ι] in
theorem fourier_bound (f : ι → ZMod h) (g : κ → ZMod h)
    (hf : ∀ x, (univ.filter (fun i => f i = x)).card ≤ a)
    (hg : ∀ x, (univ.filter (fun i => g i = x)).card ≤ b) (hb : 0 < b) :
    (restrictedFourier f g)ᴴ * restrictedFourier f g ≤
      (↑(a*b*h) : ℂ) • (1 : Matrix κ κ ℂ) := by
  let W := restrictedFourier f id
  let C := selectRows g
  have he : restrictedFourier f g = W * Cᴴ := by
    ext i j
    simp [W,C,restrictedFourier,selectRows,Matrix.mul_apply,apply_ite star,mul_ite]
  have hc : C * Cᴴ ≤ (b : ℂ) • (1 : Matrix κ κ ℂ) := bound_flip C hb (selection_bound g hg)
  have hw : Wᴴ * W ≤ (↑(a*h) : ℂ) • (1 : Matrix (ZMod h) (ZMod h) ℂ) :=
    restricted_bound f id Function.injective_id hf
  have hh := psd_le_congr hw Cᴴ
  rw [conjTranspose_conjTranspose, Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul] at hh
  rw [he,Matrix.conjTranspose_mul,conjTranspose_conjTranspose]
  refine le_trans (by simpa only [Matrix.mul_assoc] using hh :
    C * Wᴴ * (W * Cᴴ) ≤ (↑(a*h) : ℂ) • (C * Cᴴ)) ?_
  have hi := (Matrix.le_iff.mp hc).smul (Nat.cast_nonneg (a*h) (α := ℂ))
  rw [smul_sub,smul_smul,← Nat.cast_mul,mul_right_comm a h b] at hi
  exact Matrix.le_iff.mpr hi

/-- Upper bound on the number of original points above one reduced point. -/
def Mult (h : ℕ) (A : Finset (ZMod N)) (d : ℕ) : Prop :=
  ∀ x : ZMod h, (A.filter (fun z => red h z = x)).card ≤ d

omit [NeZero h] in
theorem mult_one {A : Finset (ZMod N)} (hi : Set.InjOn (red (N := N) h) ↑A) :
    Mult h A 1 := by
  intro x
  apply card_le_one.mpr
  intro u hu v hv
  obtain ⟨hu,hu'⟩ := mem_filter.mp hu
  obtain ⟨hv,hv'⟩ := mem_filter.mp hv
  exact hi hu hv (hu'.trans hv'.symm)

omit [NeZero h] in
theorem Mult.sub {A U : Finset (ZMod N)} (ha : Mult h A a) (hu : U ⊆ A) (x : ZMod h) :
    (univ.filter (fun i : U => red h i.val = x)).card ≤ a := by
  refine le_trans (card_le_card_of_injOn Subtype.val ?_ (Subtype.val_injective.injOn)) (ha x)
  intro z hz
  exact mem_filter.mpr ⟨hu z.property,(mem_filter.mp hz).2⟩

variable [NeZero N] {P n j : ℕ} {A B : Finset (ZMod N)}

noncomputable def lowerGram (h : ℕ) (U B : Finset (ZMod N)) : Matrix B B ℂ :=
  Matrix.of fun x y => ∑ z ∈ U, charPair h (red h z) (red h x.val - red h y.val)

omit [NeZero N] in
theorem lowerGram_bound (ha : Mult h A a) (hb : Mult h B b) (hb' : 0 < b)
    {U : Finset (ZMod N)} (hu : U ⊆ A) :
    lowerGram h U B ≤ (↑(a*b*h) : ℂ) • (1 : Matrix B B ℂ) := by
  let f := fun z : U => red h z.val
  let g := fun z : B => -red h z.val
  have he : lowerGram h U B = (restrictedFourier f g)ᴴ * restrictedFourier f g := by
    ext x y
    rw [lowerGram, Matrix.of_apply, Matrix.mul_apply,← Finset.sum_coe_sort U]
    refine sum_congr rfl fun z _ => ?_
    have hs : red h x.val - red h y.val = g y - g x := by simp [g,sub_eq_add_neg,add_comm]
    rw [hs, charPair_sub, mul_comm]
    rfl
  rw [he]
  apply fourier_bound f g (ha.sub hu) _ hb'
  intro x
  simpa only [g, neg_eq_iff_eq_neg] using hb.sub (Subset.refl _) (-x)

end Independent
