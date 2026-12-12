module
public import Fuglede.MultiResidual
public import Fuglede.CubicDigit

@[expose] public section
namespace Cofactor.Cubic
open Independent FugledeCyclic Finset
open scoped Matrix
variable {N M h r n i j k : ℕ} [NeZero N] [NeZero M] [NeZero h] [NeZero r]
variable {A B : Finset (ZMod N)} {x y : ZMod N}

omit [NeZero N] [NeZero h] [NeZero r] in
theorem indexed_pair (ha : A.Nonempty) (hk : A.card = B.card)
    (f g : ZMod N → ZMod M)
    (ho : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → ∑ b ∈ B, charPair M (g b) (f x - f y) = 0) :
    Set.InjOn f ↑A ∧ Set.InjOn g ↑B ∧ IsSpectralPair M (A.image f) (B.image g) := by
  have hpos := card_pos.mpr ha
  have hpos' : 0 < B.card := hk ▸ hpos
  have hi : Set.InjOn f ↑A := by
    intro a ha b hb hab
    by_contra hne
    have hz := ho _ ha _ hb hne
    rw [hab,sub_self] at hz
    exact (Nat.cast_ne_zero (R := ℂ)).mpr (show B.card ≠ 0 from Nat.ne_of_gt hpos') (by simpa using hz)
  let W : Matrix A B ℂ := Matrix.of fun x y => charPair M (g y.val) (f x.val)
  have hrow : W*Wᴴ = (B.card : ℂ) • 1 := by
    ext a b
    have hh : (W*Wᴴ) a b = ∑ z ∈ B, charPair M (g z) (f a.val - f b.val) := by
      rw [Matrix.mul_apply,← sum_coe_sort B]
      exact sum_congr rfl fun z _ => (charPair_sub ..).symm
    rw [hh,Matrix.smul_apply,Matrix.one_apply]
    by_cases he : a=b
    · subst b; simp
    rw [ho _ a.property _ b.property (fun h => he (Subtype.ext h)),ite_eq_right he,smul_zero]
  have hcol := (gram_comm W (by simpa using hk)
    ((Nat.cast_ne_zero (R := ℂ)).mpr (Nat.ne_of_gt hpos'))).mpr hrow
  have hj : Set.InjOn g ↑B := by
    intro a ha b hb hab
    let u : B := ⟨a,ha⟩
    let v : B := ⟨b,hb⟩
    by_contra hne
    have hh : (Wᴴ*W) u u = (Wᴴ*W) u v := by
      rw [Matrix.mul_apply,Matrix.mul_apply]
      exact sum_congr rfl fun z _ => by simp only [W,u,v,Matrix.of_apply,hab]
    have huv : u ≠ v := fun h => hne (congrArg Subtype.val h)
    rw [hcol,Matrix.smul_apply,Matrix.smul_apply,Matrix.one_apply,Matrix.one_apply,
      ite_eq_left rfl,ite_eq_right huv,smul_zero,smul_eq_mul,mul_one] at hh
    exact Nat.cast_ne_zero.mpr (Nat.ne_of_gt hpos') hh
  refine ⟨hi,hj,IsSpectralPair.symm ⟨(card_pos.mp hpos').image _,
    by rw [card_image_of_injOn hj,card_image_of_injOn hi,hk],?_⟩⟩
  intro a ha b hb hne
  obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
  rw [sum_image hj]
  exact ho x hx y hy (fun e => hne (congrArg f e))

/-- A choice of a residue encoder. Only the two stated reductions matter. -/
def Encodes (h r i : ℕ) (F : ZMod N → ZMod M) : Prop :=
  ∀ z, red h (F z) = red h z ∧ red r (F z) = digit r i z

omit [NeZero N] in
theorem encoder (hm : M = h*r) (hc : r.Coprime h) (i : ℕ) :
    ∃ F : ZMod N → ZMod M, Encodes h r i F := by
  exact Classical.axiomOfChoice (fun z : ZMod N =>
    OddReduction.crt_exists hm hc.symm (red h z) (digit r i z))

def colCode (M h r j : ℕ) (b : ZMod N) : ZMod M :=
  r • (b.val : ZMod M) + h • ((digit r j b).val : ZMod M)

def rowCode (F : ZMod N → ZMod M) (g x : ZMod N) : ZMod M := F g - F (g-x)

omit [NeZero N] in
theorem encoded_char (hm : M = h*r) (j : ℕ) (b : ZMod N) (z : ZMod M) :
    charPair M (colCode M h r j b) z =
    charPair h (red h b) (red h z) * charPair r (digit r j b) (red r z) := by
  have hd : h ∣ M := ⟨_,hm⟩
  have hr : r ∣ M := by rw [hm]; exact dvd_mul_left ..
  rw [charPair_comm,colCode,charPair_add,charPair_red (hm.trans (mul_comm ..)),charPair_red hm,
    red_cast hd,red_cast hr,ZMod.natCast_zmod_val,charPair_comm (red h z),charPair_comm (red r z)]
  rfl

omit [NeZero M] [NeZero h] [NeZero r] in
theorem cancel_red {d : ℕ} (hd : d ∣ N) (g x y : ZMod N) :
    red d (g-x) = red d (g-y) ↔ red d x = red d y := by
  rw [red_sub hd,red_sub hd,sub_right_inj]

theorem collapse (hr : r.Prime) (he : N = h*r^n) (hc : r.Coprime h)
    (hm : M = h*r) (hij : i+j+1=n) (hs : IsSpectralPair N A B)
    (honly : ∀ k l, k+l+1=n → Link h r k l A B → k=i)
    {F : ZMod N → ZMod M} (hF : Encodes h r i F) (g : ZMod N) :
    Set.InjOn (rowCode F g) ↑A ∧ Set.InjOn (colCode (N := N) M h r j) ↑B ∧
    IsSpectralPair M (A.image (rowCode F g)) (B.image (colCode M h r j)) := by
  apply indexed_pair hs.1 hs.2.1
  intro x hx y hy hne
  have dh : h ∣ N := ⟨_,he⟩
  have dh' : h ∣ M := ⟨_,hm⟩
  have dr : r ∣ M := by rw [hm]; exact dvd_mul_left ..
  have hch : red h (rowCode F g x - rowCode F g y) = red h x - red h y := by
    simp only [rowCode,red_sub dh',(fun z => (hF z).1),red_sub dh]
    abel
  have hcr : red r (rowCode F g x - rowCode F g y) =
      digit r i (g-y) - digit r i (g-x) := by
    simp only [rowCode,red_sub dr,(fun z => (hF z).2)]
    abel
  simp only [encoded_char hm,hch,hcr]
  apply strip_to_digit hr he hc hij hs honly hx hy hne
  intro h0
  have h' := (cancel_red (pow_dvd he (by omega : i ≤ n)) g y x).mpr h0.symm
  have h'' := cancel_red (pow_dvd he (by omega : i+1 ≤ n)) g y x
  rw [sub_eq_zero]
  exact ⟨fun e => (h''.mp (by by_contra h; exact digit_ne h' h e)).symm,
    fun e => digit_eq (h''.mpr e.symm)⟩

end Cofactor.Cubic
