module
public import Fuglede.Digits

@[expose] public section
namespace Independent
open Finset FugledeCyclic
open scoped Matrix MatrixOrder ComplexOrder

variable {N r h b : ℕ} [NeZero N] [NeZero h] [NeZero r] {A B : Finset (ZMod N)}

/-- Vanishing on each separate low digit class of B after deleting
the prime-square phase, for points in distinct low digit classes of A. -/
def Free (h r : ℕ) (A B : Finset (ZMod N)) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, red r x ≠ red r y → ∀ w : ZMod N,
    ∑ z ∈ fiber B r w, charPair h (red h z) (red h x - red h y) = 0

omit [NeZero r] in
theorem proj_one_side (hs : IsSpectralPair N A B) (ho : OrthRed h B A) : Projects h A B := by
  let W := restrictedFourier (fun x : A => red h x.val) (fun y : B => red h y.val)
  have hrow (x y : A) : (W * Wᴴ) x y =
      ∑ z ∈ B, charPair h (red h z) (red h x.val - red h y.val) := by
    rw [Matrix.mul_apply,← sum_coe_sort B]
    refine sum_congr rfl fun z _ => ?_
    rw [charPair_sub, charPair_comm (red h z.val) (red h x.val),
      charPair_comm (red h z.val) (red h y.val)]
    rfl
  have hh : W * Wᴴ = (B.card : ℂ) • (1 : Matrix A A ℂ) := by
    ext x y
    rw [hrow,Matrix.smul_apply,Matrix.one_apply]
    by_cases he : x = y
    · subst y; simp
    · rw [ho _ x.property _ y.property (fun h => he (Subtype.ext h))]
      simp [he]
  have hc := (gram_comm W (by simpa using hs.2.1)
    (Nat.cast_ne_zero.mpr (card_pos.mpr hs.symm.1).ne')).mpr hh
  refine Projects.of_orth hs ?_ ho
  intro x hx y hy hne
  have hne' : (⟨y,hy⟩ : B) ≠ ⟨x,hx⟩ := fun e => hne (congrArg Subtype.val e.symm)
  have he : (Wᴴ * W) ⟨y,hy⟩ ⟨x,hx⟩ =
      ∑ z ∈ A, charPair h (red h z) (red h x - red h y) := by
    rw [Matrix.mul_apply,← sum_coe_sort A]
    refine sum_congr rfl fun z _ => ?_
    rw [charPair_sub,mul_comm]; rfl
  rw [← he,hc,Matrix.smul_apply,Matrix.one_apply,ite_eq_right hne',smul_zero]

theorem free_of_small (hr : r.Prime) (he : N = h*r^2) (hc : r.Coprime h)
    (hs : IsSpectralPair N A B) (hl : ¬ Low r A) (hm : Mult h A b) (hb : 0 < b)
    (hg : b*h < (r-1)*A.card) : Free h r A B := by
  intro x hx y hy hne w
  have h1 : Mult h (fiber B (r^1) w) 1 := by
    rw [pow_one]; exact mult_one (low_inj hr he hc hs.symm hl w)
  have hsum := gap_step (j := 1) hr he hc (by decide) hs.symm h1 hm hb
    (by rwa [one_mul]) ⟨x,hx⟩ ⟨y,hy⟩
  have hne' : r^1 • (h • (x-y)) ≠ 0 := by
    rw [ne_eq,block_iff hr he (by decide : 1 ≤ 2)]
    change red (r^1) x ≠ red (r^1) y
    rwa [pow_one]
  have h0 := top_zero he (x-y)
  change ∑ t : ZMod r, piece B r 2 h (1+1) (child (r^1) w t) (x-y) =
    piece B r 2 h 1 w (x-y) at hsum
  simp only [piece,h0,hne',↓reduceIte] at hsum
  have hd : r^1*r ∣ N := by rw [← pow_succ,he]; exact dvd_mul_left ..
  rw [pow_succ r 1, fiber_children hd (pow_pos hr.pos 1)] at hsum
  rw [← pow_succ r 1,pow_one] at hsum
  simpa only [charPair_red (he.trans (mul_comm ..)),
    red_sub (show h ∣ N from ⟨_,he⟩)] using hsum

omit [NeZero r] in
theorem Free.inj (hr : r.Prime) (he : N = h*r^2) (hc : r.Coprime h)
    (hs : IsSpectralPair N A B) (hl : ¬ Low r B)
    (hf : Free h r A B) : Set.InjOn (red (N := N) h) ↑A := by
  intro x hx y hy hxy
  by_cases hh : red r x = red r y
  · exact low_inj hr he hc hs hl x (mem_filter.mpr ⟨hx,rfl⟩)
      (mem_filter.mpr ⟨hy,hh.symm⟩) hxy
  obtain ⟨w,hw⟩ := hs.symm.1
  have hn : (fiber B r w).Nonempty := ⟨w,mem_filter.mpr ⟨hw,rfl⟩⟩
  have hh' := hf x hx y hy hh w
  rw [hxy,sub_self] at hh'
  exact ((Nat.cast_ne_zero (R := ℂ)).mpr (card_pos.mpr hn).ne' (by simpa using hh')).elim

omit [NeZero r] in
theorem cross_same_low (hr : r.Prime) (he : N = h*r^2) (hc : r.Coprime h)
    (hs : IsSpectralPair N A B) 
    {x y : ZMod N} (hx : x ∈ A) (hy : y ∈ A) (hne : red (r^2) x ≠ red (r^2) y)
    (hlow : red r x = red r y) (w v : ZMod N) :
    ∑ z ∈ fiber B r w, charPair h (red h z) (red h x - red h y) =
    ∑ z ∈ fiber B r v, charPair h (red h z) (red h x - red h y) := by
  have hne' : x ≠ y := fun e => hne (congrArg _ e)
  have hd : r ∣ N := (dvd_pow_self r (by decide : 2 ≠ 0)).trans
    (show r^2 ∣ N by rw [he]; exact dvd_mul_left ..)
  have hm : h • (x-y) ≠ 0 := by
    have hh := mt (block_iff hr he (by decide : 0 ≤ 2) x y).mp hne
    simpa using hh
  have hn : r • (h • (x-y)) = 0 := by
    have hh := block_iff hr he (by decide : 1 ≤ 2) x y
    simpa only [pow_one,show 2-1=1 by rfl] using hh.mpr (by change red (r^1) x = red (r^1) y; rwa [pow_one])
  have hmo : addOrderOf (h • (x-y)) = r*1 := by
    rw [mul_one]
    exact ((Nat.dvd_prime hr).mp (addOrderOf_dvd_iff_nsmul_eq_zero.mpr hn)).resolve_left
      (fun ho => hm (by simpa using addOrderOf_dvd_iff_nsmul_eq_zero.mp (dvd_of_eq ho)))
  have hh := weighted_child hr he hc (by decide) (hs.symm.2.2 x hx y hy hne') hmo
    (show red 1 w = red 1 v from Subsingleton.elim _ _)
  simpa only [mul_one,charPair_red (he.trans (mul_comm ..)),
    red_sub (show h ∣ N from ⟨_,he⟩)] using hh

omit [NeZero r] in
theorem cross_free (hr : r.Prime) (he : N = h*r^2) (hc : r.Coprime h)
    (hs : IsSpectralPair N A B) (hf : Free h r A B)
    {x y : ZMod N} (hx : x ∈ A) (hy : y ∈ A) (hne : red (r^2) x ≠ red (r^2) y)
    (w v : ZMod N) :
    ∑ z ∈ fiber B r w, charPair h (red h z) (red h x - red h y) =
    ∑ z ∈ fiber B r v, charPair h (red h z) (red h x - red h y) := by
  by_cases hlow : red r x = red r y
  case neg => rw [hf x hx y hy hlow w,hf x hx y hy hlow v]
  exact cross_same_low hr he hc hs hx hy hne hlow w v

theorem same_low_empty (hr : r.Prime) (he : N = h*r^2) (hc : r.Coprime h)
    (hs : IsSpectralPair N A B) (hem : ∃ w, fiber B r w = ∅)
    {x y : ZMod N} (hx : x ∈ A) (hy : y ∈ A) (hne : x ≠ y)
    (hxy : red r x = red r y) :
    ∑ z ∈ B, charPair N z (r^2 • (x-y)) = 0 := by
  by_cases ht : red (r^2) x = red (r^2) y
  · have hz := (block_iff hr he (by decide : 0 ≤ 2) x y).mpr ht
    rw [pow_zero,one_smul] at hz
    have hu := vanish_twist hr he hc (by decide) hr.not_dvd_one (hs.symm.2.2 x hx y hy hne)
    simpa only [hz,one_smul,add_zero] using hu
  obtain ⟨w,hw⟩ := hem
  have hd : r ∣ N := (dvd_pow_self r (by decide : 2 ≠ 0)).trans
    (show r^2 ∣ N by rw [he]; exact dvd_mul_left ..)
  rw [← sum_fiberwise B (red r)]
  apply sum_eq_zero
  intro t _
  have hh := cross_same_low hr he hc hs hx hy ht hxy (t.val : ZMod N) w
  rw [hw,sum_empty] at hh
  simpa only [fiber,red_cast hd,ZMod.natCast_zmod_val,charPair_red (he.trans (mul_comm ..)),
    red_sub (show h ∣ N from ⟨_,he⟩)] using hh

theorem project_empty_low (hr : r.Prime) (he : N = h*r^2) (hc : r.Coprime h)
    (hs : IsSpectralPair N A B) (hf : Free h r A B)
    (hem : ∃ w, fiber B r w = ∅) : Projects h A B := by
  apply proj_one_side hs
  intro x hx y hy hne
  by_cases hxy : red (r^2) x = red (r^2) y
  · have hz := (block_iff hr he (by decide : 0 ≤ 2) x y).mpr hxy
    rw [pow_zero,one_smul] at hz
    have hh := vanish_twist hr he hc (by decide) hr.not_dvd_one (hs.symm.2.2 x hx y hy hne)
    simpa only [one_smul,hz,add_zero,charPair_red (he.trans (mul_comm ..)),
      red_sub (show h ∣ N from ⟨_,he⟩)] using hh
  obtain ⟨w,hw⟩ := hem
  have hd : r ∣ N := (dvd_pow_self r (by decide : 2 ≠ 0)).trans
    (show r^2 ∣ N by rw [he]; exact dvd_mul_left ..)
  rw [← sum_fiberwise B (red r)]
  apply sum_eq_zero
  intro t _
  have ht := cross_free hr he hc hs hf hx hy hxy (t.val : ZMod N) w
  rw [hw,sum_empty] at ht
  simpa only [fiber,red_cast hd,ZMod.natCast_zmod_val] using ht

theorem free_of_missing (hr : r.Prime) (hr2 : 2 < r) (he : N = h*r^2)
    (hc : r.Coprime h) (hs : IsSpectralPair N A B) (hem : ∃ w, fiber A r w = ∅) :
    Free h r A B := by
  intro x hx y hy hne w
  let U := fiber B (r^1) w
  let W := strip h A U
  have hd : h ∣ N := ⟨_,he⟩
  have hcol : Wᴴ * W = (A.card : ℂ) • 1 := by
    ext i k
    rw [Matrix.mul_apply, Matrix.smul_apply,Matrix.one_apply]
    have hf (z : A) : Wᴴ i z * W z k =
        charPair N z.val (r^2 • (k.val-i.val)) := by
      rw [charPair_red (he.trans (mul_comm ..)),red_sub hd,charPair_sub,mul_comm]
      rfl
    simp only [hf]
    by_cases hik : i = k
    · subst k; simp
    rw [ite_eq_right hik,smul_zero, sum_coe_sort A
      (fun z => charPair N z (r^2 • (k.val-i.val)))]
    have heq := (mem_filter.mp k.property).2.trans (mem_filter.mp i.property).2.symm
    rw [pow_one] at heq
    exact same_low_empty hr he hc hs.symm hem (mem_filter.mp k.property).1
      (mem_filter.mp i.property).1 (fun e => hik (Subtype.ext e.symm)) heq
  have heq : lowerGram h U A = W * Wᴴ := by
    ext i k
    rw [lowerGram, Matrix.of_apply, Matrix.mul_apply, ← sum_coe_sort U]
    refine sum_congr rfl fun z _ => ?_
    rw [charPair_sub, charPair_comm (red h z.val) (red h i.val),
      charPair_comm (red h z.val) (red h k.val)]
    rfl
  have hh : lowerGram h U A ≤ (A.card : ℂ) • 1 := by
    rw [heq]
    exact bound_flip W (card_pos.mpr hs.1) hcol.le
  have hm : A.card < (r-1)*A.card := by
    simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right (show 1 < r-1 by omega)
      (card_pos.mpr hs.1)
  have hsum := gap_step_bound (j := 1) (w := w) hr he hc (by decide)
    hs.symm hh hm ⟨x,hx⟩ ⟨y,hy⟩
  have hne' : r^1 • (h • (x-y)) ≠ 0 := by
    rw [ne_eq,block_iff hr he (by decide : 1 ≤ 2)]
    change red (r^1) x ≠ red (r^1) y
    rwa [pow_one]
  have h0 := top_zero he (x-y)
  change ∑ t : ZMod r, piece B r 2 h (1+1) (child (r^1) w t) (x-y) =
    piece B r 2 h 1 w (x-y) at hsum
  simp only [piece,h0,hne',↓reduceIte] at hsum
  have hd : r^1*r ∣ N := by rw [← pow_succ,he]; exact dvd_mul_left ..
  rw [pow_succ r 1, fiber_children hd (pow_pos hr.pos 1)] at hsum
  rw [← pow_succ r 1,pow_one] at hsum
  simpa only [charPair_red (he.trans (mul_comm ..)),
    red_sub (show h ∣ N from ⟨_,he⟩)] using hsum

end Independent
