module
public import Fuglede.Counts

@[expose] public section
namespace Independent
open Finset FugledeCyclic
open Polynomial

variable {N p q r h n d : ℕ} [NeZero h]

noncomputable def coeff (S : Finset (ZMod h)) (z : ZMod h) : ℂ :=
  ∑ x ∈ S, charPair h x z

def PeriodDiff (n : ℕ) (X Y : Finset (ZMod h)) : Prop :=
  ∀ z : ZMod h, ¬ addOrderOf z ∣ n → coeff X z = coeff Y z

variable {X Y : Finset (ZMod h)}
theorem coeff_inverse (X : Finset (ZMod h)) (b : ZMod h) :
    ∑ z : ZMod h, charPair h (-b) z * coeff X z = if b ∈ X then (h : ℂ) else 0 := by
  simp only [coeff,mul_sum]
  rw [sum_comm]
  have key (a : ZMod h) :
      ∑ z : ZMod h, charPair h (-b) z * charPair h a z =
        if b = a then (h : ℂ) else 0 := by
    have he (z : ZMod h) : charPair h (-b) z * charPair h a z =
        charPair h z (a-b) := by
      rw [charPair_comm (-b),charPair_comm a,← charPair_add,neg_add_eq_sub]
    simp only [he]
    by_cases ha : b = a
    · simp [ha,ZMod.card]
    · rw [ite_eq_right ha,charPair_sum _ (sub_ne_zero.mpr (Ne.symm ha))]
  simp only [key,sum_ite_eq]

theorem eq_char_of_red {u v z : ZMod h} (horder : addOrderOf z ∣ n)
    (he : red n u = red n v) : charPair h u z = charPair h v z := by
  have hd := (order_mod (z := z) rfl (a := u) (b := v)).mpr
    ((red_eq_iff ..).mpr (((red_eq_iff ..).mp he).of_dvd horder))
  rw [sub_mul,sub_eq_zero] at hd
  rw [charPair_std,charPair_std,hd]

theorem PeriodDiff.sdiff_dvd (hn : n ∣ h) (hd : PeriodDiff n X Y) {x y : ZMod h}
    (hx : x ∈ X \ Y) (heq : red n y = red n x) : y ∈ X \ Y := by
  have same (z : ZMod h) :
      charPair h (-y) z * (coeff X z - coeff Y z) =
      charPair h (-x) z * (coeff X z - coeff Y z) := by
    by_cases hz : addOrderOf z ∣ n
    · rw [eq_char_of_red hz (show red n (-y) = red n (-x) by
        simpa only [red_eq hn,map_neg] using congrArg Neg.neg heq)]
    · rw [hd z hz,sub_self,mul_zero,mul_zero]
  have hh := sum_congr (s₁ := univ) rfl (fun z _ => same z)
  obtain ⟨hx,hy⟩ := mem_sdiff.mp hx
  simp only [mul_sub,sum_sub_distrib,coeff_inverse,ite_eq_left hx,ite_eq_right hy,sub_zero] at hh
  have hnz : (h : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne _)
  apply mem_sdiff.mpr
  split_ifs at hh with ha hb
  · exact (hnz (by simpa using hh.symm)).elim
  · exact ⟨ha,hb⟩
  · have hm := congrArg Complex.re hh
    simp only [Complex.sub_re,Complex.zero_re,Complex.natCast_re] at hm
    have hpos : (0 : ℝ) < h := Nat.cast_pos.mpr (NeZero.pos h)
    linarith
  · exact (hnz (by simpa using hh.symm)).elim
theorem box_size {d : ℕ} (he : h = d*n) (x : ZMod h) :
    (fiber univ n x).card = d := by
  have hpos := Nat.pos_of_mul_pos_left (he ▸ NeZero.pos h : 0 < d*n)
  have hd : n ∣ h := by rw [he]; exact dvd_mul_left ..
  have hd' : d ∣ h := by rw [he]; exact dvd_mul_right ..
  have ho : addOrderOf (n : ZMod h) = d := by
    have hh := order_div hd'
    have hn : h / d = n := by rw [he,Nat.mul_div_cancel_left _ (Nat.pos_of_mul_pos_right
      (he ▸ NeZero.pos h : 0 < d*n))]
    rwa [hn] at hh
  apply le_antisymm (fiber_le hpos he univ (red n x))
  have : NeZero d := ⟨left_ne_zero_of_mul (he ▸ NeZero.ne h : d*n ≠ 0)⟩
  let f := fun t : ZMod d => x + (t.val : ZMod h) * (n : ZMod h)
  have hf (t : ZMod d) : f t ∈ fiber univ n x := by
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    simp only [f,red_eq hd,map_add,map_mul,map_natCast,ZMod.natCast_self,mul_zero,add_zero]
  have hi : Function.Injective f := by
    intro t u htu
    have ht := add_left_cancel htu
    have hh := (order_mod ho (a := (t.val : ZMod h)) (b := (u.val : ZMod h))).mp
      (by rw [sub_mul,sub_eq_zero]; exact ht)
    simpa only [red_cast hd',ZMod.natCast_zmod_val] using hh
  have hl := card_le_card_of_injOn (s := univ) f (fun z _ => hf z) hi.injOn
  simpa only [card_univ,ZMod.card,fiber] using hl

end Independent
