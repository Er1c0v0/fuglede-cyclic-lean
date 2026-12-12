module
public import Fuglede.SizeCap

@[expose] public section
namespace Independent.Sizes
open Finset FugledeCyclic
variable {N h c r : ℕ} [NeZero N] [NeZero h] [NeZero r] {A B : Finset (ZMod N)}

omit [NeZero h] [NeZero r] in
theorem high_box_product (g : Parameters h c r) (he : N = h*r^2)
    (hs : IsSpectralPair N A B) (hk : A.card = c*r) (ha : High r A) (hb : High r B)
    (x : ZMod N) (hx : x ∈ A) (y : ZMod N) (hy : y ∈ B) :
    c*r*r ≤ (fiber A r x).card * (fiber B r y).card := by
  have hA := balanced_card (j := 1) g.hr he (g.hc) ha x
  have hB := balanced_card (j := 1) g.hr he (g.hc) hb y
  rw [pow_one] at hA hB
  have hd := cut_dvd g.hr he (g.hc) (by decide) (j := 1)
    (by decide) hs.symm y x
  change A.card ∣ (fiber A (r^1) x).card * (fiber B (r^1) y).card at hd
  rw [pow_one,hk] at hd
  have hpos := Nat.mul_pos
    (card_pos.mpr (show (fiber A r x).Nonempty from ⟨x,mem_filter.mpr ⟨hx,rfl⟩⟩))
    (card_pos.mpr (show (fiber B r y).Nonempty from ⟨y,mem_filter.mpr ⟨hy,rfl⟩⟩))
  apply Nat.le_of_dvd hpos
  rw [mul_assoc c]
  apply (g.hrc.symm.pow_right 2 |>.of_dvd_right (dvd_of_eq (pow_two _).symm)).mul_dvd_of_dvd_of_dvd
  · exact dvd_trans (dvd_mul_right ..) hd
  · exact Nat.mul_dvd_mul ⟨_,hA⟩ ⟨_,hB⟩

omit [NeZero h] [NeZero r] in
theorem high_label_product (g : Parameters h c r) (he : N = h*r^2)
    (hs : IsSpectralPair N A B) (hk : A.card = c*r) (ha : High r A) (hb : High r B) :
    (A.image (red r)).card * (B.image (red r)).card ≤ c := by
  let I := A.image (red r)
  let J := B.image (red r)
  let a := fun t => (A.filter (fun x => red r x = t)).card
  let b := fun t => (B.filter (fun x => red r x = t)).card
  have hA : ∑ i ∈ I, a i = A.card :=
    (card_eq_sum_card_fiberwise (f := red r) (fun _ hx => mem_image_of_mem _ hx)).symm
  have hB : ∑ j ∈ J, b j = B.card :=
    (card_eq_sum_card_fiberwise (f := red r) (fun _ hx => mem_image_of_mem _ hx)).symm
  have hh : ∑ i ∈ I, ∑ j ∈ J, c*r*r ≤ ∑ i ∈ I, ∑ j ∈ J, a i*b j := by
    apply sum_le_sum
    intro i hi
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
    apply sum_le_sum
    intro j hj
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hj
    exact high_box_product g he hs hk ha hb x hx y hy
  simp only [← mul_sum,hB,← sum_mul,hA,← hs.2.1,hk,sum_const,smul_eq_mul] at hh
  rw [ show c*r*(J.card*(I.card*r)) = I.card*J.card*(c*r*r) by ac_rfl,
    show c*r*(c*r) = c*(c*r*r) by ac_rfl] at hh
  exact Nat.le_of_mul_le_mul_right hh
    (Nat.mul_pos (Nat.mul_pos (g.cp) g.hr.pos) g.hr.pos)

theorem small_low_free (g : Parameters h c r) (hcr : c < r^2) (he : N = h*r^2)
    (hs : IsSpectralPair N A B) (hb : (A.image (red r)).card^2 ≤ c) :
    Free h r A B := by
  apply free_of_missing g.hr (g.hr2) he (g.hc) hs
  by_contra! hh
  have hd : r ∣ N := (dvd_pow_self r (by decide : 2 ≠ 0)).trans
    (show r^2 ∣ N by rw [he]; exact dvd_mul_left ..)
  have hu : A.image (red r) = univ := by
    apply eq_univ_of_forall
    intro t
    obtain ⟨x,hx⟩ := hh (t.val : ZMod N)
    obtain ⟨hx,hx'⟩ := mem_filter.mp hx
    exact mem_image.mpr ⟨x,hx,by simpa only [red_cast hd,ZMod.natCast_zmod_val] using hx'⟩
  rw [hu,card_univ,ZMod.card] at hb
  exact hcr.not_ge hb

theorem free_or_free (g : Parameters h c r) (hcr : c < r^2) (hsize : h < (r-1)*(c*r)) (he : N = h*r^2)
    (hs : IsSpectralPair N A B) (hk : A.card = c*r) (hl : ¬ Low r A) (hl' : ¬ Low r B) :
    Free h r A B ∨ Free h r B A := by
  have hg : 1*h < (r-1)*A.card := by rwa [one_mul,hk]
  by_cases hB : High r B
  case neg =>
    left
    exact free_of_small g.hr he (g.hc) hs hl
      (mult_one (inj_of_empty g.hr he hs (empty_levels hl' hB))) (by decide) hg
  by_cases hA : High r A
  case neg =>
    right
    exact free_of_small g.hr he (g.hc) hs.symm hl'
      (mult_one (inj_of_empty g.hr he hs.symm (empty_levels hl hA))) (by decide)
      (by rwa [← hs.2.1])
  have hprod := high_label_product g he hs hk hA hB
  rcases le_total (A.image (red r)).card (B.image (red r)).card with hh|hh
  · left
    exact small_low_free g hcr he hs (by
      rw [pow_two]; exact (Nat.mul_le_mul_left _ hh).trans hprod)
  · right
    exact small_low_free g hcr he hs.symm (by
      rw [pow_two]; exact (Nat.mul_le_mul_right _ hh).trans hprod)

end Independent.Sizes
