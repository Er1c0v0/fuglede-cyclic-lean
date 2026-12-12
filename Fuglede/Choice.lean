module
public import Fuglede.Free

@[expose] public section
namespace Independent
open Finset FugledeCyclic

variable {N p q r h : ℕ} [NeZero N] [NeZero h] [NeZero r] {A B : Finset (ZMod N)}

omit [NeZero h] [NeZero r] in
theorem mult_low (hr : r.Prime) (he : N = h*r^2) (hc : r.Coprime h)
    (hs : IsSpectralPair N A B) (hl : ¬ Low r B) :
    Mult h A (A.image (red r)).card := by
  intro z
  apply card_le_card_of_injOn (red r)
  · exact fun x hx => mem_image_of_mem _ (mem_filter.mp hx).1
  intro x hx y hy heq
  obtain ⟨hx,hx'⟩ := mem_filter.mp hx
  obtain ⟨hy,hy'⟩ := mem_filter.mp hy
  exact low_inj hr he hc hs hl x (mem_filter.mpr ⟨hx,rfl⟩)
    (mem_filter.mpr ⟨hy,heq.symm⟩) (hx'.trans hy'.symm)

omit [NeZero h] [NeZero r] in
theorem high_box_product (g : Gap3 p q r) (he : N = (p*q)^2*r^2)
    (hs : IsSpectralPair N A B) (hk : A.card = p*q*r) (ha : High r A) (hb : High r B)
    (x : ZMod N) (hx : x ∈ A) (y : ZMod N) (hy : y ∈ B) :
    p*q*r*r ≤ (fiber A r x).card * (fiber B r y).card := by
  have hA := balanced_card (j := 1) g.hr he (g.cop.pow_right 2) ha x
  have hB := balanced_card (j := 1) g.hr he (g.cop.pow_right 2) hb y
  rw [pow_one] at hA hB
  have hd := cut_dvd g.hr he (g.cop.pow_right 2) (by decide) (j := 1)
    (by decide) hs.symm y x
  change A.card ∣ (fiber A (r^1) x).card * (fiber B (r^1) y).card at hd
  rw [pow_one,hk] at hd
  have hpos := Nat.mul_pos
    (card_pos.mpr (show (fiber A r x).Nonempty from ⟨x,mem_filter.mpr ⟨hx,rfl⟩⟩))
    (card_pos.mpr (show (fiber B r y).Nonempty from ⟨y,mem_filter.mpr ⟨hy,rfl⟩⟩))
  apply Nat.le_of_dvd hpos
  rw [mul_assoc (p*q)]
  apply (g.cop.symm.pow_right 2 |>.of_dvd_right (dvd_of_eq (pow_two _).symm)).mul_dvd_of_dvd_of_dvd
  · exact dvd_trans (dvd_mul_right ..) hd
  · exact Nat.mul_dvd_mul ⟨_,hA⟩ ⟨_,hB⟩

omit [NeZero h] [NeZero r] in
theorem high_label_product (g : Gap3 p q r) (he : N = (p*q)^2*r^2)
    (hs : IsSpectralPair N A B) (hk : A.card = p*q*r) (ha : High r A) (hb : High r B) :
    (A.image (red r)).card * (B.image (red r)).card ≤ p*q := by
  let I := A.image (red r)
  let J := B.image (red r)
  let a := fun t => (A.filter (fun x => red r x = t)).card
  let b := fun t => (B.filter (fun x => red r x = t)).card
  have hA : ∑ i ∈ I, a i = A.card :=
    (card_eq_sum_card_fiberwise (f := red r) (fun _ hx => mem_image_of_mem _ hx)).symm
  have hB : ∑ j ∈ J, b j = B.card :=
    (card_eq_sum_card_fiberwise (f := red r) (fun _ hx => mem_image_of_mem _ hx)).symm
  have hh : ∑ i ∈ I, ∑ j ∈ J, p*q*r*r ≤ ∑ i ∈ I, ∑ j ∈ J, a i*b j := by
    apply sum_le_sum
    intro i hi
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
    apply sum_le_sum
    intro j hj
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hj
    exact high_box_product g he hs hk ha hb x hx y hy
  simp only [← mul_sum,hB,← sum_mul,hA,← hs.2.1,hk,sum_const,smul_eq_mul] at hh
  rw [ show p*q*r*(J.card*(I.card*r)) = I.card*J.card*(p*q*r*r) by ac_rfl,
    show p*q*r*(p*q*r) = p*q*(p*q*r*r) by ac_rfl] at hh
  exact Nat.le_of_mul_le_mul_right hh
    (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos g.hp.pos g.hq.pos) g.hr.pos) g.hr.pos)

theorem small_low_free (g : Gap3 p q r) (he : N = (p*q)^2*r^2)
    (hs : IsSpectralPair N A B) (hb : (A.image (red r)).card^2 ≤ p*q) :
    Free ((p*q)^2) r A B := by
  have : NeZero ((p*q)^2) := ⟨pow_ne_zero _ (Nat.mul_pos g.hp.pos g.hq.pos).ne'⟩
  apply free_of_missing g.hr (g.hq.two_le.trans_lt g.hqr) he (g.cop.pow_right 2) hs
  by_contra! hh
  have hd : r ∣ N := (dvd_pow_self r (by decide : 2 ≠ 0)).trans
    (show r^2 ∣ N by rw [he]; exact dvd_mul_left ..)
  have hu : A.image (red r) = univ := by
    apply eq_univ_of_forall
    intro t
    obtain ⟨x,hx⟩ := hh (t.val : ZMod N)
    obtain ⟨hx,hx'⟩ := mem_filter.mp hx
    exact mem_image.mpr ⟨x,hx,by simpa only [red_cast hd,ZMod.natCast_zmod_val] using hx'⟩
  rw [hu,card_univ,ZMod.card,pow_two] at hb
  exact g.rbig.not_ge ((Nat.mul_le_mul_left r (Nat.sub_le r 1)).trans hb)

theorem free_or_free (g : Gap3 p q r) (he : N = (p*q)^2*r^2)
    (hs : IsSpectralPair N A B) (hk : A.card = p*q*r) (hl : ¬ Low r A) (hl' : ¬ Low r B) :
    Free ((p*q)^2) r A B ∨ Free ((p*q)^2) r B A := by
  have hn := Nat.mul_pos g.hp.pos g.hq.pos
  have : NeZero ((p*q)^2) := ⟨pow_ne_zero _ hn.ne'⟩
  have hg : 1*(p*q)^2 < (r-1)*A.card := by
    rw [one_mul,hk,pow_two,show (r-1)*(p*q*r) = r*(r-1)*(p*q) by ac_rfl]
    exact Nat.mul_lt_mul_of_pos_right g.rbig hn
  by_cases hB : High r B
  case neg =>
    left
    exact free_of_small g.hr he (g.cop.pow_right 2) hs hl
      (mult_one (inj_of_empty g.hr he hs (empty_levels hl' hB))) (by decide) hg
  by_cases hA : High r A
  case neg =>
    right
    exact free_of_small g.hr he (g.cop.pow_right 2) hs.symm hl'
      (mult_one (inj_of_empty g.hr he hs.symm (empty_levels hl hA))) (by decide)
      (by rwa [← hs.2.1])
  have hprod := high_label_product g he hs hk hA hB
  rcases le_total (A.image (red r)).card (B.image (red r)).card with hh|hh
  · left
    exact small_low_free g he hs (by
      rw [pow_two]; exact (Nat.mul_le_mul_left _ hh).trans hprod)
  · right
    exact small_low_free g he hs.symm (by
      rw [pow_two]; exact (Nat.mul_le_mul_right _ hh).trans hprod)

end Independent
