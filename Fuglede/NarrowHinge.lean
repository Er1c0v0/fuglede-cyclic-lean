module
public import Fuglede.CrossLines

/-! A comparison in a fixed low coordinate recovers the missing phases.
These arguments do not use the separate cofactor exclusion. -/
@[expose] public section
namespace Independent.Sizes
open Finset FugledeCyclic OddReduction

variable {N h c p q r t d : ℕ} [NeZero N] [NeZero h] [NeZero r] {A B : Finset (ZMod N)}
variable {F G : ZMod r → Finset (ZMod h)}

theorem inside_bound (g : Axes p q r t) (hh : h = (p*q)^2)
    (he : N = h*r^2) (hs : IsSpectralPair N A B) (hk : A.card = p*q*t*r)
    (hl : Low r A) (hu : High r B) (hi : Inside r h p A)
    (hall : ∀ w, (fiber B r w).Nonempty) : p < q*t := by
  let u := g.params hh
  have hd := (dvd_pow_self r (by decide : 2 ≠ 0)).trans
    (show r^2 ∣ N by rw [he]; exact dvd_mul_left ..)
  have hm := inside_multiple u he hs hk hl g.hp (dvd_mul_of_dvd_left (dvd_mul_right ..) _) hi
  have hpr := (Nat.coprime_primes g.hp g.hr).mpr g.hpr.ne
  have hb (i : ZMod r) : p*r ≤ (lowSet B i).card := by
    rw [lowSet_eq hd]
    exact Nat.le_of_dvd (card_pos.mpr (hall _)) (hpr.mul_dvd_of_dvd_of_dvd
      (hm _) ⟨_,slice_eq g.hr he u.hc hu _ 0⟩)
  have hsum : ∑ i : ZMod r, (lowSet B i).card = p*q*t*r :=
    (card_eq_sum_card_fiberwise (f := red r) (t := univ) (by intro _ _; simp)).symm.trans
      (hs.2.1.symm.trans hk)
  have hle := sum_le_sum (s := univ) (fun i _ => hb i)
  rw [hsum,sum_const,card_univ,ZMod.card,smul_eq_mul,mul_comm r,mul_assoc p q t] at hle
  exact g.hpr.trans_le (Nat.le_of_mul_le_mul_left
    (Nat.le_of_mul_le_mul_right hle g.hr.pos) g.hp.pos)

omit [NeZero r] in
theorem p_capacity (g : Axes p q r t) (hh : h = (p*q)^2) (ha : Avoid F q)
    (i : ZMod r) (a) : (sectionAt p (F i) a).card ≤ p*q := by
  have he : h = q*(p^2*q) := by rw [hh]; ring
  have hd : p ∣ p^2*q := dvd_mul_of_dvd_left (dvd_pow_self _ (by decide : 2 ≠ 0)) _
  have : NeZero (p^2*q) := ⟨(Nat.mul_pos (pow_pos g.hp.pos 2) g.hq.pos).ne'⟩
  have hsub : sectionAt p (F i) a ⊆ F i := filter_subset ..
  rw [←card_image_of_injOn ((ha.inj g.hq he i).mono hsub)]
  apply capacity (d := p) (by ring)
  intro x hx y hy
  obtain ⟨x,hxs,rfl⟩ := mem_image.mp hx
  obtain ⟨y,hys,rfl⟩ := mem_image.mp hy
  rw [red_red hd,red_red hd]
  exact (mem_filter.mp hxs).2.trans (mem_filter.mp hys).2.symm

omit [NeZero r] in
theorem cell_capacity (g : Axes p q r t) (hh : h = (p*q)^2) (ha : Avoid F q)
    (i : ZMod r) (a)
    (hf : ∀ x ∈ sectionAt p (F i) a, ∀ y ∈ sectionAt p (F i) a, red q x = red q y) :
    (sectionAt p (F i) a).card ≤ p := by
  have he : h = q*(p^2*q) := by rw [hh]; ring
  have hd : p*q ∣ p^2*q := Nat.mul_dvd_mul_right (dvd_pow_self p (by decide : 2 ≠ 0)) q
  have : NeZero (p^2*q) := ⟨(Nat.mul_pos (pow_pos g.hp.pos 2) g.hq.pos).ne'⟩
  have hsub : sectionAt p (F i) a ⊆ F i := filter_subset ..
  rw [←card_image_of_injOn ((ha.inj g.hq he i).mono hsub)]
  apply capacity (d := p*q) (by ring)
  intro x hx y hy
  obtain ⟨x,hxs,rfl⟩ := mem_image.mp hx
  obtain ⟨y,hys,rfl⟩ := mem_image.mp hy
  rw [red_red hd,red_red hd,red_mul_iff g.cop]
  exact ⟨(mem_filter.mp hxs).2.trans (mem_filter.mp hys).2.symm,hf _ hxs _ hys⟩

theorem same_low_pair (g : Axes p q r t) (hh : h = (p*q)^2) (ha : Avoid F q)
    (ht : p < q*t) (a : ZMod h) (hsum : ∑ i, (sectionAt p (F i) a).card = q*t*r) :
    ∃ i j, i ≠ j ∧ ∃ x ∈ F i, ∃ y ∈ F j, red p x = red p y ∧ red q x ≠ red q y := by
  let S := fun i => sectionAt p (F i) a
  have hex : ∃ i, p < (S i).card := by
    by_contra! h
    have hle := sum_le_sum (s := univ) (fun i _ => h i)
    unfold S at hle
    rw [hsum,sum_const,card_univ,ZMod.card,smul_eq_mul,mul_comm r] at hle
    exact (Nat.mul_lt_mul_of_pos_right ht g.hr.pos).not_ge hle
  obtain ⟨i,hi⟩ := hex
  have hex' : ∃ j, j ≠ i ∧ (S j).Nonempty := by
    by_contra! hn
    have hh' : ∑ j, (S j).card = (S i).card := by
      rw [sum_eq_single_of_mem i (mem_univ i)]
      intro j _ hj
      rw [hn j hj,card_empty]
    have hlt : p*q < q*t*r := by
      rw [mul_comm p q,mul_assoc]
      exact Nat.mul_lt_mul_of_pos_left (g.hpr.trans_le (Nat.le_mul_of_pos_left _ g.positive)) g.hq.pos
    exact hlt.not_ge ((hsum.symm.trans hh').le.trans (p_capacity g hh ha i a))
  obtain ⟨j,hj,y,hy⟩ := hex'
  have hn : ∃ x ∈ S i, red q x ≠ red q y := by
    by_contra! he
    exact hi.not_ge (cell_capacity g hh ha i a (fun x hx z hz => (he x hx).trans (he z hz).symm))
  obtain ⟨x,hx,hxy⟩ := hn
  exact ⟨i,j,hj.symm,x,(mem_filter.mp hx).1,y,(mem_filter.mp hy).1,
    (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm,hxy⟩

end Independent.Sizes
