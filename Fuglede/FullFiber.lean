module
public import Fuglede.PrimeDescent

/-! The projected multiplicity is either zero or the whole prime line. -/
@[expose] public section
namespace Independent.Sizes
open Finset FugledeCyclic
variable {N h c p q r t : ℕ} [NeZero h] [NeZero r] [NeZero N] {A B : Finset (ZMod N)}

omit [NeZero N] [NeZero r] in
theorem multiple_fiber (hr : r.Prime) (hc : r.Coprime h)
    (hm : ∀ z : ZMod h, Multiple h r (∑ b ∈ B, charPair h (red h b) z)) (x : ZMod h) :
    r ∣ (B.filter (fun b => red h b = x)).card := by
  have hid : (↑(h*(B.filter (fun b => red h b = x)).card) : ℂ) =
      ∑ z : ZMod h, (∑ b ∈ B, charPair h (red h b) z) * charPair h (-x) z := by
    simp only [sum_mul]
    rw [sum_comm]
    have hh (b : ZMod N) : ∑ z : ZMod h, charPair h (red h b) z * charPair h (-x) z =
        if red h b = x then (h : ℂ) else 0 := by
      have he (z : ZMod h) : charPair h (red h b) z * charPair h (-x) z =
          charPair h z (red h b-x) := by
        rw [charPair_comm (red h b),charPair_comm (-x),← charPair_add,sub_eq_add_neg]
      simp only [he]
      by_cases hb : red h b = x
      · simp [hb,ZMod.card]
      · rw [charPair_sum _ (sub_ne_zero.mpr hb)]; simp [hb]
    simp only [hh,←sum_filter,sum_const,nsmul_eq_mul,Nat.cast_mul,mul_comm]
  apply hc.dvd_of_dvd_mul_left
  apply multiple_nat (h := h) hr
  rw [hid]
  unfold Multiple at hm
  choose w hw he using hm
  exact ⟨∑ z, w z * charPair h (-x) z,Subalgebra.sum_mem _
    (fun z _ => mul_mem (hw z) (char_mem _ _)),by simp only [he,mul_assoc,mul_sum]⟩

omit [NeZero h] [NeZero r] in
theorem low_not_high (g : Parameters h c r) (he : N = h*r^2)
    (hk : A.card = c*r) (hl : Low r A) : ¬High r A := by
  intro hu
  have ht := balanced_card (j := 1) g.hr he g.hc hu 0
  rw [pow_one,size_low g.hr he g.hc hk hl] at ht
  exact g.hr.coprime_iff_not_dvd.mp g.hrc ⟨_,ht⟩

omit [NeZero h] [NeZero r] in
theorem one_low_per_point (g : Parameters h c r) (he : N = h*r^2)
    (hs : IsSpectralPair N A B) (hk : A.card = c*r) (hl : Low r A)
    {x y} (hx : x ∈ B) (hy : y ∈ B) (heq : red h x = red h y) :
    red r x = red r y := by
  by_cases hxy : x = y
  · rw [hxy]
  obtain ⟨i,hi,ho⟩ := hs.symm.sameFiber g.hr (he.trans (mul_comm ..)) hx hy hxy
    ((red_eq_iff ..).mp heq)
  obtain ⟨hi',hi''⟩ := mem_Icc.mp (pureZeroLevels_subset _ _ _ hi)
  have hne : i ≠ 2 := fun h => low_not_high g he hk hl (by rw [h] at hi; exact hi)
  have hd : addOrderOf (x-y) ∣ r := dvd_of_eq (ho.trans (by rw [show i=1 by omega,pow_one]))
  have hf := (order_dvd_iff_modEq g.hr.pos
    (show N = r*(h*r) by rw [he]; ring)).mp hd
  exact (red_eq_iff ..).mpr (hf.of_dvd (dvd_mul_left ..))

omit [NeZero h] in
theorem fill_cols (g : Parameters h c r) (he : N = h*r^2)
    (hs : IsSpectralPair N A B) (hk : A.card = c*r) (hl : Low r A)
    (hm : ∀ x, r ∣ (B.filter (fun b => red h b = x)).card)
    (w : ZMod N) (t : ZMod r) :
    cols h B w t = (fiber B r w).image (red h) := by
  have hd := dvd_pow_self r (by decide : 2 ≠ 0)
  have hdn := hd.trans (show r^2 ∣ N by rw [he]; exact dvd_mul_left ..)
  refine Subset.antisymm (image_mono (red h) ?_) ?_
  · intro b hb
    obtain ⟨hb,hb'⟩ := mem_filter.mp hb
    exact mem_filter.mpr ⟨hb,(OddReduction.lesser hb').trans (child_red hdn w t)⟩
  intro x hx
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hx
  obtain ⟨hb,hb'⟩ := mem_filter.mp hb
  let S := B.filter (fun z => red h z = red h b)
  have hS : r ≤ S.card :=
    Nat.le_of_dvd (card_pos.mpr ⟨b,mem_filter.mpr ⟨hb,rfl⟩⟩) (hm _)
  have hi : Set.InjOn (red (N := N) (r^2)) ↑S := by
    intro x hx y hy hxy
    exact pair_red_inj he g.hc ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm) hxy
  have hh : S.image (red (r^2)) = fiber univ r (red (r^2) w) := by
    apply eq_of_subset_of_card_le
    · intro y hy
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
      have h1 := one_low_per_point g he hs hk hl (mem_filter.mp hz).1 hb (mem_filter.mp hz).2
      exact mem_filter.mpr ⟨mem_univ _,by rw [red_red hd,red_red hd,h1,hb']⟩
    · rw [card_image_of_injOn hi,box_size (pow_two r)]
      exact hS
  have hmem : red (r^2) (child r w t) ∈ S.image (red (r^2)) := by
    rw [hh]
    exact mem_filter.mpr ⟨mem_univ _,by rw [red_red hd,red_red hd,child_red hdn]⟩
  obtain ⟨z,hz,hz'⟩ := mem_image.mp hmem
  exact mem_image.mpr ⟨z,mem_filter.mpr ⟨(mem_filter.mp hz).1,hz'⟩,(mem_filter.mp hz).2⟩

theorem match_of_dense (g : Parameters h c r) (hp : p.Prime) (hq : q.Prime)
    (hpq : p < q) (hh : h = (p*q)^2) (he : N = h*r^2)
    (hs : IsSpectralPair N A B) (hk : A.card = c*r) (hl : Low r A)
    (hdense : h < p*(A.image (red h)).card) : Matched h r A B := by
  have hm := multiple_fiber g.hr g.hc (all_multiple g hp hq hpq hh he hs hk hdense)
  intro a w s t
  ext x y
  rw [compress_entry he g.hc,compress_entry he g.hc,
    fill_cols g he hs hk hl hm,fill_cols g he hs hk hl hm]

theorem largest_high (g : Narrow p q r t) (hh : h = (p*q)^2) (he : N = h*r^2)
    (hs : IsSpectralPair N A B) (hk : A.card = p*q*t*r)
    (hn : ¬Tiles N A) (hl : Low r A) : High r B := by
  let u := g.params hh
  by_contra hu
  have hi := inj_of_empty g.hr he hs (empty_levels (low_unique u he hs hk hl) hu)
  have hdense : h < p*(A.image (red h)).card := by
    rw [card_image_of_injOn hi,hk,hh,show (p*q)^2 = p*(p*q^2) by ring]
    exact Nat.mul_lt_mul_of_pos_left (g.big rfl g.hqr) g.hp.pos
  exact hn (matched_tiles u (common_pair_square g.hp g.hq g.hpq hh) he hs hk
    (match_of_dense u g.hp g.hq g.hpq hh he hs hk hl hdense)).1

end Independent.Sizes
