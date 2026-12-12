module
public import Fuglede.Period

@[expose] public section
namespace Independent
open Finset FugledeCyclic

variable {N p q r h j : ℕ} [NeZero N] [NeZero h] [NeZero r]
variable {A B : Finset (ZMod N)}

abbrev Low (r : ℕ) (A : Finset (ZMod N)) : Prop := 1 ∈ pureZeroLevels N r 2 A
abbrev High (r : ℕ) (A : Finset (ZMod N)) : Prop := 2 ∈ pureZeroLevels N r 2 A

abbrev slice (r : ℕ) (B : Finset (ZMod N)) (w : ZMod N) (t : ZMod r) :=
  fiber B (r^2) (child r w t)

omit [NeZero h] [NeZero r] in
theorem pair_red_inj (he : N = h*r^2) (hc : r.Coprime h) {x y : ZMod N}
    (h1 : red h x = red h y) (h2 : red (r^2) x = red (r^2) y) : x = y := by
  have ht := (Nat.modEq_and_modEq_iff_modEq_mul (hc.pow_left 2).symm).mp
    ⟨(red_eq_iff ..).mp h1,(red_eq_iff ..).mp h2⟩
  rwa [← he,← ZMod.natCast_eq_natCast_iff,ZMod.natCast_zmod_val,ZMod.natCast_zmod_val] at ht

omit [NeZero h] [NeZero r] in
theorem exact_inj (he : N = h*r^2) (hc : r.Coprime h) (B : Finset (ZMod N))
    (w : ZMod N) : Set.InjOn (red (N := N) h) ↑(fiber B (r^2) w) :=
  fun _ hx _ hy hxy => pair_red_inj he hc hxy
    ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)

omit [NeZero h] [NeZero r] in
theorem low_inj (hr : r.Prime) (he : N = h*r^2) (hh : r.Coprime h)
    (hs : IsSpectralPair N A B) (hl : ¬ Low r B) (w : ZMod N) :
    Set.InjOn (red (N := N) h) ↑(fiber A r w) := by
  intro x hx y hy heq
  obtain ⟨hx,hx'⟩ := mem_filter.mp hx
  obtain ⟨hy,hy'⟩ := mem_filter.mp hy
  by_contra hne
  obtain ⟨i,hi,ho⟩ := hs.sameFiber hr (he.trans (mul_comm ..)) hx hy hne
    ((red_eq_iff ..).mp heq)
  have h1 := (red_eq_iff ..).mp (hx'.trans hy'.symm)
  have h2 := (red_eq_iff ..).mp heq
  have hd := (order_dvd_iff_modEq (x := x) (y := y) hr.pos
    (show N = r*(r*h) by rw [he,pow_two]; ac_rfl)).mpr
    ((Nat.modEq_and_modEq_iff_modEq_mul hh).mp ⟨h1,h2⟩)
  rw [ho] at hd
  have ht : i ≤ 1 := (Nat.pow_dvd_pow_iff_le_right hr.one_lt).mp (by simpa using hd)
  have hge := (mem_Icc.mp (pureZeroLevels_subset r 2 B hi)).1
  have : i = 1 := by omega
  subst i; exact hl hi

omit [NeZero N] [NeZero h] [NeZero r] in
theorem empty_levels (hl : ¬ Low r A) (hu : ¬ High r A) :
    pureZeroLevels N r 2 A = ∅ := by
  apply eq_empty_of_forall_notMem
  intro i hi
  obtain ⟨hi1,hi2⟩ := mem_Icc.mp (pureZeroLevels_subset r 2 A hi)
  rcases show i = 1 ∨ i = 2 by omega with rfl|rfl
  · exact hl hi
  · exact hu hi

omit [NeZero h] [NeZero r] in
theorem low_card (hr : r.Prime) (he : N = h*r^2) (hc : r.Coprime h)
    (hk : A.card = p*q*r) (hl : Low r A) (w : ZMod N) : (fiber A r w).card = p*q := by
  have hv := balanced_card (j := 0) hr he hc hl w
  rw [pow_zero,fiber_one,pow_one,hk,mul_comm (p*q)] at hv
  exact Nat.eq_of_mul_eq_mul_left hr.pos hv.symm

omit [NeZero h] [NeZero r] in
theorem not_both_low (g : Gap3 p q r) (he : N = (p*q)^2*r^2)
    (hk : A.card = p*q*r) (hs : IsSpectralPair N A B) (hl : Low r A) : ¬ Low r B := by
  intro hr
  have hd := cut_dvd g.hr he (g.cop.pow_right 2) (by decide) (j := 1) (by decide) hs 0 0
  change B.card ∣ (fiber B (r^1) 0).card * (fiber A (r^1) 0).card at hd
  rw [pow_one, low_card g.hr he (g.cop.pow_right 2) hk hl,
    low_card g.hr he (g.cop.pow_right 2) (hs.2.1.symm.trans hk) hr,← hs.2.1,hk] at hd
  exact g.hr.coprime_iff_not_dvd.mp g.cop
    (Nat.dvd_of_mul_dvd_mul_left (Nat.mul_pos g.hp.pos g.hq.pos) hd)

omit [NeZero h] [NeZero r] in
theorem not_high_of_low (g : Gap3 p q r) (he : N = (p*q)^2*r^2)
    (hk : A.card = p*q*r) (hl : Low r A) : ¬ High r A := by
  intro hu
  have ht := balanced_card (j := 1) g.hr he (g.cop.pow_right 2) hu 0
  rw [pow_one,low_card g.hr he (g.cop.pow_right 2) hk hl] at ht
  exact g.hr.coprime_iff_not_dvd.mp g.cop ⟨_,ht⟩

omit [NeZero h] [NeZero r] in
theorem uniform_zero (hr : r.Prime) (hn : r^2 ∣ N) (hj : j < 2)
    (hu : ∀ w : ZMod N, (fiber A (r^j) w).card = r*(fiber A (r^(j+1)) w).card) :
    j+1 ∈ pureZeroLevels N r 2 A := by
  have : NeZero r := ⟨hr.ne_zero⟩
  have hd := (pow_dvd_pow r hj).trans hn
  apply (pureZero_iff hn (mem_Icc.mpr ⟨Nat.succ_pos j,hj⟩) (order_div hd)).mpr
  have heq (f : ZMod (r^j) → ZMod r) : r*(layer A r j f).card = A.card := by
    have hl := layer_sum (A := A) hd f (fun _ => 1)
    have ht := fiber_total (A := A) hd f (fun _ => 1)
    simp only [sum_const,nsmul_eq_mul,mul_one] at hl ht
    have hc : (r : ℂ) * (layer A r j f).card = A.card := by
      rw [← hl,← ht,mul_sum]
      simp only [hu,Nat.cast_mul]
    exact_mod_cast hc
  have hh : ∀ f g : ZMod (r^j) → ZMod r,
      ∑ _ ∈ layer A r j f, (1 : ℂ) = ∑ _ ∈ layer A r j g, (1 : ℂ) := by
    intro f g
    simp [Nat.eq_of_mul_eq_mul_left hr.pos ((heq f).trans (heq g).symm)]
  simpa using layer_cancel hr hd (fun _ => 1) (order_div hd) hh

omit [NeZero h] in
theorem high_of_slices (hr : r.Prime) (hn : r^2 ∣ N)
    (hu : ∀ (w : ZMod N) (t : ZMod r), (slice r A w t).card = (slice r A w 0).card) :
    High r A := by
  apply uniform_zero (j := 1) hr hn (by decide)
  intro w
  have hh := fiber_counts (j := 1) (A := A) (p := r) (by rwa [← pow_succ]) w
  rw [← hh]
  simp only [pow_one]
  have ht := hu w
  simp only [slice,child_zero] at ht
  simp only [ht,sum_const,card_univ,ZMod.card,smul_eq_mul]

omit [NeZero r] in
theorem piece_coeff (he : N = h*r^2) (F : Finset (ZMod N)) (w x y : ZMod N)
    (hi : Set.InjOn (red (N := N) h) ↑(fiber F (r^j) w))
    (heq : r^j • (h • (x-y)) = 0) :
    piece F r 2 h j w (x-y) =
      coeff ((fiber F (r^j) w).image (red h)) (red h x - red h y) := by
  rw [piece,ite_eq_left heq,coeff,sum_image hi]
  simp only [charPair_red (he.trans (mul_comm ..)),red_sub (show h ∣ N from ⟨_,he⟩)]

omit [NeZero h] [NeZero r] in
theorem top_zero (he : N = h*r^2) (z : ZMod N) : r^2 • (h • z) = 0 := by
  rw [← mul_smul,mul_comm,← he,← addOrderOf_dvd_iff_nsmul_eq_zero]
  exact order_dvd_N _

theorem cross_low (hr : r.Prime) (he : N = h*r^2) (hc : r.Coprime h)
    (hs : IsSpectralPair N A B) {x y : ZMod N} (hx : x ∈ A) (hy : y ∈ A)
    (hne : red r x ≠ red r y) (w : ZMod N) (t s : ZMod r) :
    coeff ((slice r B w t).image (red h)) (red h x - red h y) =
    coeff ((slice r B w s).image (red h)) (red h x - red h y) := by
  have hne' : x ≠ y := fun e => hne (congrArg _ e)
  have hh : r^1 • (h • (x-y)) ≠ 0 := by
    rw [ne_eq,block_iff hr he (by decide : 1 ≤ 2)]
    change red (r^1) x ≠ red (r^1) y
    rwa [pow_one]
  have ht (i : ZMod r) := piece_off hr he hc (by decide : 1 < 2) w _ hh
    (hs.symm.2.2 _ hx _ hy hne') i
  have he' := (ht t).trans (ht s).symm
  change piece B r 2 h 2 (child (r^1) w t) (x-y) =
    piece B r 2 h 2 (child (r^1) w s) (x-y) at he'
  simp only [pow_one] at he'
  rwa [piece_coeff he B _ x y (exact_inj he hc B _) (top_zero he _),
    piece_coeff he B _ x y (exact_inj he hc B _) (top_zero he _)] at he'

end Independent
