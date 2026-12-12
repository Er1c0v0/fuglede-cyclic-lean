module
public import Fuglede.Fixed
public import Fuglede.NoParity

@[expose] public section
namespace Independent
open Finset FugledeCyclic
variable {N p q r L K h : ℕ} [NeZero N] [NeZero h] [NeZero r] {A B : Finset (ZMod N)}

omit [NeZero h] [NeZero r] in
theorem no_heavy (hL : L.Prime) (hN : N = (K*r)^2*L^2) (hc : L.Coprime (K*r))
    (hk : A.card = K*r*L) {S : Finset (ZMod N)} (hS : S ⊆ A)
    (hbig : K*r < S.card) (hfix : ∀ x ∈ S, ∀ y ∈ S, red L x = red L y) :
    ¬Low L A := by
  intro hl
  obtain ⟨x,hx⟩ := card_pos.mp ((Nat.zero_le _).trans_lt hbig)
  have hh : S ⊆ fiber A L x := fun z hz => mem_filter.mpr ⟨hS hz,hfix z hz x hx⟩
  exact hbig.not_ge ((card_le_card hh).trans_eq (low_card hL hN (hc.pow_right 2) hk hl x))

omit [NeZero r] in
theorem pure_lift (_g : Gap3 p q r) (hh : h = (p*q)^2) (he : N = h*r^2)
    (_hs : IsSpectralPair N A B)
    (_hL : L.Prime) (hd : L ∣ p*q)
    {x y : ZMod N} (ho : addOrderOf (red h x-red h y) = L)
    (hz : ∑ z ∈ B, charPair N z (r^2 • (x-y)) = 0) :
    Low L B := by
  have hdiv : L^2 ∣ N := by rw [he,hh]; exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hd 2) _
  have ho' : addOrderOf (r^2 • (x-y)) = L^1 := by
    rw [scaled_order (he.trans (mul_comm ..)),red_sub (show h ∣ N from ⟨_,he⟩),pow_one,ho]
  exact (pureZero_iff hdiv (mem_Icc.mpr (by decide : 1 ≤ 1 ∧ 1 ≤ 2)) ho').mpr hz

theorem rows_avoid (g : Gap3 p q r) (hh : h = (p*q)^2) (he : N = h*r^2)
    (hs : IsSpectralPair N A B) (hk : A.card = p*q*r) (ha : Low r A)
    (hL : L.Prime) (hd : L ∣ p*q) (hlt : p*q < L*r)
    (hn : ¬Low L B) : Avoid (rows h A (r := r)) L := by
  intro i x hx y hy ho
  obtain ⟨x,hx',rfl⟩ := mem_image.mp hx
  obtain ⟨y,hy',rfl⟩ := mem_image.mp hy
  obtain ⟨hx',h1⟩ := mem_filter.mp hx'
  obtain ⟨hy',h2⟩ := mem_filter.mp hy'
  have hh' := h1.trans h2.symm
  have hne : x ≠ y := by
    rintro rfl
    rw [sub_self,addOrderOf_zero] at ho
    exact hL.ne_one ho.symm
  have hc : r.Coprime h := hh.symm ▸ g.cop.pow_right 2
  apply hn
  apply pure_lift g hh he hs hL hd ho
  by_cases hb : red (r^2) x = red (r^2) y
  · exact unphase_exact g.hr he hc hs hx' hy' hne hb
  have hem := force_empty g hh he hs hk ha hL hd hlt hx' hy' hb hh'
    (show addOrderOf (red h x-red h y) = L^(0+1) by rwa [pow_one])
  exact same_low_empty g.hr he hc hs hem hx' hy' hne hh'

omit [NeZero r] in
theorem cols_avoid (g : Gap3 p q r) (hh : h = (p*q)^2) (he : N = h*r^2)
    (hs : IsSpectralPair N A B) (w : ZMod N) (hL : L.Prime) (hd : L ∣ p*q)
    (hn : ¬Low L A) : Avoid (cols h B w (r := r)) L := by
  intro i x hx y hy ho
  obtain ⟨x,hx',rfl⟩ := mem_image.mp hx
  obtain ⟨y,hy',rfl⟩ := mem_image.mp hy
  obtain ⟨hx',h1⟩ := mem_filter.mp hx'
  obtain ⟨hy',h2⟩ := mem_filter.mp hy'
  have hne : x ≠ y := by
    rintro rfl
    rw [sub_self,addOrderOf_zero] at ho
    exact hL.ne_one ho.symm
  have hc : r.Coprime h := hh.symm ▸ g.cop.pow_right 2
  exact hn (pure_lift g hh he hs.symm hL hd ho
    (unphase_exact g.hr he hc hs.symm hx' hy' hne (h1.trans h2.symm)))

theorem avoid_pair (g : Gap3 p q r) (hh : h = (p*q)^2) (he : N = h*r^2)
    (hs : IsSpectralPair N A B) (hk : A.card = p*q*r) (ha : Low r A)
    (w : ZMod N) (hL : L.Prime) (hK : K.Prime) (hkL : p*q = L*K)
    (hKL : K ≠ L) (hKr : K < r) (hLr : L < r) :
    Avoid (rows h A (r := r)) L ∨ Avoid (cols h B w (r := r)) L := by
  have hd : L ∣ p*q := by rw [hkL]; exact dvd_mul_right ..
  have hlt : p*q < L*r := by rw [hkL]; exact Nat.mul_lt_mul_of_pos_left hKr hL.pos
  by_cases hl : Low L A
  case neg => exact Or.inr (cols_avoid g hh he hs w hL hd hl)
  have hc := ((Nat.coprime_primes hL hK).mpr hKL.symm).mul_right
    ((Nat.coprime_primes hL g.hr).mpr hLr.ne)
  have hN : N = (K*r)^2*L^2 := by rw [he,hh,hkL]; ring
  have hsize : A.card = K*r*L := by rw [hk,hkL]; ac_rfl
  exact Or.inl (rows_avoid g hh he hs hk ha hL hd hlt
    (no_double hL hN (hc.pow_right _) hsize (Nat.mul_pos hK.pos g.hr.pos) hc hs hl))

theorem rows_not_fixed (g : Gap3 p q r) (hh : h = (p*q)^2) (he : N = h*r^2)
    (hs : IsSpectralPair N A B) (hk : A.card = p*q*r) (ha : Low r A)
    (a w : ZMod N) (hL : L.Prime) (hK : K.Prime) (hkL : p*q = L*K)
    (hKL : K ≠ L) (hKr : K < r) (hLr : L < r)
    (hw : Witness A.card (fun x : fiber A r a => red h x.val) (cols h B w (0 : ZMod r))) :
    ¬FixedLow L (rows h A (r := r)) := by
  intro hf
  have hd : L ∣ p*q := by rw [hkL]; exact dvd_mul_right ..
  have hdh : L ∣ h := hd.trans (by rw [hh,pow_two]; exact dvd_mul_right ..)
  have hdr : r ∣ N := (dvd_pow_self r (by decide : 2 ≠ 0)).trans
    (show r^2 ∣ N by rw [he]; exact dvd_mul_left ..)
  have hc := ((Nat.coprime_primes hL hK).mpr hKL.symm).mul_right
    ((Nat.coprime_primes hL g.hr).mpr hLr.ne)
  have hN : N = (K*r)^2*L^2 := by rw [he,hh,hkL]; ring
  have hsize : A.card = K*r*L := by rw [hk,hkL]; ac_rfl
  have low (x) (hx : x ∈ A) (y) (hy : y ∈ A) :=
    hf _ (in_rows hdr hx) _ (in_rows hdr hy)
  have hn : ¬ Low L A := by
    apply no_heavy hL hN hc hsize (Subset.refl A)
    · rw [hsize]; simpa only [mul_one] using Nat.mul_lt_mul_of_pos_left hL.one_lt (Nat.mul_pos hK.pos g.hr.pos)
    · intro x hx y hy; simpa only [red_red hdh] using low _ hx _ hy
  have hcho : r.Coprime h := hh.symm ▸ g.cop.pow_right _
  have hin := low_inj g.hr he hcho hs (not_both_low g (he.trans (by rw [hh])) hk hs ha) a
  have hfac : h = L*(K*(p*q)) := by rw [hh,hkL]; ring
  have hlt : h < L*A.card := by
    rw [hfac,hk,mul_comm (p*q) r]
    exact Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_right hKr (Nat.mul_pos g.hp.pos g.hq.pos))
      hL.pos
  exact not_fixed_of_witness hL hfac hlt _ (fun x y h => Subtype.ext
    (hin x.property y.property h))
    (fun x y => low _ (mem_filter.mp x.property).1 _ (mem_filter.mp y.property).1) _
    ((cols_avoid g hh he hs w hL hd hn).inj hL hfac 0) hw

theorem cols_not_fixed (g : Gap3 p q r) (hh : h = (p*q)^2) (he : N = h*r^2)
    (hs : IsSpectralPair N A B) (hk : A.card = p*q*r) (ha : Low r A) (hb : High r B)
    (w : ZMod N) (hL : L.Prime) (hK : K.Prime) (hkL : p*q = L*K)
    (hKL : K ≠ L) (hKr : K < r) (hLr : L < r)
    (hm : Many (cols h B w (r := r)) (p*q))
    (hw : Witness A.card (fun x : fiber B (r^2) w => red h x.val) (rows h A (0 : ZMod r))) :
    ¬FixedLow L (cols h B w (r := r)) := by
  intro hf
  have hd : L ∣ p*q := by rw [hkL]; exact dvd_mul_right ..
  have hdh : L ∣ h := hd.trans (by rw [hh,pow_two]; exact dvd_mul_right ..)
  have hdr : r^1*r ∣ N := by rw [← pow_succ,he]; exact dvd_mul_left ..
  have hc := ((Nat.coprime_primes hL hK).mpr hKL.symm).mul_right
    ((Nat.coprime_primes hL g.hr).mpr hLr.ne)
  have hN : N = (K*r)^2*L^2 := by rw [he,hh,hkL]; ring
  have hsize : B.card = K*r*L := by rw [← hs.2.1,hk,hkL]; ac_rfl
  have hcho : r.Coprime h := hh.symm ▸ g.cop.pow_right _
  have hin := exact_inj he hcho B w
  have him (x) (hx : x ∈ fiber B r w) : red h x ∈ pool (cols h B w (r := r)) := by
    have hu := fiber_children (A := B) hdr (pow_pos g.hr.pos 1) w
      (fun z => if z = x then 1 else 0)
    rw [pow_one] at hu
    by_contra hh'
    have ht (i : ZMod r) : x ∉ fiber B (r*r) (child r w i) := by
      intro hh''
      apply hh'
      apply pool_mem.mpr
      refine ⟨i,mem_image_of_mem _ ?_⟩
      simpa only [slice,pow_two] using hh''
    simp only [sum_ite_eq',ht,hx,↓reduceIte,sum_const_zero] at hu
    exact zero_ne_one hu
  have hn : ¬ Low L B := by
    apply no_heavy hL hN hc hsize (show fiber B r w ⊆ B from filter_subset ..)
    · rw [slice_eq g.hr he hcho hb w 0,mul_comm r]
      have hl := (hm.2 0).trans ((card_le_card (filter_subset ..)).trans card_image_le)
      exact Nat.mul_lt_mul_of_pos_right (hKr.trans_le hl) g.hr.pos
    · intro x hx y hy; simpa only [red_red hdh] using hf _ (him x hx) _ (him y hy)
  have hfac : h = L*(K*(p*q)) := by rw [hh,hkL]; ring
  have hlt : h < L*A.card := by
    rw [hfac,hk,mul_comm (p*q) r]
    exact Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_right hKr (Nat.mul_pos g.hp.pos g.hq.pos))
      hL.pos
  have hlt' : p*q < L*r := by rw [hkL]; exact Nat.mul_lt_mul_of_pos_left hKr hL.pos
  have hfm (x : fiber B (r^2) w) : red h x.val ∈ pool (cols h B w (r := r)) := by
    apply pool_mem.mpr
    exact ⟨0,mem_image_of_mem _ (by simpa only [slice,child_zero] using x.property)⟩
  exact not_fixed_of_witness hL hfac hlt _ (fun x y h => Subtype.ext
    (hin x.property y.property h)) (fun x y => hf _ (hfm x) _ (hfm y)) _
    ((rows_avoid g hh he hs hk ha hL hd hlt' hn).inj hL hfac 0) hw

end Independent
