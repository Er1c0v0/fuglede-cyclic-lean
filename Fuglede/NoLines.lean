module
public import Fuglede.BinaryLines

@[expose] public section
namespace Independent
open Finset FugledeCyclic

variable {N h q r : ℕ} [NeZero N] [NeZero h] [NeZero r] {A B : Finset (ZMod N)}

omit [NeZero h] [NeZero r] in
theorem no_double (hq : q.Prime) (he : N = h*q^2) (hc : q.Coprime h)
    {n : ℕ} (hk : A.card = n*q) (hn : 0 < n) (hcop : q.Coprime n)
    (hs : IsSpectralPair N A B) (ha : Low q A) (hb : Low q B) : False := by
  have hk' : A.card = n*1*q := by simpa using hk
  have hh := cut_dvd hq he hc (by decide) (j := 1) (by decide) hs 0 0
  change B.card ∣ (fiber B (q^1) 0).card * (fiber A (q^1) 0).card at hh
  rw [pow_one,low_card hq he hc (hs.2.1.symm.trans hk') hb,
    low_card hq he hc hk' ha,mul_one,← hs.2.1,hk] at hh
  exact hq.coprime_iff_not_dvd.mp hcop (Nat.dvd_of_mul_dvd_mul_left hn hh)

omit [NeZero r] in
theorem line_forces (hr : r.Prime) (he : N = h*r^2) (hc : r.Coprime h)
    (hq : q.Prime) (hqd : q^2 ∣ N) (hs : IsSpectralPair N A B)
    {x y : ZMod N} (hx : x ∈ A) (hy : y ∈ A)
    (hord : addOrderOf (red h x - red h y) = q) (w : ZMod N)
    (hphase : ∀ z ∈ B, charPair N z (h • (x-y)) = charPair N w (h • (x-y))) :
    Low q B := by
  have hne : x ≠ y := by
    rintro rfl
    rw [sub_self,addOrderOf_zero] at hord
    exact hq.ne_one hord.symm
  have hd : h ∣ N := ⟨_,he⟩
  have ho : addOrderOf (r^2 • (x-y)) = q^1 := by
    rw [scaled_order (he.trans (mul_comm ..)),red_sub hd,pow_one,hord]
  apply (pureZero_iff hqd (mem_Icc.mpr (by decide : 1 ≤ 1 ∧ 1 ≤ 2)) ho).mpr
  have hh := vanish_twist hr he hc (by decide) hr.not_dvd_one (hs.symm.2.2 x hx y hy hne)
  simp only [one_smul,charPair_add] at hh
  apply mul_right_cancel₀ (char_ne w (h • (x-y)))
  rw [zero_mul,sum_mul,← hh]
  exact sum_congr rfl fun z hz => by rw [hphase z hz]

theorem no_lines (g : BinaryRange q r) (hh : h = (2*q)^2)
    (he : N = h*r^2) (hs : IsSpectralPair N A B) (hk : A.card = 2*q*r)
    (hb : High r B) (w : ZMod N)
    (hx : FullLines (rows h A (r := r)) q) (hy : FullLines (cols h B w (r := r)) q) :
    False := by
  have hc : r.Coprime h := hh.symm ▸ g.gap.cop.pow_right 2
  have hq : q.Coprime (2*r) := g.odd.symm.mul_right
    ((Nat.coprime_primes g.hq g.hr).mpr g.hqr.ne)
  have hn : N = (2*r)^2*q^2 := by rw [he,hh]; ring
  have hqd : q^2 ∣ N := by rw [hn]; exact dvd_mul_left ..
  have hf : fiber B r w = B := by
    have hle := hy.full 0
    unfold cols slice at hle
    rw [card_image_of_injOn (exact_inj he hc B _)] at hle
    apply eq_of_subset_of_card_le (filter_subset ..)
    change B.card ≤ (fiber B r w).card
    rw [slice_eq g.hr he hc hb w 0,← hs.2.1,hk,mul_comm r]
    exact Nat.mul_le_mul_right _ hle.ge
  apply no_double g.hq hn (hq.pow_right 2)
    (show A.card = 2*r*q by rw [hk]; ac_rfl) (Nat.mul_pos (by decide) g.hr.pos) hq hs
  · obtain ⟨x,hx',y,hy',ho⟩ := hy.line 0
    obtain ⟨x,hx'',rfl⟩ := mem_image.mp hx'
    obtain ⟨y,hy'',rfl⟩ := mem_image.mp hy'
    have hz := (block_iff g.hr he (by decide : 0 ≤ 2) x y).mpr
      ((mem_filter.mp hx'').2.trans (mem_filter.mp hy'').2.symm)
    rw [pow_zero,one_smul] at hz
    exact line_forces g.hr he hc g.hq hqd hs.symm (mem_filter.mp hx'').1 (mem_filter.mp hy'').1
      ho 0 (by intro z _; rw [hz,charPair_zero,charPair_zero])
  · obtain ⟨x,hx',y,hy',ho⟩ := hx.line 0
    obtain ⟨x,hx'',rfl⟩ := mem_image.mp hx'
    obtain ⟨y,hy'',rfl⟩ := mem_image.mp hy'
    have hlow := (mem_filter.mp hx'').2.trans (mem_filter.mp hy'').2.symm
    have hz := (block_iff g.hr he (by decide : 1 ≤ 2) x y).mpr
      (by change red (r^1) x = red (r^1) y; rwa [pow_one])
    rw [pow_one] at hz
    apply line_forces g.hr he hc g.hq hqd hs (mem_filter.mp hx'').1 (mem_filter.mp hy'').1 ho w
    intro z hz'
    exact eq_char_of_red (addOrderOf_dvd_iff_nsmul_eq_zero.mpr hz)
      ((filter_eq_self.mp hf) z hz')

end Independent
