module
public import Fuglede.SizeOdd

/-! A cardinality-sensitive criterion excluding common differences of prime order. -/
@[expose] public section
namespace Independent.Sizes
open Finset FugledeCyclic
variable {N h p q r c L k : ℕ} [NeZero N] [NeZero h] [NeZero r] {A B : Finset (ZMod N)}

theorem force_empty (g : Parameters h c r) (he : N = h*r^2)
    (hs : IsSpectralPair N A B) (hk : A.card = c*r) (hl : Low r A)
    (hp : L.Prime) (hd : L ∣ c) (hsize : c < L*r)
    {x y : ZMod N} (hx : x ∈ A) (hy : y ∈ A)
    (hxy : red (r^2) x ≠ red (r^2) y) (hlo : red r x = red r y)
    (ho : addOrderOf (red h x - red h y) = L^(k+1)) :
    ∃ w, fiber B r w = ∅ := by
  have hc : r.Coprime h := g.hc
  have hrn : r ∣ N := (dvd_pow_self r (by decide : 2 ≠ 0)).trans
    (show r^2 ∣ N by rw [he]; exact dvd_mul_left ..)
  have hd' : h ∣ N := ⟨_,he⟩
  have hm : addOrderOf (r^2 • (x-y)) = L^(k+1) := by
    rw [scaled_order (he.trans (mul_comm ..)),red_sub hd',ho]
  have hcon (w v : ZMod N) : (fiber B r w).card ≡ (fiber B r v).card [MOD L] := by
    apply prime_mod hp hm
    simp only [coeff,charPair_red (he.trans (mul_comm ..)),red_sub hd']
    exact cross_same_low g.hr he hc hs hx hy hxy hlo w v
  let f := fun i => (B.filter (fun z => red r z = i)).card
  have hsum : ∑ t, f t = c*r :=
    (card_eq_sum_card_fiberwise (f := red r) (t := univ)
      (by intro i _; simp) (s := B)).symm.trans (hs.2.1.symm.trans hk)
  have hcop := g.hrc.of_dvd_right hd
  have hlf (w : ZMod N) : L ∣ (fiber B r w).card := by
    apply hcop.symm.dvd_of_dvd_mul_left (m := r)
    have h1 : (↑(∑ i, f i) : ZMod L) = ↑(r*(fiber B r w).card) := by
      have hh' (t : ZMod r) : (↑(f t) : ZMod L) = ↑(fiber B r w).card := by
        rw [ZMod.natCast_eq_natCast_iff]
        simpa only [fiber,f,red_cast hrn,ZMod.natCast_zmod_val] using
          hcon (t.val : ZMod N) w
      rw [Nat.cast_sum]
      simp only [hh',sum_const,card_univ,ZMod.card,nsmul_eq_mul,Nat.cast_mul]
    rw [← ZMod.natCast_eq_zero_iff,← h1,hsum,ZMod.natCast_eq_zero_iff]
    exact dvd_mul_of_dvd_left hd _
  by_contra! hfull
  have hbound (t : ZMod r) : L*r ≤ f t := by
    let w : ZMod N := t.val
    have ht := cut_dvd g.hr he hc (by decide) (j := 1) (by decide) hs 0 w
    change B.card ∣ (fiber B (r^1) w).card * (fiber A (r^1) 0).card at ht
    rw [← hs.2.1,hk,pow_one,size_low g.hr he hc hk hl,mul_comm (c) r] at ht
    have hrw := Nat.dvd_of_mul_dvd_mul_right (g.cp) ht
    have hle := Nat.le_of_dvd (card_pos.mpr (hfull w))
      (hcop.symm.mul_dvd_of_dvd_of_dvd (hlf w) hrw)
    simpa only [f,w,fiber,red_cast hrn,ZMod.natCast_zmod_val] using hle
  have ht := sum_le_sum (s := univ) (fun t _ => hbound t)
  rw [hsum,sum_const,card_univ,ZMod.card,smul_eq_mul,mul_comm r (L*r)] at ht
  exact (Nat.mul_lt_mul_of_pos_right hsize g.hr.pos).not_ge ht

theorem rows_avoid (g : Gap3 p q r) (u : Parameters h c r) (hh : h = (p*q)^2) (he : N = h*r^2)
    (hs : IsSpectralPair N A B) (hk : A.card = c*r) (ha : Low r A)
    (hL : L.Prime) (hd : L ∣ p*q) (hdc : L ∣ c) (hlt : c < L*r)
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
  have hem := force_empty u he hs hk ha hL hdc hlt hx' hy' hb hh'
    (show addOrderOf (red h x-red h y) = L^(0+1) by rwa [pow_one])
  exact same_low_empty g.hr he hc hs hem hx' hy' hne hh'

theorem avoid_pair {K d : ℕ} (g : Gap3 p q r) (u : Parameters h c r)
    (hh : h = (p*q)^2) (he : N = h*r^2)
    (hs : IsSpectralPair N A B) (hk : A.card = c*r) (ha : Low r A)
    (w : ZMod N) (hL : L.Prime) (hK : K.Prime) (hkL : p*q = L*K)
    (hKL : K ≠ L) (hLr : L < r) (hd : c = L*d) (hdL : L.Coprime d) (hdr : d < r) :
    Avoid (rows h A (r := r)) L ∨ Avoid (cols h B w (r := r)) L := by
  have hd' : L ∣ p*q := by rw [hkL]; exact dvd_mul_right ..
  have hlt : c < L*r := by rw [hd]; exact Nat.mul_lt_mul_of_pos_left hdr hL.pos
  by_cases hl : Low L A
  case neg => exact Or.inr (cols_avoid g hh he hs w hL hd' hl)
  have hcop := (Nat.coprime_primes hL g.hr).mpr hLr.ne
  have hc := ((Nat.coprime_primes hL hK).mpr hKL.symm).mul_right hcop
  have hN : N = (K*r)^2*L^2 := by rw [he,hh,hkL]; ring
  have hsize : A.card = d*r*L := by rw [hk,hd]; ac_rfl
  have hdp := Nat.pos_of_mul_pos_right (show 0 < d*r*L from hsize ▸ card_pos.mpr hs.1)
  exact Or.inl (rows_avoid g u hh he hs hk ha hL hd' ⟨d,hd⟩ hlt
    (no_double hL hN (hc.pow_right _) hsize hdp (hdL.mul_right hcop) hs hl))

end Independent.Sizes
