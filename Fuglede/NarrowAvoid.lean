module
public import Fuglede.FullFiber

/-! A cardinality-sensitive criterion excluding common differences of prime order. -/
@[expose] public section
namespace Independent.Sizes
open Finset FugledeCyclic
variable {N h p q r c L k t : ℕ} [NeZero N] [NeZero h] [NeZero r] {A B : Finset (ZMod N)}

theorem low_multiple (g : Parameters h c r) (he : N = h*r^2)
    (hs : IsSpectralPair N A B) (hk : A.card = c*r) (_hl : Low r A)
    (hp : L.Prime) (hd : L ∣ c) 
    {x y : ZMod N} (hx : x ∈ A) (hy : y ∈ A)
    (hxy : red (r^2) x ≠ red (r^2) y) (hlo : red r x = red r y)
    (ho : addOrderOf (red h x - red h y) = L^(k+1)) :
    ∀ w, L ∣ (fiber B r w).card := by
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
  exact hlf

def Inside (r h L : ℕ) (A : Finset (ZMod N)) : Prop :=
  ∃ x ∈ A, ∃ y ∈ A, red (r^2) x ≠ red (r^2) y ∧ red r x = red r y ∧
    addOrderOf (red h x - red h y) = L

theorem split_pure (u : Parameters h c r) (he : N = h*r^2)
    (hs : IsSpectralPair N A B) (hL : L.Prime) (hd : L^2 ∣ h) (hn : ¬Low L B)
    (ha : ¬Avoid (rows h A (r := r)) L) :
    Inside r h L A ∧ ∀ w, (fiber B r w).Nonempty := by
  unfold Avoid at ha
  push Not at ha
  obtain ⟨i,x,hx,y,hy,ho⟩ := ha
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
  obtain ⟨ha,ha'⟩ := mem_filter.mp ha
  obtain ⟨hb,hb'⟩ := mem_filter.mp hb
  have hlow := ha'.trans hb'.symm
  have hne : a ≠ b := by
    rintro rfl
    rw [sub_self,addOrderOf_zero] at ho
    exact hL.ne_one ho.symm
  have hd' : h ∣ N := ⟨_,he⟩
  have ho' : addOrderOf (r^2 • (a-b)) = L^1 := by
    rw [scaled_order (he.trans (mul_comm ..)),red_sub hd',pow_one,ho]
  have hnon : ∑ z ∈ B, charPair N z (r^2 • (a-b)) ≠ 0 := fun h =>
    hn ((pureZero_iff (hd.trans hd') (mem_Icc.mpr (by decide : 1 ≤ 1 ∧ 1 ≤ 2)) ho').mpr h)
  refine ⟨⟨a,ha,b,hb,fun h => hnon (unphase_exact u.hr he u.hc hs ha hb hne h),hlow,ho⟩,?_⟩
  intro w
  by_contra hh
  exact hnon (same_low_empty u.hr he u.hc hs ⟨w,not_nonempty_iff_eq_empty.mp hh⟩ ha hb hne hlow)

theorem inside_multiple (u : Parameters h c r) (he : N = h*r^2)
    (hs : IsSpectralPair N A B) (hk : A.card = c*r) (hl : Low r A)
    (hL : L.Prime) (hd : L ∣ c) (hi : Inside r h L A) :
    ∀ w, L ∣ (fiber B r w).card := by
  obtain ⟨x,hx,y,hy,hxy,hlo,ho⟩ := hi
  exact low_multiple (k := 0) u he hs hk hl hL hd hx hy hxy hlo (by rwa [pow_one])

theorem avoid_one (g : Narrow p q r t) (hh : h = (p*q)^2) (he : N = h*r^2)
    (hs : IsSpectralPair N A B) (hk : A.card = p*q*t*r)
    (hn : ¬Tiles N A) (hn' : ¬Tiles N B) (hl : Low r A) (hu : High r B) :
    Avoid (rows h A (r := r)) q ∨ Avoid (rows h A (r := r)) p := by
  have hN : N = (p*q*r)^2 := by rw [he,hh,mul_pow (p*q)]
  let u := g.params hh
  have hk' := hs.2.1.symm.trans hk
  have hb := low_unique u he hs hk hl
  have hnq := g.no_oppositeQ hN hs hk hn hn' hl
  by_contra! ha
  obtain ⟨hQ,hfull⟩ := split_pure u he hs g.hq (by rw [hh,mul_pow]; exact dvd_mul_left ..) hnq ha.1
  have hq : q ∣ p*q*t := dvd_mul_of_dvd_left (dvd_mul_left ..) _
  have hq' := inside_multiple u he hs hk hl g.hq hq hQ
  have hnp : ¬Low p B := by
    intro hp
    have hpt : p*t < r := by
      rcases lt_trichotomy (p*t) r with h|h|h
      · exact h
      · exact (g.hpr.ne ((Nat.prime_dvd_prime_iff_eq g.hp g.hr).mp ⟨t,h.symm⟩)).elim
      · exact ((g.lowP h hN hs.symm hk' hn' hp).elim hnq hb).elim
    exact ha.1 (rows_avoid g.toGap3 u hh he hs hk hl g.hq (dvd_mul_left ..) hq
      (by rw [mul_comm p q,mul_assoc]; exact Nat.mul_lt_mul_of_pos_left hpt g.hq.pos) hnq)
  obtain ⟨hP,_⟩ := split_pure u he hs g.hp (by rw [hh,mul_pow]; exact dvd_mul_right ..) hnp ha.2
  have hp : p ∣ p*q*t := dvd_mul_of_dvd_left (dvd_mul_right ..) _
  have hp' := inside_multiple u he hs hk hl g.hp hp hP
  have hpq := (Nat.coprime_primes g.hp g.hq).mpr g.hpq.ne
  have hd := (dvd_pow_self r (by decide : 2 ≠ 0)).trans
    (show r^2 ∣ N by rw [he]; exact dvd_mul_left ..)
  have hbound (i : ZMod r) : p*q*r ≤ (lowSet B i).card := by
    rw [lowSet_eq hd]
    apply Nat.le_of_dvd (card_pos.mpr (hfull _))
    apply g.toGap3.cop.symm.mul_dvd_of_dvd_of_dvd (hpq.mul_dvd_of_dvd_of_dvd (hp' _) (hq' _))
    exact ⟨_,slice_eq g.hr he u.hc hu _ 0⟩
  have hsum : ∑ i : ZMod r, (lowSet B i).card = p*q*t*r :=
    (card_eq_sum_card_fiberwise (f := red r) (t := univ) (by intro _ _; simp)).symm.trans hk'
  have hle := sum_le_sum (s := univ) (fun i _ => hbound i)
  rw [hsum,sum_const,card_univ,ZMod.card,smul_eq_mul,mul_comm r] at hle
  have ht : t < r := by
    have htr := g.htr.trans ((Nat.mul_lt_mul_of_pos_right g.hpr g.hq.pos).trans_le
      (Nat.mul_le_mul_left r g.hqr.le))
    by_contra! h
    exact htr.not_ge (Nat.mul_le_mul_right r h)
  exact (Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left ht (Nat.mul_pos g.hp.pos g.hq.pos))
    g.hr.pos).not_ge hle

end Independent.Sizes
