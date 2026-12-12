module
public import Fuglede.MultiResidual

/-! If t < r, one of the two smaller primes gives an axis whose
pure powers within each row layer are zeros of the opposite mask. -/
@[expose] public section
namespace Independent.Case210
open Finset FugledeCyclic Sizes
variable {N h p q r t c : ℕ} [NeZero N] [NeZero h] [NeZero r]
variable {A B : Finset (ZMod N)} {S T : Finset (ZMod h)}

def Covered (q : ℕ) (B : Finset (ZMod N)) (S : Finset (ZMod h)) :=
  ∀ x ∈ S, ∀ y ∈ S, ∀ j ∈ Icc 1 2, addOrderOf (x-y) = q^j → j ∈ pureZeroLevels N q 2 B

omit [NeZero h] [NeZero r] [NeZero N] in
theorem Covered.mono (hc : Covered q B S) (hs : T ⊆ S) : Covered q B T :=
  fun x hx y hy => hc x (hs hx) y (hs hy)

omit [NeZero r] in
theorem Covered.cap (hq : q.Prime) (hd : q^2 ∣ N)
    (hh : h = q^2*p^2) (hcop : q.Coprime p) (hn : ¬q^2 ∣ B.card)
    (hc : Covered q B S) (hfix : ∀ x ∈ S, ∀ y ∈ S, red (p^2) x = red (p^2) y) : S.card ≤ q := by
  let J := pureZeroLevels N q 2 B
  have hj : J.card ≤ 1 := by
    by_contra! h
    exact hn ((pow_dvd_pow q (show 2 ≤ J.card from h)).trans (pureZeroLevels_dvd hq hd B))
  let f : S → (J → Fin q) := fun x => digitCode hq.pos 2 J x.val.val
  have hi : Function.Injective f := by
    intro x y hxy
    apply Subtype.ext
    by_contra hv
    obtain ⟨j,hj',ho⟩ := diff_order hq hh hv
      ((red_eq_iff ..).mp (hfix _ x.property _ y.property))
    have hmem : j ∈ J := hc _ x.property _ y.property j hj' ho
    exact diff_digit hq hh (hcop.pow_right _) hj' ho
      (congrArg Fin.val (congrFun hxy ⟨j,hmem⟩))
  have hle := Fintype.card_le_of_injective f hi
  rw [Fintype.card_coe,Fintype.card_fun,Fintype.card_coe,Fintype.card_fin] at hle
  exact hle.trans (by simpa using Nat.pow_le_pow_right hq.pos hj)

omit [NeZero r] [NeZero N] in
theorem Covered.inj (hq : q.Prime) (hh : h = q*c) (hc : Covered q B S)
    (hn : ¬Low q B) : Set.InjOn (red (N := h) c) ↑S := by
  intro x hx y hy he
  have hd := (order_dvd_iff_modEq hq.pos hh (x := x) (y := y)).mpr ((red_eq_iff ..).mp he)
  rcases (Nat.dvd_prime hq).mp hd with ho|ho
  · have h := addOrderOf_dvd_iff_nsmul_eq_zero.mp (dvd_of_eq ho)
    rwa [one_smul,sub_eq_zero] at h
  exact (hn (hc x hx y hy 1 (by decide) (ho.trans (pow_one _).symm))).elim

omit [NeZero r] in
theorem covered_exact (u : Parameters h c r) (he : N = h*r^2)
    (hs : IsSpectralPair N A B) (hq : q.Prime) (hd : q^2 ∣ N) (a : ZMod N) :
    Covered q B ((fiber A (r^2) a).image (red h)) := by
  intro x hx y hy j hj ho
  obtain ⟨x,hx',rfl⟩ := mem_image.mp hx
  obtain ⟨y,hy',rfl⟩ := mem_image.mp hy
  have hne : x ≠ y := by
    rintro rfl
    rw [sub_self,addOrderOf_zero] at ho
    exact (Nat.one_lt_pow (by have := (mem_Icc.mp hj).1; omega) hq.one_lt).ne ho
  have ho' : addOrderOf (r^2 • (x-y)) = q^j := by
    rw [scaled_order (he.trans (mul_comm ..)),red_sub (show h ∣ N from ⟨_,he⟩),ho]
  exact (pureZero_iff hd hj ho').mpr (unphase_exact u.hr he u.hc hs
    (mem_filter.mp hx').1 (mem_filter.mp hy').1 hne
    ((mem_filter.mp hx').2.trans (mem_filter.mp hy').2.symm))

def Good (h r q : ℕ) (A B : Finset (ZMod N)) :=
  ∀ i : ZMod r, Covered q B (rows h A i)

theorem bad_axis (u : Parameters h c r) (he : N = h*r^2)
    (hs : IsSpectralPair N A B) (hk : A.card = c*r)
    (hq : q.Prime) (hqd : q^2 ∣ N) (hd : q ∣ c) (hn : ¬Good h r q A B) :
    ∀ w, (fiber B r w).Nonempty ∧ q ∣ (fiber B r w).card := by
  unfold Good Covered at hn
  push Not at hn
  obtain ⟨i,x,hx,y,hy,j,hj,ho,hn⟩ := hn
  obtain ⟨x,hx',rfl⟩ := mem_image.mp hx
  obtain ⟨y,hy',rfl⟩ := mem_image.mp hy
  obtain ⟨hx',hx1⟩ := mem_filter.mp hx'
  obtain ⟨hy',hy1⟩ := mem_filter.mp hy'
  have hlo := hx1.trans hy1.symm
  have hne : x ≠ y := by
    rintro rfl
    rw [sub_self,addOrderOf_zero] at ho
    exact (Nat.one_lt_pow (by have := (mem_Icc.mp hj).1; omega) hq.one_lt).ne ho
  have ho' : addOrderOf (r^2 • (x-y)) = q^j := by
    rw [scaled_order (he.trans (mul_comm ..)),red_sub (show h ∣ N from ⟨_,he⟩),ho]
  have h0 := mt (pureZero_iff hqd hj ho').mpr hn
  have hxy : red (r^2) x ≠ red (r^2) y :=
    fun h => h0 (unphase_exact u.hr he u.hc hs hx' hy' hne h)
  have hcon (w v : ZMod N) : (fiber B r w).card ≡ (fiber B r v).card [MOD q] := by
    rw [← Nat.sub_add_cancel (mem_Icc.mp hj).1] at ho'
    apply prime_mod hq ho'
    simp only [coeff,charPair_red (he.trans (mul_comm ..)),red_sub (show h ∣ N from ⟨_,he⟩)]
    exact cross_same_low u.hr he u.hc hs hx' hy' hxy hlo w v
  have hrn : r ∣ N := (dvd_pow_self r (by decide : 2 ≠ 0)).trans
    (by rw [he]; exact dvd_mul_left ..)
  let f := fun i : ZMod r => (lowSet B i).card
  have hsum : ∑ t, f t = c*r :=
    (card_eq_sum_card_fiberwise (f := red r) (t := univ)
      (by intro i _; simp) (s := B)).symm.trans (hs.2.1.symm.trans hk)
  intro w
  constructor
  · by_contra hem
    exact h0 (same_low_empty u.hr he u.hc hs ⟨w,not_nonempty_iff_eq_empty.mp hem⟩
      hx' hy' hne hlo)
  · have h1 : (↑(∑ i, f i) : ZMod q) = ↑(r*(fiber B r w).card) := by
      have hh' (t : ZMod r) : (↑(f t) : ZMod q) = ↑(fiber B r w).card := by
        rw [ZMod.natCast_eq_natCast_iff,show f t = _ from rfl]
        unfold f
        rw [lowSet_eq hrn]
        exact hcon _ _
      rw [Nat.cast_sum]
      simp only [hh',sum_const,card_univ,ZMod.card,nsmul_eq_mul,Nat.cast_mul]
    apply (u.hrc.of_dvd_right hd).symm.dvd_of_dvd_mul_left (m := r)
    rw [← ZMod.natCast_eq_zero_iff,← h1,hsum,ZMod.natCast_eq_zero_iff]
    exact dvd_mul_of_dvd_left hd _

theorem one_good (g : Multi p q r t) (hh : h = (p*q)^2) (he : N = h*r^2)
    (hs : IsSpectralPair N A B) (hk : A.card = p*q*t*r) (ha : Low r A)
    (ht : t < r) : Good h r p A B ∨ Good h r q A B := by
  let u := g.params hh
  have hp2 : p^2 ∣ N := by rw [he,hh,mul_pow]; exact dvd_mul_of_dvd_left (dvd_mul_right ..) _
  have hq2 : q^2 ∣ N := by rw [he,hh,mul_pow]; exact dvd_mul_of_dvd_left (dvd_mul_left ..) _
  by_contra! hn
  have hp := bad_axis u he hs hk g.hp hp2 (dvd_mul_of_dvd_left (dvd_mul_right ..) _) hn.1
  have hq := bad_axis u he hs hk g.hq hq2 (dvd_mul_of_dvd_left (dvd_mul_left ..) _) hn.2
  have hrn : r ∣ N := (dvd_pow_self r (by decide : 2 ≠ 0)).trans
    (by rw [he]; exact dvd_mul_left ..)
  have hle (i : ZMod r) : p*q*r ≤ (lowSet B i).card := by
    let w := (i.val : ZMod N)
    rw [lowSet_eq hrn]
    have hv := cut_dvd u.hr he u.hc (by decide) (j := 1) (by decide) hs 0 w
    change B.card ∣ (fiber B (r^1) w).card * (fiber A (r^1) 0).card at hv
    rw [← hs.2.1,hk,pow_one,size_low u.hr he u.hc hk ha,mul_comm (p*q*t) r] at hv
    have hrw := Nat.dvd_of_mul_dvd_mul_right u.cp hv
    exact Nat.le_of_dvd (card_pos.mpr (hp w).1)
      (g.toGap3.cop.symm.mul_dvd_of_dvd_of_dvd
        (((Nat.coprime_primes g.hp g.hq).mpr g.hpq.ne).mul_dvd_of_dvd_of_dvd
          (hp w).2 (hq w).2) hrw)
  have hsum : ∑ i : ZMod r, (lowSet B i).card = p*q*t*r :=
    (card_eq_sum_card_fiberwise (f := red r) (t := univ)
      (by intro i _; simp) (s := B)).symm.trans (hs.2.1.symm.trans hk)
  have hle' := sum_le_sum (s := univ) (fun i _ => hle i)
  rw [hsum,sum_const,card_univ,ZMod.card,smul_eq_mul,mul_comm r] at hle'
  exact (Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left ht
    (Nat.mul_pos g.hp.pos g.hq.pos)) g.hr.pos).not_ge hle'

end Independent.Case210
