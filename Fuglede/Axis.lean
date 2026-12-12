module
public import Fuglede.NarrowAvoid
public import Fuglede.Case210

/-! The order of the smaller coordinates may change. -/
@[expose] public section
namespace Independent.Sizes
open Finset FugledeCyclic OddReduction
variable {p q r h t : ℕ} [NeZero h] [NeZero r] {F : ZMod r → Finset (ZMod h)}

structure Axes (p q r t : ℕ) : Prop where
  hp : p.Prime
  hq : q.Prime
  hr : r.Prime
  hp2 : 2 < p
  hq2 : 2 < q
  hpr : p < r
  hqr : q < r
  hpq : p ≠ q
  htr : r < p*q
  ht : 1 < t
  hc : t.Coprime (p*q*r)

omit [NeZero r] in
theorem Narrow.axes (g : Narrow p q r t) : Axes p q r t :=
  ⟨g.hp,g.hq,g.hr,g.hp2,g.hp2.trans g.hpq,g.hpr,g.hqr,g.hpq.ne,g.hrn,g.ht2,g.hcop⟩

omit [NeZero r] in
theorem Axes.swap (g : Axes p q r t) : Axes q p r t :=
  ⟨g.hq,g.hp,g.hr,g.hq2,g.hp2,g.hqr,g.hpr,g.hpq.symm,by rw [mul_comm]; exact g.htr,
    g.ht,by rw [mul_comm q p]; exact g.hc⟩

omit [NeZero r] in
theorem Axes.cop (g : Axes p q r t) : p.Coprime q := (Nat.coprime_primes g.hp g.hq).mpr g.hpq

omit [NeZero r] in
theorem Axes.positive (g : Axes p q r t) : 0 < t := lt_trans Nat.zero_lt_one g.ht

omit [NeZero r] in
theorem Axes.nondiv (g : Axes p q r t) : ¬p ∣ q*t*r :=
  g.hp.coprime_iff_not_dvd.mp ((g.cop.mul_right
    (g.hc.symm.of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right ..) r))).mul_right
    ((Nat.coprime_primes g.hp g.hr).mpr g.hpr.ne))

omit [NeZero h] [NeZero r] in
theorem Axes.big (g : Axes p q r t) (hh : h = (p*q)^2) : h < p*(p*q*t*r) := by
  rw [hh,pow_two,show p*(p*q*t*r) = p*q*(p*(t*r)) by ac_rfl]
  exact Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_left
    (g.hqr.trans_le (Nat.le_mul_of_pos_left _ g.positive)) g.hp.pos) (Nat.mul_pos g.hp.pos g.hq.pos)

omit [NeZero h] [NeZero r] in
theorem Axes.params (g : Axes p q r t) (hh : h = (p*q)^2) :
    Parameters h (p*q*t) r := by
  have hc := ((Nat.coprime_primes g.hr g.hp).mpr g.hpr.ne').mul_right
    ((Nat.coprime_primes g.hr g.hq).mpr g.hqr.ne')
  exact ⟨g.hr,g.hq2.trans g.hqr,hh.symm ▸ hc.pow_right _,
    hc.mul_right (g.hc.symm.of_dvd_left (dvd_mul_left ..)),
    Nat.mul_pos (Nat.mul_pos g.hp.pos g.hq.pos) g.positive⟩

theorem Axes.dichotomy {n : ℕ} (g : Axes p q r t) (hh : h = (p*q)^2) (hm : Many F n) :
    Hit F h ∨ FixedLow p F ∨ FixedLow q F := by
  rcases lt_or_gt_of_ne g.hpq with h|h
  · exact hit_or_fixed ⟨g.hp,g.hq,g.hr,h,g.hqr,g.htr⟩ hh hm
  have hv := hit_or_fixed (p := q) (q := p) ⟨g.hq,g.hp,g.hr,h,g.hpr,g.swap.htr⟩
    (hh.trans (by rw [mul_comm])) hm
  exact hv.imp_right Or.symm

omit [NeZero r] in
theorem section_limit (hp : p.Prime) (hq : q.Prime) (hc : p.Coprime q)
    (hh : h = (p*q)^2) {S : Finset (ZMod h)}
    (ha : ∀ x ∈ S, ∀ y ∈ S, addOrderOf (x-y) ≠ q) (a : ZMod h) :
    (sectionAt q S a).card ≤ p^2 := by
  have : NeZero (p^2) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have he : h = q*(p^2*q) := by rw [hh]; ring
  let T := sectionAt q S a
  have hi : Set.InjOn (red (N := h) (p^2)) ↑T := by
    intro x hx y hy hxy
    have h1 := (red_mul_iff (hc.pow_left 2) x y).mpr
      ⟨hxy,(mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm⟩
    have hd := (order_dvd_iff_modEq hq.pos he (x := x) (y := y)).mpr ((red_eq_iff ..).mp h1)
    have ho := ((Nat.dvd_prime hq).mp hd).resolve_right
      (ha _ (mem_filter.mp hx).1 _ (mem_filter.mp hy).1)
    have hu := addOrderOf_dvd_iff_nsmul_eq_zero.mp (dvd_of_eq ho)
    rwa [one_smul,sub_eq_zero] at hu
  change T.card ≤ p^2
  rw [← card_image_of_injOn hi]
  simpa only [ZMod.card] using card_le_univ (T.image (red (p^2)))

end Independent.Sizes
