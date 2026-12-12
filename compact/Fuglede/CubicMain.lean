module
public import Fuglede.CubicPosition

/-! Common complements for size p*q*r with unrestricted positive exponents
on the two larger prime factors. -/
@[expose] public section
namespace Cofactor.Cubic
open Independent FugledeCyclic Finset
open scoped Matrix
variable {N p q r a b n : ℕ} [NeZero N] {A B : Finset (ZMod N)}

theorem flexible_common (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p < q) (hqr : q < r) (ha : p^a < p*q)
    (hn : 0 < n) (he : N = p^a*q^b*r^n) : Common N (p*q*r) := by
  have : NeZero r := ⟨hr.ne_zero⟩
  have : NeZero (p^a*r) := ⟨(Nat.mul_pos (pow_pos hp.pos _) hr.pos).ne'⟩
  have : NeZero (p^a*q^b) := ⟨(Nat.mul_pos (pow_pos hp.pos _) (pow_pos hq.pos _)).ne'⟩
  have hpr := (Nat.coprime_primes hp hr).mpr (hpq.trans hqr).ne
  have hqr' := (Nat.coprime_primes hq hr).mpr hqr.ne
  have hqp := (Nat.coprime_primes hq hp).mpr hpq.ne'
  have hc := (hpr.symm.pow_right a).mul_right (hqr'.symm.pow_right b)
  have hsmall : Common (p^a*r) (p*r) := by
    intro B
    exact ⟨coreComplement (p^a*r) p a r (pureZeroLevels _ p a B),
      fun A hk hs => hs.saturated_tiles hp rfl hpr (by rw [hk]; exact dvd_mul_left ..)⟩
  apply transfer_common hp hq hr hpq hqr he hc hn
  have hlt : p^a*r < q*(p*r) := by
    rw [show q*(p*r)=p*q*r by ac_rfl]
    exact Nat.mul_lt_mul_of_pos_right ha hr.pos
  have ht := lift_common (b := 1) hq (hp.two_le.trans_lt hpq)
    (show p^a*q^b*r = p^a*r*q^b by ac_rfl)
    ((hqp.pow_right _).mul_right hqr') (hqp.mul_right hqr') hlt hsmall
  rwa [pow_one,show q*(p*r)=p*q*r by ac_rfl] at ht

theorem larger_exponents (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p < q) (hqr : q < r) (hn : 0 < n) (he : N = p^2*q^b*r^n) :
    Common N (p*q*r) :=
  flexible_common hp hq hr hpq hqr (by rw [pow_two]; exact Nat.mul_lt_mul_of_pos_left hpq hp.pos)
    hn he

end Cofactor.Cubic
