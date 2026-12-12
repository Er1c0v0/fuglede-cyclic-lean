module
public import Fuglede.CubicMain
public import Fuglede.OddPowerCommon
/-! The odd sizes in groups with a factor 4. The pivot r occurs once in
the cardinalities q*r and 3*q*r even when its ambient exponent is larger. -/
@[expose] public section
namespace Short
open Independent FugledeCyclic Cofactor.Cubic Finset
variable {N a b n p q r m : ℕ} [NeZero N]

theorem one_qr (hq : q.Prime) (hr : r.Prime) (h2q : 2 < q) (hqr : q < r)
    (ha : 0 < a) (he : N = 2^a*q^2*r) : Common N (q*r) := by
  have h := OddPower.odd_saturated hq hr h2q hqr
    (a := a) (n := 1) (N := N) (by rw [pow_one,he,mul_assoc]) ha
  rwa [pow_one] at h

theorem powers_qr (hq : q.Prime) (hr : r.Prime) (h2q : 2 < q) (hqr : q < r)
    (ha : 0 < a) (hn : 0 < n) (he : N = 2^a*q^2*r^n) : Common N (q*r) := by
  have : NeZero r := ⟨hr.ne_zero⟩
  have : NeZero (2^a*q^2) := ⟨(Nat.mul_pos (pow_pos (by decide) a) (pow_pos hq.pos 2)).ne'⟩
  have : NeZero (2^a*q^2*r) := ⟨(Nat.mul_pos (NeZero.pos (2^a*q^2)) hr.pos).ne'⟩
  have hc := (Nat.coprime_primes hr Nat.prime_two).mpr (h2q.trans hqr).ne'
  have hc' := (Nat.coprime_primes hr hq).mpr hqr.ne'
  exact transfer_small hr (h2q.trans hqr) hq.pos hqr he
    ((hc.pow_right a).mul_right (hc'.pow_right 2)) hn (one_qr hq hr h2q hqr ha rfl)

/-- A size prime need not divide the ambient order in order to run the descent. -/
theorem powers_three (hq : q.Prime) (hr : r.Prime) (h3q : 3 < q) (hqr : q < r)
    (hn : 0 < n) (he : N = 4*q^b*r^n) : Common N (3*q*r) := by
  have : NeZero r := ⟨hr.ne_zero⟩
  have : NeZero (4*r) := ⟨(Nat.mul_pos (by decide) hr.pos).ne'⟩
  have : NeZero (4*q^b) := ⟨(Nat.mul_pos (by decide) (pow_pos hq.pos b)).ne'⟩
  have : NeZero (4*q^b*r) := ⟨(Nat.mul_pos (NeZero.pos (4*q^b)) hr.pos).ne'⟩
  have hc := (Nat.coprime_primes Nat.prime_two hr).mpr (show 2 < r by omega).ne
  have hd := (Nat.coprime_primes hq hr).mpr hqr.ne
  have hq4 : q.Coprime 4 :=
    ((Nat.coprime_primes hq Nat.prime_two).mpr (show q ≠ 2 by omega)).pow_right 2
  have hq3 := (Nat.coprime_primes hq (show Nat.Prime 3 by decide)).mpr h3q.ne'
  have hsmall : Common (4*r) (3*r) :=
    common_saturated Nat.prime_two rfl hc (dvd_mul_left ..)
  have hlt : 4*r < q*(3*r) := by
    rw [← mul_assoc]
    exact Nat.mul_lt_mul_of_pos_right (by omega) hr.pos
  have hmid : Common (4*q^b*r) (3*q*r) := by
    have hi := lift_common (b := 1) hq (by omega)
      (show 4*q^b*r = (4*r)*q^b by ac_rfl) (hq4.mul_right hd) (hq3.mul_right hd) hlt hsmall
    rwa [pow_one,show q*(3*r)=3*q*r by ac_rfl] at hi
  exact transfer_common (by decide : Nat.Prime 3) hq hr h3q hqr he
    ((hc.symm.pow_right 2).mul_right (hd.symm.pow_right b)) hn hmid

theorem no_three (hq : q.Prime) (hr : r.Prime) (h3q : 3 < q) (hqr : q < r)
    (hn : 0 < n) (he : N = 4*q^b*r^n) {A B : Finset (ZMod N)}
    (hs : IsSpectralPair N A B) (hk : A.card = 3*q*r) : False := by
  obtain ⟨T,hT⟩ := (powers_three hq hr h3q hqr hn he).tiles hk hs
  have h3 : Nat.Prime 3 := by decide
  have hc3 : Nat.Coprime 3 4 := by decide
  have hcop := (hc3.mul_right (((Nat.coprime_primes h3 hq).mpr h3q.ne).pow_right b)).mul_right
    (((Nat.coprime_primes h3 hr).mpr (h3q.trans hqr).ne).pow_right n)
  apply h3.coprime_iff_not_dvd.mp hcop
  rw [← he,← hT.card,hk]
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right ..) _) _

theorem root (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hpq : p < q) (hqr : q < r)
    (he : N = (p*q*r)^2) : Common N (p*q*r) :=
  larger_exponents (b := 2) (n := 2) hp hq hr hpq hqr (by decide)
    (he.trans (by rw [mul_pow,mul_pow]))

end Short
