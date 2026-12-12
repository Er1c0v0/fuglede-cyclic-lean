module
public import Fuglede.ShortCases
public import Fuglede.CofAll

/-! Classification by cardinality. Each positive branch constructs Common
directly. The case of a cofactor coprime to all three odd primes uses the
axis argument. -/
@[expose] public section
namespace Short
open Independent FugledeCyclic Finset
variable {N p q r m : ℕ} [NeZero N]

omit [NeZero N] in
theorem factor_coprime {s u k : ℕ} (hp : s.Prime) (hd : s ∣ u) (hn : ¬s^2 ∣ u*k) :
    k.Coprime s := by
  apply Nat.Coprime.symm
  apply hp.coprime_iff_not_dvd.mpr
  intro h
  exact hn (by rw [pow_two]; exact Nat.mul_dvd_mul hd h)

theorem even_square (hq : q.Prime) (hr : r.Prime) (h2q : 2 < q) (hqr : q < r)
    (he : N = (2*q*r)^2) (hm : 0 < m) (dq : q ∣ m) (dr : r^2 ∣ m) : Common N m := by
  have : NeZero ((2*r)^2) := ⟨pow_ne_zero _ (Nat.mul_pos (by decide) hr.pos).ne'⟩
  have hc := (Nat.coprime_primes hq hr).mpr hqr.ne
  have hcq := (Nat.coprime_primes hq Nat.prime_two).mpr h2q.ne'
  have hcr := (Nat.coprime_primes hr Nat.prime_two).mpr (h2q.trans hqr).ne'
  by_cases hq' : q^2 ∣ m
  · exact common_saturated Nat.prime_two (by rw [he]; ring)
      ((hcq.symm.pow_right 2).mul_right (hcr.symm.pow_right 2))
      (((hc.pow_left 2).pow_right 2).mul_dvd_of_dvd_of_dvd hq' dr)
  by_cases hbig : (2*r)^2 < m
  · exact common_large hq h2q (show N = (2*r)^2*q^2 by rw [he]; ring)
      ((hcq.mul_right hc).pow_right 2) dq hq' hbig
      (common_pair_square Nat.prime_two hr (h2q.trans hqr) rfl)
  obtain ⟨k,hk⟩ := (hc.pow_right 2).mul_dvd_of_dvd_of_dvd dq dr
  have hk0 := Nat.pos_of_mul_pos_left (hk ▸ hm : 0 < q*r^2*k)
  have hh : q*k ≤ 4 := by
    push Not at hbig
    rw [hk,mul_pow,mul_right_comm q] at hbig
    exact Nat.le_of_mul_le_mul_right hbig (pow_pos hr.pos _)
  have heq : k = 1 := by have := Nat.mul_le_mul_right k h2q; omega
  rw [hk,heq,mul_one]
  exact Cofactor.Cubic.OddPower.odd_saturated hq hr h2q hqr (a := 2) (by rw [he]; ring) (by decide)

theorem even (hq : q.Prime) (hr : r.Prime) (h2q : 2 < q) (hqr : q < r)
    (he : N = (2*q*r)^2) (hm : 0 < m) (dq : q ∣ m) (dr : r ∣ m) : Common N m := by
  by_cases hrr : r^2 ∣ m
  · exact even_square hq hr h2q hqr he hm dq hrr
  by_cases hbig : (2*q)^2 < m
  · exact large_remaining Nat.prime_two hq hr h2q hqr he dr hrr hbig
  obtain ⟨k,hk⟩ := ((Nat.coprime_primes hq hr).mpr hqr.ne).mul_dvd_of_dvd_of_dvd dq dr
  have hk0 := Nat.pos_of_mul_pos_left (hk ▸ hm : 0 < q*r*k)
  have hh : r*k ≤ 4*q := by
    push Not at hbig
    rw [hk,mul_pow,show 2^2 = 4 by decide,pow_two,← mul_assoc 4,mul_comm 4 q,
      mul_assoc q 4,mul_assoc] at hbig
    exact Nat.le_of_mul_le_mul_left hbig hq.pos
  have hklt : k < 4 := by
    by_contra! h
    have hlt := (Nat.mul_lt_mul_of_pos_left hqr (by decide : 0 < 4)).trans_le
      (Nat.mul_le_mul_right r h)
    rw [mul_comm k r] at hlt
    exact hlt.not_ge hh
  rw [hk]
  rcases (show k=1 ∨ k=2 ∨ k=3 by omega) with h|h|h
  · rw [h,mul_one]
    exact powers_qr hq hr h2q hqr (a := 2) (n := 2) (by decide) (by decide) (by rw [he]; ring)
  · rw [h,mul_comm _ 2,←mul_assoc]
    exact root Nat.prime_two hq hr h2q hqr he
  · rw [h,mul_comm _ 3,←mul_assoc]
    rw [h] at hh
    have h3q : 3 < q := by
      by_contra! hu
      have hr4 : r = 4 := by omega
      exact absurd (hr4 ▸ hr : Nat.Prime 4) (by decide)
    exact powers_three hq hr h3q hqr (n := 2) (b := 2) (by decide) (by rw [he]; ring)

theorem odd (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hp2 : 2 < p) (hpq : p < q) (hqr : q < r) (he : N = (p*q*r)^2)
    (hm : 0 < m) (dp : p ∣ m) (dq : q ∣ m) (dr : r ∣ m) : Common N m := by
  have hpr := hpq.trans hqr
  by_cases hp' : p^2 ∣ m
  · exact saturated_third hq hr hp hqr hpq.ne' hpr.ne' (by rw [he]; ring) dq dr hp'
  by_cases hq' : q^2 ∣ m
  · exact saturated_third hp hr hq hpr hpq.ne hqr.ne' (by rw [he]; ring) dp dr hq'
  by_cases hr' : r^2 ∣ m
  · exact saturated_third hp hq hr hpq hpr.ne hqr.ne he dp dq hr'
  have cpq := (Nat.coprime_primes hp hq).mpr hpq.ne
  have cpr := (Nat.coprime_primes hp hr).mpr hpr.ne
  have cqr := (Nat.coprime_primes hq hr).mpr hqr.ne
  obtain ⟨k,hk⟩ := (cpr.mul_left cqr).mul_dvd_of_dvd_of_dvd
    (cpq.mul_dvd_of_dvd_of_dvd dp dq) dr
  have hk0 := Nat.pos_of_mul_pos_left (hk ▸ hm : 0 < p*q*r*k)
  rw [hk] at hp' hq' hr' ⊢
  by_cases h : k = 1
  · rw [h,mul_one]
    exact root hp hq hr hpq hqr he
  have hcp := factor_coprime hp (dvd_mul_of_dvd_left (dvd_mul_right ..) r) hp'
  have hcq := factor_coprime hq (dvd_mul_of_dvd_left (dvd_mul_left ..) r) hq'
  have hcr := factor_coprime hr (dvd_mul_left ..) hr'
  intro B
  exact ⟨∅,fun _ ha hs =>
    (Cofactor.exclude_cofactor hp hq hr hp2 hpq hqr he (by omega : 1 < k)
      ((hcp.mul_right hcq).mul_right hcr) hs ha).elim⟩

theorem classify (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p < q) (hqr : q < r) (he : N = (p*q*r)^2) (m : ℕ) : Common N m := by
  by_cases hm : m = 0
  · intro B
    exact ⟨∅,fun _ ha hs => ((card_pos.mpr hs.1).ne' (ha.trans hm)).elim⟩
  have hpr := hpq.trans hqr
  by_cases dr : r ∣ m
  case neg => exact miss_third hp hq hr hpq hpr.ne hqr.ne (hq.two_le.trans_lt hqr) he dr
  by_cases dq : q ∣ m
  case neg =>
    exact miss_third hp hr hq hpr hpq.ne hqr.ne' (hp.two_le.trans_lt hpq) (by rw [he]; ring) dq
  rcases hp.two_le.eq_or_lt with h|h
  · subst p
    exact even hq hr hpq hqr he (Nat.pos_of_ne_zero hm) dq dr
  by_cases dp : p ∣ m
  · exact odd hp hq hr h hpq hqr he (Nat.pos_of_ne_zero hm) dp dq dr
  exact miss_third hq hr hp hqr hpq.ne' hpr.ne' h (by rw [he]; ring) dp

end Short
