module
public import Fuglede.GeneralLift

/-! The common-complement property at every cardinality in two-prime squares. -/
@[expose] public section
namespace Independent
open Finset FugledeCyclic
variable {N p q r m : ℕ} [NeZero N]

theorem common_pair_square (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (he : N = (p*q)^2) : Common N m := by
  have : NeZero (p^2) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have : NeZero (q^2) := ⟨pow_ne_zero _ hq.ne_zero⟩
  have hc := (Nat.coprime_primes hp hq).mpr hpq.ne
  have hq2 := hp.two_le.trans_lt hpq
  rw [mul_pow] at he
  by_cases hq' : q ∣ m
  case neg =>
    exact common_missing_odd hq hq2 he (hc.symm.pow_right 2) hq' (common_square hp rfl)
  by_cases hp' : p ∣ m
  · apply common_two_saturated hp hq hpq (s := 1) (by rwa [mul_one]) (by simp) (by simp)
    rw [mul_one]
    exact hc.mul_dvd_of_dvd_of_dvd hp' hq'
  rcases hp.two_le.eq_or_lt with h2|hodd
  case inr =>
    exact common_missing_odd hp hodd (he.trans (mul_comm ..)) (hc.pow_right 2) hp'
      (common_square hq rfl)
  subst p
  by_cases hq'' : q^2 ∣ m
  · exact common_saturated hp he (hc.pow_right 2) hq''
  by_cases hbig : 2^2 < m
  · exact common_large hq hq2 he (hc.symm.pow_right 2) hq' hq'' hbig (common_square hp rfl)
  have hm : m = 3 := by
    have hh : 2 ≤ m := le_trans hpq.le (Nat.le_of_dvd
      (show 0 < m by by_contra! h; exact hp' (by rw [Nat.eq_zero_of_le_zero h]; simp)) hq')
    omega
  apply common_from_projection (show N = 4*q^2 from he)
    ((hc.pow_left 2).pow_right 2) _ (common_square hq rfl)
  intro A B ha hs
  exact project_three he hs (ha.trans hm)

theorem miss_third (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hpq : p < q)
    (hpr : p ≠ r) (hqr : q ≠ r) (hr2 : 2 < r)
    (he : N = (p*q*r)^2) (hn : ¬ r ∣ m) : Common N m := by
  have : NeZero ((p*q)^2) := ⟨pow_ne_zero _ (Nat.mul_pos hp.pos hq.pos).ne'⟩
  have hc := ((Nat.coprime_primes hr hp).mpr hpr.symm).mul_right
    ((Nat.coprime_primes hr hq).mpr hqr.symm)
  rw [mul_pow (p*q)] at he
  exact common_missing_odd hr hr2 he (hc.pow_right _) hn (common_pair_square hp hq hpq rfl)

theorem saturated_third (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hpq : p < q)
    (hpr : p ≠ r) (hqr : q ≠ r)
    (he : N = (p*q*r)^2) (hp' : p ∣ m) (hq' : q ∣ m) (hr' : r^2 ∣ m) : Common N m := by
  have hcp := (Nat.coprime_primes hp hr).mpr hpr
  have hcq := (Nat.coprime_primes hq hr).mpr hqr
  have ha := (Nat.coprime_primes hp hq).mpr hpq.ne
  have hdiv := (hcp.pow_right 2).mul_dvd_of_dvd_of_dvd hp' hr'
  have hd := (ha.mul_left (hcq.symm.pow_left 2)).mul_dvd_of_dvd_of_dvd hdiv hq'
  exact common_two_saturated hp hq hpq (by rw [he]; ring) (hcp.pow_right _) (hcq.pow_right _) hd

theorem large_remaining (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p < q) (hqr : q < r) (he : N = (p*q*r)^2)
    (hd : r ∣ m) (hn : ¬r^2 ∣ m) (hb : (p*q)^2 < m) : Common N m := by
  have : NeZero ((p*q)^2) := ⟨pow_ne_zero _ (Nat.mul_pos hp.pos hq.pos).ne'⟩
  have hc := ((Nat.coprime_primes hr hp).mpr (hpq.trans hqr).ne').mul_right
    ((Nat.coprime_primes hr hq).mpr hqr.ne')
  rw [mul_pow (p*q)] at he
  exact common_large hr (hq.two_le.trans_lt hqr) he (hc.pow_right 2) hd hn hb
    (common_pair_square hp hq hpq rfl)

theorem partial_all (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p < q) (hqr : q < r) (he : N = (p*q*r)^2)
    {A B : Finset (ZMod N)} (hs : IsSpectralPair N A B)
    (hcase : (¬r ∣ A.card) ∨ (¬q ∣ A.card) ∨ (2 < p ∧ ¬p ∣ A.card) ∨
      (p ∣ A.card ∧ (p^2 ∣ A.card ∨ q^2 ∣ A.card ∨ r^2 ∣ A.card)) ∨
      (r ∣ A.card ∧ ¬r^2 ∣ A.card ∧ (p*q)^2 < A.card) ∨ A.card = p*q*r) : Tiles N A := by
  have hpr := hpq.trans hqr
  by_cases hr' : r ∣ A.card
  case neg => exact (miss_third hp hq hr hpq hpr.ne hqr.ne (hq.two_le.trans_lt hqr) he hr').tiles rfl hs
  by_cases hq' : q ∣ A.card
  case neg =>
    exact (miss_third hp hr hq hpr hpq.ne hqr.ne' (hp.two_le.trans_lt hpq)
      (by rw [he]; ring) hq').tiles rfl hs
  rcases hcase with hn|hn|⟨h2,hn⟩|⟨hp',h2|h2|h2⟩|⟨hd,hn,hb⟩|hk
  · exact (hn hr').elim
  · exact (hn hq').elim
  · exact (miss_third hq hr hp hqr hpq.ne' hpr.ne' h2 (by rw [he]; ring) hn).tiles rfl hs
  · exact (saturated_third hq hr hp hqr hpq.ne' hpr.ne' (by rw [he]; ring) hq' hr' h2).tiles rfl hs
  · exact (saturated_third hp hr hq hpr hpq.ne hqr.ne' (by rw [he]; ring) hp' hr' h2).tiles rfl hs
  · exact (saturated_third hp hq hr hpq hpr.ne hqr.ne he hp' hq' h2).tiles rfl hs
  · exact (large_remaining hp hq hr hpq hqr he hd hn hb).tiles rfl hs
  · exact (three_prime_tiles hp hq hr hpq hqr he hk hs).1

end Independent
