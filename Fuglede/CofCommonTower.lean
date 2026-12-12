module
public import Fuglede.MultiResidual
public import Fuglede.CofCommonLift

/-! Only missing odd factors are erased. Thus for (p q r)² the amount
that remains after dividing by the size is at most p q r when p is odd,
and at most 4 q r when p = 2. -/
@[expose] public section
namespace Cofactor.Shared
open Independent FugledeCyclic Finset
open scoped Matrix
variable {N p q r t L a : ℕ} [NeZero N]

def weight (p : ℕ) : ℕ := if p = 2 then 4 else p

theorem weight_ge (p : ℕ) : p ≤ weight p := by
  unfold weight; split <;> omega

theorem one_bound : ReductionBound 1 1 := by
  apply untrimmed
  intro m B
  refine ⟨{0},fun A hk hs => tilesWith_of_card_inj ?_ ?_⟩
  · have hupper := card_le_univ A
    rw [ZMod.card] at hupper
    rw [card_singleton,mul_one]
    exact Nat.le_antisymm hupper (card_pos.mpr hs.1)
  · intro x _ y _ _ _ _ _ _
    exact Subsingleton.elim _ _

theorem keep_full {H K m : ℕ} [NeZero H] (h : H ≤ K*m) (ht : Common H m) :
    ∃ d u : ℕ, ∃ _hd : NeZero d,
      H = d*u ∧ d.Coprime u ∧ ¬2 ∣ u ∧ u.Coprime m ∧ d ≤ K*m ∧ Common d m :=
  ⟨H,1,inferInstance,by simp,by simp,by decide,by simp,h,ht⟩

theorem odd_sq {s : ℕ} (hs : s.Prime) (h : 2 < s) : ¬2 ∣ s^2 :=
  Nat.prime_two.coprime_iff_not_dvd.mp (((Nat.coprime_primes Nat.prime_two hs).mpr h.ne).pow_right _)

theorem prime_bound (hp : p.Prime) : ReductionBound (p^2) (weight p) := by
  have : NeZero (p^2) := ⟨pow_ne_zero _ hp.ne_zero⟩
  rcases hp.two_le.eq_or_lt with h|h
  · subst p
    exact untrimmed (fun _ => common_square Nat.prime_two rfl)
  intro m hm
  by_cases hd : p ∣ m
  · apply keep_full _ (common_square hp rfl)
    rw [pow_two]
    exact Nat.mul_le_mul (weight_ge p) (Nat.le_of_dvd hm hd)
  exact drop_odd one_bound (one_mul _).symm (by simp) (odd_sq hp h)
    ((hp.coprime_iff_not_dvd.mpr hd).pow_left _) (hp.pos.trans_le (weight_ge p)) hm

theorem threshold (hp : p.Prime) {d m : ℕ} (hd : d ∣ m) (hm : 0 < m)
    (hc : p.Coprime d) (hp' : p ∣ m ∨ p = 2) :
    (p*d)^2 ≤ (weight p*d)*m := by
  rcases hp' with h|h
  · rw [pow_two]
    exact Nat.mul_le_mul (Nat.mul_le_mul_right _ (weight_ge p))
      (Nat.le_of_dvd hm (hc.mul_dvd_of_dvd_of_dvd h hd))
  · subst p
    rw [show (2*d)^2 = 4*d*d by ring]
    exact Nat.mul_le_mul_left (4*d) (Nat.le_of_dvd hm hd)

theorem pair_bound (hp : p.Prime) (hq : q.Prime) (hpq : p < q) :
    ReductionBound ((p*q)^2) (weight p*q) := by
  have : NeZero ((p*q)^2) := ⟨pow_ne_zero _ (Nat.mul_pos hp.pos hq.pos).ne'⟩
  have h2q := hp.two_le.trans_lt hpq
  have hpw := hp.pos.trans_le (weight_ge p)
  have hc := (Nat.coprime_primes hp hq).mpr hpq.ne
  intro m hm
  by_cases dq : q ∣ m
  case neg =>
    exact drop_odd (prime_bound hp) (mul_pow ..) ((hc.pow_left _).pow_right _)
      (odd_sq hq h2q) ((hq.coprime_iff_not_dvd.mpr dq).pow_left _)
      (Nat.le_mul_of_pos_right _ hq.pos) hm
  by_cases dp : p ∣ m ∨ p = 2
  · exact keep_full (threshold hp dq hm hc dp) (common_pair_square hp hq hpq rfl)
  obtain ⟨dp,hn⟩ := not_or.mp dp
  have h2p : 2 < p := hp.two_le.lt_of_ne (Ne.symm hn)
  have hle : weight q ≤ weight p*q := by
    rw [show weight q = q by simp [weight,h2q.ne']]
    exact Nat.le_mul_of_pos_left _ hpw
  exact drop_odd (prime_bound hq) (by ring) ((hc.symm.pow_left 2).pow_right 2)
    (odd_sq hp h2p) ((hp.coprime_iff_not_dvd.mpr dp).pow_left _) hle hm

theorem three_prime_bound (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p < q) (hqr : q < r) : ReductionBound ((p*q*r)^2) (weight p*q*r) := by
  have : NeZero ((p*q*r)^2) :=
    ⟨pow_ne_zero _ (Nat.mul_pos (Nat.mul_pos hp.pos hq.pos) hr.pos).ne'⟩
  have hpr := hpq.trans hqr
  have h2q := hp.two_le.trans_lt hpq
  have hpw := hp.pos.trans_le (weight_ge p)
  have cpq := (Nat.coprime_primes hp hq).mpr hpq.ne
  have cpr := (Nat.coprime_primes hp hr).mpr hpr.ne
  have cqr := (Nat.coprime_primes hq hr).mpr hqr.ne
  intro m hm
  by_cases dr : r ∣ m
  case neg =>
    exact drop_odd (pair_bound hp hq hpq) (mul_pow ..)
      (((cpr.mul_left cqr).pow_left 2).pow_right 2) (odd_sq hr (h2q.trans hqr))
      ((hr.coprime_iff_not_dvd.mpr dr).pow_left _) (Nat.le_mul_of_pos_right _ hr.pos) hm
  by_cases dq : q ∣ m
  case neg =>
    have hle := Nat.mul_le_mul_right r (Nat.le_mul_of_pos_right (weight p) hq.pos)
    exact drop_odd (pair_bound hp hr hpr) (by ring)
      (((cpq.mul_left cqr.symm).pow_left 2).pow_right 2) (odd_sq hq h2q)
      ((hq.coprime_iff_not_dvd.mpr dq).pow_left _) hle hm
  by_cases dp : p ∣ m ∨ p = 2
  · have hbound := threshold hp (cqr.mul_dvd_of_dvd_of_dvd dq dr) hm (cpq.mul_right cpr) dp
    rw [← mul_assoc,← mul_assoc] at hbound
    exact keep_full hbound (three_prime_common hp hq hr hpq hqr rfl m)
  obtain ⟨dp,hn⟩ := not_or.mp dp
  have h2p : 2 < p := hp.two_le.lt_of_ne (Ne.symm hn)
  have hle : weight q*r ≤ weight p*q*r := by
    rw [show weight q = q by simp [weight,h2q.ne']]
    exact Nat.mul_le_mul_right r (Nat.le_mul_of_pos_left _ hpw)
  exact drop_odd (pair_bound hq hr hqr) (by ring) (((cpq.mul_right cpr).symm.pow_left 2).pow_right 2)
    (odd_sq hp h2p) ((hp.coprime_iff_not_dvd.mpr dp).pow_left _) hle hm

/-- The conclusion retains the bound for another extension. -/
theorem four_prime_bound (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p < q) (hqr : q < r) (hL : L.Prime) (hbig : weight p*q*r < L)
    (ha : 0 < a) :
    ReductionBound ((p*q*r)^2*L^a) (weight p*q*r*L^(a-1)) := by
  have hsmall := (Nat.mul_le_mul_right r (Nat.mul_le_mul_right q (weight_ge p))).trans_lt hbig
  have h2L := (hp.two_le.trans ((Nat.le_mul_of_pos_right _ hq.pos).trans
      (Nat.le_mul_of_pos_right _ hr.pos))).trans_lt hsmall
  have hc := hL.coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt (Nat.mul_pos (Nat.mul_pos hp.pos hq.pos) hr.pos) hsmall)
  exact (three_prime_bound hp hq hr hpq hqr).grow hL h2L (hc.pow_right _) hbig ha rfl

theorem four_prime_common (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p < q) (hqr : q < r) (hL : L.Prime) (hbig : weight p*q*r < L)
    (ha : 0 < a) (he : N = (p*q*r)^2*L^a) (m : ℕ) : Common N m :=
  (show ReductionBound N (weight p*q*r*L^(a-1)) by
    rw [he]; exact four_prime_bound hp hq hr hpq hqr hL hbig ha).common m

theorem four_prime_odd (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hp2 : 2 < p) (hpq : p < q) (hqr : q < r) (hL : L.Prime) (hbig : p*q*r < L)
    (ha : 0 < a) (he : N = (p*q*r)^2*L^a) (m : ℕ) : Common N m :=
  four_prime_common hp hq hr hpq hqr hL (by simpa [weight,hp2.ne'] using hbig) ha he m

theorem four_prime_two (hq : q.Prime) (hr : r.Prime)
    (h2q : 2 < q) (hqr : q < r) (hL : L.Prime) (hbig : 4*q*r < L)
    (ha : 0 < a) (he : N = (2*q*r)^2*L^a) (m : ℕ) : Common N m :=
  four_prime_common Nat.prime_two hq hr h2q hqr hL hbig ha he m

end Cofactor.Shared
