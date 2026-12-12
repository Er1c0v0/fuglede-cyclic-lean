module
public import Fuglede.MultiResidual
public import Fuglede.CofAll
public import Fuglede.CofCommonCut
public import Fuglede.CofCommonOdd

/-! A common tiling complement for all sets with the same spectrum. -/
@[expose] public section
namespace Cofactor.Shared
open Independent FugledeCyclic Finset
open scoped Matrix

variable {N p q r m : ℕ} [NeZero N]

omit [NeZero N] in
theorem factor_coprime {s u k : ℕ} (hp : s.Prime) (hd : s ∣ u) (hn : ¬s^2 ∣ u*k) :
    k.Coprime s := by
  apply Nat.Coprime.symm
  apply hp.coprime_iff_not_dvd.mpr
  intro h
  exact hn (by rw [pow_two]; exact Nat.mul_dvd_mul hd h)

omit [NeZero N] in
theorem unique_factor {u k : ℕ} (hk : k ∣ u) (hc : k.Coprime u) : k = 1 :=
  (Nat.gcd_eq_left hk).symm.trans hc.gcd_eq_one

theorem binary_odd_common (hq : q.Prime) (hr : r.Prime) (h2q : 2 < q) (hqr : q < r)
    (he : N = (2*q*r)^2) (hd : m ∣ N) (ho : ¬2 ∣ m) (dq : q ∣ m) (dr : r ∣ m) :
    Common N m := by
  have hc := (Nat.coprime_primes hq hr).mpr hqr.ne
  have h2 := Nat.prime_two.coprime_iff_not_dvd.mpr ho
  by_cases hq' : q^2 ∣ m
  · by_cases hr' : r^2 ∣ m
    · have h2r := (Nat.coprime_primes Nat.prime_two hr).mpr (h2q.trans hqr).ne
      have h2q' := (Nat.coprime_primes Nat.prime_two hq).mpr h2q.ne
      have hu := ((hc.pow_left 2).pow_right 2).mul_dvd_of_dvd_of_dvd hq' hr'
      exact common_saturated Nat.prime_two (by rw [he]; ring)
        ((h2q'.pow_right _).mul_right (h2r.pow_right _)) hu
    have h4 : 4 < r := by
      by_contra! h
      have hu : r = 4 := by omega
      exact absurd (hu ▸ hr : Nat.Prime 4) (by decide)
    have hu := (hc.pow_left 2).mul_dvd_of_dvd_of_dvd hq' dr
    apply large_remaining Nat.prime_two hq hr h2q hqr he dr hr'
    apply lt_of_lt_of_le _ (Nat.le_of_dvd (Nat.pos_of_dvd_of_pos hd (NeZero.pos N)) hu)
    rw [mul_pow,mul_comm (q^2)]
    exact Nat.mul_lt_mul_of_pos_right h4 (pow_pos hq.pos _)
  by_cases hr' : r^2 ∣ m
  · obtain ⟨k,hk⟩ := (hc.pow_right 2).mul_dvd_of_dvd_of_dvd dq hr'
    have hck := h2.symm.of_dvd_left (show k ∣ m by rw [hk]; exact dvd_mul_left ..)
    have hd' : k ∣ 2^2*q := by
      rw [hk,he,show (2*q*r)^2 = q*r^2*(2^2*q) by ring] at hd
      exact Nat.dvd_of_mul_dvd_mul_left (Nat.mul_pos hq.pos (pow_pos hr.pos _)) hd
    rw [hk] at hq'
    have hk' := unique_factor hd' ((hck.pow_right 2).mul_right
      (factor_coprime hq (dvd_mul_right ..) hq'))
    rw [hk,hk',mul_one]
    exact odd_saturated_common hq hr h2q hqr (a := 2) (by rw [he]; ring) (by decide)
  obtain ⟨k,hk⟩ := hc.mul_dvd_of_dvd_of_dvd dq dr
  have hkd : k ∣ m := by rw [hk]; exact dvd_mul_left ..
  have hck := h2.symm.of_dvd_left hkd
  rw [hk] at hq' hr'
  have hcop := (hck.mul_right (factor_coprime hq (dvd_mul_right ..) hq')).mul_right
    (factor_coprime hr (dvd_mul_left ..) hr')
  have hk' := unique_factor (hkd.trans hd) (by rw [he]; exact hcop.pow_right _)
  rw [hk,hk',mul_one]
  exact common_odd_pair hq hr h2q hqr he

theorem common_of_divisor (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p < q) (hqr : q < r) (he : N = (p*q*r)^2) (hd : m ∣ N) : Common N m := by
  have hpr := hpq.trans hqr
  by_cases dr : r ∣ m
  case neg => exact miss_third hp hq hr hpq hpr.ne hqr.ne (hq.two_le.trans_lt hqr) he dr
  by_cases dq : q ∣ m
  case neg =>
    exact miss_third hp hr hq hpr hpq.ne hqr.ne' (hp.two_le.trans_lt hpq) (by rw [he]; ring) dq
  by_cases dp : p ∣ m
  case neg =>
    rcases hp.two_le.eq_or_lt with h2|h2
    · subst p; exact binary_odd_common hq hr hpq hqr he hd dp dq dr
    exact miss_third hq hr hp hqr hpq.ne' hpr.ne' h2 (by rw [he]; ring) dp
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
  rw [hk] at hp' hq' hr'
  have hcp := factor_coprime hp (dvd_mul_of_dvd_left (dvd_mul_right ..) r) hp'
  have hcq := factor_coprime hq (dvd_mul_of_dvd_left (dvd_mul_left ..) r) hq'
  have hcr := factor_coprime hr (dvd_mul_left ..) hr'
  have hkd : k ∣ N := (show k ∣ m by rw [hk]; exact dvd_mul_left ..).trans hd
  have hk' := unique_factor hkd (by rw [he]; exact ((hcp.mul_right hcq).mul_right hcr).pow_right _)
  rw [hk,hk',mul_one]
  exact common_root hp hq hr hpq hqr he

/-- For each size and spectrum, a single supplement tiles every admissible set. -/
theorem three_prime_common (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p < q) (hqr : q < r) (he : N = (p*q*r)^2) (m : ℕ) : Common N m := by
  by_cases hd : m ∣ N
  · exact common_of_divisor hp hq hr hpq hqr he hd
  intro B
  exact ⟨∅,fun A hk hs => False.elim (hd (hk ▸ three_prime_divides hp hq hr hpq hqr he hs))⟩

/-- The spectrum determines a complement even with no size parameter. -/
theorem for_spectrum (hc : ∀ m, Common N m) (B : Finset (ZMod N)) :
    ∃ T : Finset (ZMod N), ∀ A : Finset (ZMod N), IsSpectralPair N A B → TilesWith N A T := by
  obtain ⟨T,hT⟩ := hc B.card B
  exact ⟨T,fun A hs => hT A hs.2.1 hs⟩

theorem common_fourier (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p < q) (hqr : q < r) (he : N = (p*q*r)^2) (B : Finset (ZMod N)) :
    ∃ T : Finset (ZMod N), ∀ A : Finset (ZMod N), A.Nonempty → A.card = B.card →
      (∀ u ∈ B, ∀ v ∈ B, u ≠ v →
        ∑ x ∈ A, Complex.exp (2 * Real.pi * Complex.I *
          ((x * (u-v)).val : ℂ) / (N : ℂ)) = 0) →
      Function.Bijective (fun z : A × T => z.1.val + z.2.val) := by
  obtain ⟨T,hT⟩ := for_spectrum (three_prime_common hp hq hr hpq hqr he) B
  exact ⟨T,fun A ha hb hf => (hT A ⟨ha,hb,hf⟩).bijective⟩

theorem common_unitary (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p < q) (hqr : q < r) (he : N = (p*q*r)^2) (B : Finset (ZMod N)) :
    ∃ T : Finset (ZMod N), ∀ A : Finset (ZMod N), A.Nonempty → A.card = B.card →
      (let U : Matrix A B ℂ := Matrix.of fun x y =>
        Complex.exp (2 * Real.pi * Complex.I *
          ((x.val.val : ℂ) * (y.val.val : ℂ)) / (N : ℂ)) / (Real.sqrt (A.card : ℝ) : ℂ)
       Uᴴ * U = 1) →
      Function.Bijective (fun z : A × T => z.1.val + z.2.val) := by
  obtain ⟨T,hT⟩ := for_spectrum (three_prime_common hp hq hr hpq hqr he) B
  exact ⟨T,fun A ha hb hu => (hT A (normalized_pair ha hb hu)).bijective⟩

end Cofactor.Shared
