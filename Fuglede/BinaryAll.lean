module
public import Fuglede.OddSaturated
public import Fuglede.SizeThree

/-! All sizes, including sizes not assumed to divide the group order,
for the square of twice a product of two distinct odd primes. -/
@[expose] public section
namespace Independent
open Finset FugledeCyclic
open scoped Matrix
variable {N q r : ℕ} [NeZero N] {A B : Finset (ZMod N)}

theorem binary_high_size (hq : q.Prime) (hr : r.Prime) (h2q : 2 < q) (hqr : q < r)
    (he : N = (2*q*r)^2) (hs : IsSpectralPair N A B)
    (hd : q ∣ A.card) (hrr : r^2 ∣ A.card) : Tiles N A := by
  have : NeZero ((2*r)^2) := ⟨pow_ne_zero _ (Nat.mul_pos (by decide) hr.pos).ne'⟩
  have hcop := (Nat.coprime_primes hq hr).mpr hqr.ne
  have hcq := (Nat.coprime_primes hq Nat.prime_two).mpr h2q.ne'
  have hcr := (Nat.coprime_primes hr Nat.prime_two).mpr (h2q.trans hqr).ne'
  have hboth := (hcop.pow_right 2).mul_dvd_of_dvd_of_dvd hd hrr
  by_cases hq' : q^2 ∣ A.card
  · have hdiv := ((hcop.pow_left 2).pow_right 2).mul_dvd_of_dvd_of_dvd hq' hrr
    exact (common_saturated Nat.prime_two (by rw [he]; ring)
      ((hcq.symm.pow_right 2).mul_right (hcr.symm.pow_right 2)) hdiv).tiles rfl hs
  by_cases hbig : (2*r)^2 < A.card
  · exact (common_large hq h2q (show N = (2*r)^2*q^2 by rw [he]; ring)
      ((hcq.mul_right hcop).pow_right 2) hd hq' hbig
      (common_pair_square Nat.prime_two hr (h2q.trans hqr) rfl)).tiles rfl hs
  obtain ⟨k,hk⟩ := hboth
  have hk0 : k ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hk
    exact (card_pos.mpr hs.1).ne' hk
  have hh : q*k ≤ 4 := by
    push Not at hbig
    rw [hk,mul_pow,mul_right_comm q] at hbig
    exact Nat.le_of_mul_le_mul_right hbig (pow_pos hr.pos _)
  have heq : k = 1 := by have := Nat.mul_le_mul_right k h2q; omega
  rw [heq,mul_one] at hk
  exact OddReduction.odd_saturated hq hr hqr h2q (a := 2) (by rw [he]; ring) (by decide) hs hk

theorem binary_all (hq : q.Prime) (hr : r.Prime) (h2q : 2 < q) (hqr : q < r)
    (he : N = (2*q*r)^2) (hs : IsSpectralPair N A B) : Tiles N A := by
  by_cases hq' : q ∣ A.card
  case neg => exact partial_all Nat.prime_two hq hr h2q hqr he hs (Or.inr (Or.inl hq'))
  by_cases hr' : r ∣ A.card
  case neg => exact partial_all Nat.prime_two hq hr h2q hqr he hs (Or.inl hr')
  by_cases hrr : r^2 ∣ A.card
  · exact binary_high_size hq hr h2q hqr he hs hq' hrr
  by_cases hbig : (2*q)^2 < A.card
  · exact (large_remaining Nat.prime_two hq hr h2q hqr he hr' hrr hbig).tiles rfl hs
  have hcop := (Nat.coprime_primes hq hr).mpr hqr.ne
  obtain ⟨k,hk⟩ := hcop.mul_dvd_of_dvd_of_dvd hq' hr'
  have hk0 : k ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hk
    exact (card_pos.mpr hs.1).ne' hk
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
  rcases (show k=1 ∨ k=2 ∨ k=3 by omega) with h|h|h
  · rw [h,mul_one] at hk
    exact (Sizes.odd_pair hq hr h2q hqr he hs hk).1
  · rw [h] at hk
    exact (three_prime_tiles Nat.prime_two hq hr h2q hqr he (by rw [hk]; ring) hs).1
  · rw [h] at hk hh
    have h3q : 3 < q := by
      by_contra! hu
      have hr4 : r = 4 := by omega
      exact absurd (hr4 ▸ hr : Nat.Prime 4) (by decide)
    exact Sizes.odd_three hq hr h3q hqr he hs (by rw [hk]; ring)

theorem binary_all_unitary (hq : q.Prime) (hr : r.Prime) (h2q : 2 < q) (hqr : q < r)
    (he : N = (2*q*r)^2) (A B : Finset (ZMod N))
    (ha : A.Nonempty) (hb : A.card = B.card)
    (hu : let U : Matrix A B ℂ := Matrix.of fun x y =>
        Complex.exp (2 * Real.pi * Complex.I *
          ((x.val.val : ℂ) * (y.val.val : ℂ)) / (N : ℂ)) / (Real.sqrt A.card : ℂ)
      Uᴴ * U = 1) :
    ∃ T : Finset (ZMod N), Function.Bijective (fun z : A × T => z.1.val + z.2.val) := by
  obtain ⟨T,hT⟩ := binary_all hq hr h2q hqr he (normalized_pair ha hb hu)
  exact ⟨T,hT.bijective⟩

theorem all_900 {A B : Finset (ZMod 900)} (hs : IsSpectralPair 900 A B) : Tiles 900 A :=
  binary_all (q := 3) (r := 5) (by decide) (by decide) (by decide) (by decide) (by decide) hs

end Independent
