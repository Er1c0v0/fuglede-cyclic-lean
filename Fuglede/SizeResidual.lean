module
public import Fuglede.BinaryAll

/-! Cardinality reduction. The remaining alternative is explicitly
incompatible with divisibility of the size by the group order. -/
@[expose] public section
namespace Independent
open Finset FugledeCyclic
open scoped Matrix
variable {p q r N : ℕ} [NeZero N] {A B : Finset (ZMod N)}

theorem remaining_size (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p < q) (hqr : q < r) (he : N = (p*q*r)^2)
    (hs : IsSpectralPair N A B) (hn : ¬Tiles N A) :
    2 < p ∧ ∃ t : ℕ, 1 < t ∧ t*r < p*q ∧ t.Coprime (p*q*r) ∧ A.card = p*q*r*t := by
  have h2 : 2 < p := by
    rcases hp.two_le.eq_or_lt with h|h
    · subst p; exact (hn (binary_all hq hr hpq hqr he hs)).elim
    exact h
  have hh := mt (partial_all hp hq hr hpq hqr he hs) hn
  push Not at hh
  obtain ⟨hdr,hdq,hdp,hsq,hl,hk⟩ := hh
  have hdp' := hdp h2
  obtain ⟨hp',hq',hr'⟩ := hsq hdp'
  have hcp := (Nat.coprime_primes hp hq).mpr hpq.ne
  have hcr := (Nat.coprime_primes hp hr).mpr (hpq.trans hqr).ne
  have hcq := (Nat.coprime_primes hq hr).mpr hqr.ne
  have hd := (hcr.mul_left hcq).mul_dvd_of_dvd_of_dvd
    (hcp.mul_dvd_of_dvd_of_dvd hdp' hdq) hdr
  obtain ⟨t,ht⟩ := hd
  have ht0 : t ≠ 0 := fun h => (card_pos.mpr hs.1).ne' (by rw [ht,h,mul_zero])
  have ht1 : t ≠ 1 := fun h => hk (by rw [ht,h,mul_one])
  have cop {l} (h : l.Prime) (hd : l ∣ p*q*r) (hnd : ¬l^2 ∣ A.card) : l.Coprime t := by
    apply h.coprime_iff_not_dvd.mpr
    intro hd'
    apply hnd
    rw [ht,pow_two]
    exact Nat.mul_dvd_mul hd hd'
  have hc := ((cop hp (dvd_mul_of_dvd_left (dvd_mul_right ..) r) hp').mul_left
    (cop hq (dvd_mul_of_dvd_left (dvd_mul_left ..) r) hq')).mul_left (cop hr (dvd_mul_left ..) hr')
  refine ⟨h2,t,by omega,?_,hc.symm,ht⟩
  have hle := hl hdr hr'
  rw [ht,pow_two,mul_assoc,mul_comm r t] at hle
  apply (Nat.le_of_mul_le_mul_left hle (Nat.mul_pos hp.pos hq.pos)).lt_of_ne
  intro heq
  exact hr.coprime_iff_not_dvd.mp (hcr.mul_left hcq).symm ⟨t,heq.symm.trans (mul_comm ..)⟩

theorem three_prime_iff_dvd (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p < q) (hqr : q < r) (he : N = (p*q*r)^2)
    (hs : IsSpectralPair N A B) : Tiles N A ↔ A.card ∣ N := by
  constructor
  · rintro ⟨T,hT⟩
    exact ⟨_,hT.card.symm⟩
  intro hd
  by_contra hn
  obtain ⟨_,t,ht,_,hc,hk⟩ := remaining_size hp hq hr hpq hqr he hs hn
  rw [hk,he,pow_two] at hd
  have hv := Nat.dvd_of_mul_dvd_mul_left (Nat.mul_pos (Nat.mul_pos hp.pos hq.pos) hr.pos) hd
  exact ht.ne' ((Nat.gcd_eq_left hv).symm.trans hc.gcd_eq_one)

theorem three_prime_dvd_unitary (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p < q) (hqr : q < r) (he : N = (p*q*r)^2)
    (A B : Finset (ZMod N)) (ha : A.Nonempty) (hb : A.card = B.card) (hd : A.card ∣ N)
    (hu : let U : Matrix A B ℂ := Matrix.of fun x y =>
        Complex.exp (2 * Real.pi * Complex.I *
          ((x.val.val : ℂ) * (y.val.val : ℂ)) / (N : ℂ)) / (Real.sqrt (A.card : ℝ) : ℂ)
      Uᴴ * U = 1) :
    ∃ T : Finset (ZMod N), Function.Bijective (fun z : A × T => z.1.val + z.2.val) := by
  obtain ⟨T,hT⟩ := (three_prime_iff_dvd hp hq hr hpq hqr he (normalized_pair ha hb hu)).mpr hd
  exact ⟨T,hT.bijective⟩

theorem three_prime_large_all (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p < q) (hqr : q < r) (he : N = (p*q*r)^2)
    (hsize : p*q ≤ 2*r) (hs : IsSpectralPair N A B) : Tiles N A := by
  by_contra hn
  obtain ⟨_,t,ht,hl,_⟩ := remaining_size hp hq hr hpq hqr he hs hn
  exact hl.not_ge (hsize.trans (Nat.mul_le_mul_right r ht))

end Independent
