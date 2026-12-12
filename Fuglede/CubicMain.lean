module
public import Fuglede.MultiResidual
public import Fuglede.CubicPosition

/-! A positive answer for size p*q*r, with no bound on the exponent of
the largest prime. The same method allows general q exponents. -/
@[expose] public section
namespace Cofactor.Cubic
open Independent FugledeCyclic Finset
open scoped Matrix
variable {N p q r a b n : ℕ} [NeZero N] {A B : Finset (ZMod N)}

theorem all_powers_common (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p < q) (hqr : q < r) (hn : 0 < n) (he : N = (p*q)^2*r^n) :
    Common N (p*q*r) := by
  have : NeZero r := ⟨hr.ne_zero⟩
  have : NeZero ((p*q)^2) := ⟨pow_ne_zero _ (Nat.mul_pos hp.pos hq.pos).ne'⟩
  have hc := ((Nat.coprime_primes hr hp).mpr (hpq.trans hqr).ne').mul_right
    ((Nat.coprime_primes hr hq).mpr hqr.ne')
  exact transfer_common hp hq hr hpq hqr he (hc.pow_right _) hn
    (small_common hp hq hr hpq hqr)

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

theorem cubic_pair (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p < q) (hqr : q < r) (he : N = p^2*q^2*r^3)
    (hs : IsSpectralPair N A B) (hk : A.card = p*q*r) : Tiles N A ∧ Tiles N B := by
  have ht := larger_exponents hp hq hr hpq hqr (by decide : 0 < 3) he
  exact ⟨ht.tiles hk hs,ht.tiles (hs.2.1.symm.trans hk) hs.symm⟩

theorem family_unitary (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p < q) (hqr : q < r) (hn : 0 < n) (he : N = p^2*q^b*r^n)
    (B : Finset (ZMod N)) :
    ∃ T : Finset (ZMod N), ∀ A : Finset (ZMod N), A.card = p*q*r → B.card = p*q*r →
      (let U : Matrix A B ℂ := Matrix.of fun x y =>
        Complex.exp (2 * Real.pi * Complex.I *
          ((x.val.val : ℂ) * (y.val.val : ℂ)) / (N : ℂ)) / (Real.sqrt (A.card : ℝ) : ℂ)
       Uᴴ * U = 1) →
      Function.Bijective (fun z : A × T => z.1.val + z.2.val) := by
  obtain ⟨T,hT⟩ := larger_exponents hp hq hr hpq hqr hn he B
  refine ⟨T,fun A ha hb hu => ?_⟩
  have hA : A.Nonempty := card_pos.mp (ha.symm ▸ Nat.mul_pos (Nat.mul_pos hp.pos hq.pos) hr.pos)
  exact (hT A ha (normalized_pair hA (ha.trans hb.symm) hu)).bijective

theorem cubic_unitary (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p < q) (hqr : q < r) (he : N = p^2*q^2*r^3)
    (A B : Finset (ZMod N)) (ha : A.card = p*q*r) (hb : B.card = p*q*r)
    (hu : let U : Matrix A B ℂ := Matrix.of fun x y =>
        Complex.exp (2 * Real.pi * Complex.I *
          ((x.val.val : ℂ) * (y.val.val : ℂ)) / (N : ℂ)) / (Real.sqrt (A.card : ℝ) : ℂ)
      Uᴴ * U = 1) :
    ∃ T : Finset (ZMod N), Function.Bijective (fun z : A × T => z.1.val + z.2.val) := by
  obtain ⟨T,hT⟩ := family_unitary hp hq hr hpq hqr (by decide : 0 < 3) he B
  exact ⟨T,hT A ha hb hu⟩

theorem family_fourier (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p < q) (hqr : q < r) (hn : 0 < n) (he : N = p^2*q^b*r^n)
    (B : Finset (ZMod N)) :
    ∃ T : Finset (ZMod N), ∀ A : Finset (ZMod N), A.card = p*q*r → B.card = p*q*r →
      (∀ u ∈ B, ∀ v ∈ B, u ≠ v →
        ∑ x ∈ A, Complex.exp (2 * Real.pi * Complex.I *
          ((x * (u-v)).val : ℂ) / (N : ℂ)) = 0) →
      Function.Bijective (fun z : A × T => z.1.val + z.2.val) := by
  obtain ⟨T,hT⟩ := larger_exponents hp hq hr hpq hqr hn he B
  refine ⟨T,fun A ha hb hf => ?_⟩
  have hA : A.Nonempty := card_pos.mp (ha.symm ▸ Nat.mul_pos (Nat.mul_pos hp.pos hq.pos) hr.pos)
  exact (hT A ha ⟨hA,ha.trans hb.symm,hf⟩).bijective

end Cofactor.Cubic
