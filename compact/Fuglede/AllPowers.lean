module
public import Fuglede.MiddleUnique

/-! Common complements at size p*q*r for all powers of the three primes.
First collapse the largest prime, then the middle prime, and use saturation
at the smallest prime. -/
@[expose] public section
namespace Fuglede
open Finset Independent FugledeCyclic
open scoped Matrix

variable {N p q r a b n : ℕ} [NeZero N]

theorem all_powers_common (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p < q) (hqr : q < r) (hb : 0 < b) (hn : 0 < n)
    (he : N = p^a*q^b*r^n) : Common N (p*q*r) := by
  have : NeZero q := ⟨hq.ne_zero⟩
  have : NeZero r := ⟨hr.ne_zero⟩
  have : NeZero (p^a*r) := ⟨(Nat.mul_pos (pow_pos hp.pos _) hr.pos).ne'⟩
  have : NeZero (p^a*r*q) := ⟨(Nat.mul_pos (NeZero.pos (p^a*r)) hq.pos).ne'⟩
  have : NeZero (p^a*q^b) := ⟨(Nat.mul_pos (pow_pos hp.pos _) (pow_pos hq.pos _)).ne'⟩
  have : NeZero (p^a*q^b*r) := ⟨(Nat.mul_pos (NeZero.pos (p^a*q^b)) hr.pos).ne'⟩
  have hpr := (Nat.coprime_primes hp hr).mpr (hpq.trans hqr).ne
  have hqr' := (Nat.coprime_primes hq hr).mpr hqr.ne
  have hpq' := (Nat.coprime_primes hp hq).mpr hpq.ne
  apply Cofactor.Cubic.transfer_common hp hq hr hpq hqr he
    ((hpr.symm.pow_right a).mul_right (hqr'.symm.pow_right b)) hn
  rw [mul_right_comm p q r]
  have g : Middle.Setup (p^a*q^b*r) (p^a*r) p q r a b :=
    ⟨hp,hq,hr,hpq,hqr,rfl,mul_right_comm ..⟩
  apply Middle.transfer_middle g hb
  intro B
  refine ⟨coreComplement _ p a (r*q) (pureZeroLevels _ p a B), fun A hk hs => ?_⟩
  exact hs.saturated_tiles hp (mul_assoc _ _ _) (hpr.mul_right hpq')
    (by rw [hk,mul_assoc]; exact dvd_mul_left ..)

/-- The spectrum alone determines a valid complement for all size-pqr sets. -/
theorem all_powers_unitary (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p < q) (hqr : q < r) (hb : 0 < b) (hn : 0 < n)
    (he : N = p^a*q^b*r^n) (B : Finset (ZMod N)) :
    ∃ T : Finset (ZMod N), ∀ A : Finset (ZMod N), A.card = p*q*r → B.card = p*q*r →
      (let U : Matrix A B ℂ := Matrix.of fun x y =>
        Complex.exp (2 * Real.pi * Complex.I *
          ((x.val.val : ℂ) * (y.val.val : ℂ)) / (N : ℂ)) / (Real.sqrt (A.card : ℝ) : ℂ)
       Uᴴ * U = 1) →
      Function.Bijective (fun z : A × T => z.1.val + z.2.val) := by
  obtain ⟨T,hT⟩ := all_powers_common hp hq hr hpq hqr hb hn he B
  refine ⟨T,fun A hA hB hu => ?_⟩
  have hnA : A.Nonempty :=
    card_pos.mp (hA.symm ▸ Nat.mul_pos (Nat.mul_pos hp.pos hq.pos) hr.pos)
  exact (hT A hA (normalized_pair hnA (hA.trans hB.symm) hu)).bijective

theorem all_powers_fourier (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p < q) (hqr : q < r) (hb : 0 < b) (hn : 0 < n)
    (he : N = p^a*q^b*r^n) (B : Finset (ZMod N)) :
    ∃ T : Finset (ZMod N), ∀ A : Finset (ZMod N), A.card = p*q*r → B.card = p*q*r →
      (∀ u ∈ B, ∀ v ∈ B, u ≠ v →
        ∑ x ∈ A, Complex.exp (2 * Real.pi * Complex.I *
          ((x * (u-v)).val : ℂ) / (N : ℂ)) = 0) →
      Function.Bijective (fun z : A × T => z.1.val + z.2.val) := by
  obtain ⟨T,hT⟩ := all_powers_common hp hq hr hpq hqr hb hn he B
  refine ⟨T,fun A hA hB hf => ?_⟩
  have hnA : A.Nonempty :=
    card_pos.mp (hA.symm ▸ Nat.mul_pos (Nat.mul_pos hp.pos hq.pos) hr.pos)
  exact (hT A hA ⟨hnA,hA.trans hB.symm,hf⟩).bijective

theorem all_powers_tiles (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p < q) (hqr : q < r) (hb : 0 < b) (hn : 0 < n)
    (he : N = p^a*q^b*r^n) {A B : Finset (ZMod N)}
    (hm : A.card = p*q*r) (hs : IsSpectralPair N A B) :
    Tiles N A ∧ Tiles N B := by
  have hc := all_powers_common hp hq hr hpq hqr hb hn he
  exact ⟨hc.tiles hm hs,hc.tiles (hs.2.1.symm.trans hm) hs.symm⟩

end Fuglede
