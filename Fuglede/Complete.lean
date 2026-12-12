module
public import Fuglede.CofAll

/-! Forward implication for N = (p q r)². No cardinality or divisibility restriction. -/
@[expose] public section
namespace Independent
open Finset FugledeCyclic
open scoped Matrix
variable {N p q r t : ℕ} [NeZero N] {A B : Finset (ZMod N)}

theorem three_prime_all_tiles (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p < q) (hqr : q < r) (he : N = (p*q*r)^2)
    (hs : IsSpectralPair N A B) : Tiles N A ∧ Tiles N B :=
  Cofactor.three_prime_both hp hq hr hpq hqr he hs

theorem three_prime_spectral (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p < q) (hqr : q < r) (he : N = (p*q*r)^2)
    (hs : IsSpectral N A) :
    ∃ T : Finset (ZMod N), Function.Bijective (fun z : A × T => z.1.val + z.2.val) := by
  obtain ⟨T,hT⟩ := Cofactor.spectral_tiles hp hq hr hpq hqr he hs
  exact ⟨T,hT.bijective⟩

theorem three_prime_all_divides (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p < q) (hqr : q < r) (he : N = (p*q*r)^2)
    (hs : IsSpectral N A) : A.card ∣ N := by
  obtain ⟨B,hB⟩ := hs
  exact Cofactor.three_prime_divides hp hq hr hpq hqr he hB

theorem three_prime_all_fourier (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p < q) (hqr : q < r) (he : N = (p*q*r)^2)
    (A B : Finset (ZMod N)) (ha : A.Nonempty) (hb : A.card = B.card)
    (hf : ∀ u ∈ B, ∀ v ∈ B, u ≠ v →
      ∑ x ∈ A, Complex.exp (2 * Real.pi * Complex.I *
        ((x * (u-v)).val : ℂ) / (N : ℂ)) = 0) :
    ∃ T : Finset (ZMod N), Function.Bijective (fun z : A × T => z.1.val + z.2.val) :=
  Cofactor.three_prime_all_fourier hp hq hr hpq hqr he A B ha hb hf

theorem three_prime_all_unitary (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p < q) (hqr : q < r) (he : N = (p*q*r)^2)
    (A B : Finset (ZMod N)) (ha : A.Nonempty) (hb : A.card = B.card)
    (hu : let U : Matrix A B ℂ := Matrix.of fun x y =>
        Complex.exp (2 * Real.pi * Complex.I *
          ((x.val.val : ℂ) * (y.val.val : ℂ)) / (N : ℂ)) / (Real.sqrt (A.card : ℝ) : ℂ)
      Uᴴ * U = 1) :
    ∃ T : Finset (ZMod N), Function.Bijective (fun z : A × T => z.1.val + z.2.val) :=
  Cofactor.three_prime_all_unitary hp hq hr hpq hqr he A B ha hb hu

theorem three_prime_all_size (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p < q) (hqr : q < r) (he : N = (p*q*r)^2)
    (m : ℕ) (hm : 0 < m) (A B : Finset (ZMod N)) (ha : A.card = m) (hb : B.card = m)
    (hu : let U : Matrix A B ℂ := Matrix.of fun x y =>
        Complex.exp (2 * Real.pi * Complex.I *
          ((x.val.val : ℂ) * (y.val.val : ℂ)) / (N : ℂ)) / (Real.sqrt (m : ℝ) : ℂ)
      Uᴴ * U = 1) :
    m ∣ N ∧ ∃ T : Finset (ZMod N), Function.Bijective (fun z : A × T => z.1.val + z.2.val) := by
  have hs : IsSpectral N A := ⟨B,normalized_pair
    (card_pos.mp (by rwa [ha])) (ha.trans hb.symm) (by rw [←ha] at hu; exact hu)⟩
  exact ⟨ha ▸ three_prime_all_divides hp hq hr hpq hqr he hs,
    three_prime_spectral hp hq hr hpq hqr he hs⟩

end Independent
