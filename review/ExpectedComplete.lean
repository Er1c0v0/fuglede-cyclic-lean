import ReviewSpec
import Fuglede
open FugledeCyclic
open scoped Matrix

#check (@Independent.three_prime_all_unitary :
    ∀ {N p q r : ℕ} [NeZero N],
    p.Prime → q.Prime → r.Prime → p < q → q < r →
    N = (p*q*r)^2 → ReviewSpec.AllSizes N)

#check (@Independent.three_prime_all_fourier :
    ∀ {N p q r : ℕ} [NeZero N],
    p.Prime → q.Prime → r.Prime → p < q → q < r → N = (p*q*r)^2 →
    ∀ A B : Finset (ZMod N), A.Nonempty → A.card = B.card →
    (∀ u ∈ B, ∀ v ∈ B, u ≠ v →
      ∑ x ∈ A, Complex.exp (2 * Real.pi * Complex.I *
        ((x * (u - v)).val : ℂ) / (N : ℂ)) = 0) →
    ∃ T : Finset (ZMod N), Function.Bijective
       (fun z : A × T => (z.1.val + z.2.val : ZMod N)))

#check (@Independent.three_prime_spectral :
    ∀ {N p q r : ℕ} [NeZero N] {A : Finset (ZMod N)},
    p.Prime → q.Prime → r.Prime → p < q → q < r → N = (p*q*r)^2 →
    (∃ B : Finset (ZMod N), A.Nonempty ∧ A.card = B.card ∧
      ∀ u ∈ B, ∀ v ∈ B, u ≠ v →
        ∑ x ∈ A, Complex.exp (2 * Real.pi * Complex.I *
          ((x * (u - v)).val : ℂ) / (N : ℂ)) = 0) →
    ∃ T : Finset (ZMod N), Function.Bijective
       (fun z : A × T => (z.1.val + z.2.val : ZMod N)))

#check (@Independent.three_prime_all_tiles :
    ∀ {N p q r : ℕ} [NeZero N] {A B : Finset (ZMod N)},
    p.Prime → q.Prime → r.Prime → p < q → q < r → N = (p*q*r)^2 →
    IsSpectralPair N A B → Tiles N A ∧ Tiles N B)

#check (@Independent.three_prime_all_divides :
    ∀ {N p q r : ℕ} [NeZero N] {A : Finset (ZMod N)},
    p.Prime → q.Prime → r.Prime → p < q → q < r → N = (p*q*r)^2 →
    IsSpectral N A → A.card ∣ N)

#check (@Independent.three_prime_all_size :
    ∀ {N p q r : ℕ} [NeZero N],
    p.Prime → q.Prime → r.Prime → p < q → q < r → N = (p*q*r)^2 →
    ∀ m : ℕ, 0 < m → ∀ A B : Finset (ZMod N), A.card = m → B.card = m →
    (let U : Matrix A B ℂ := Matrix.of fun x y =>
        Complex.exp (2 * Real.pi * Complex.I *
          ((x.val.val : ℂ) * (y.val.val : ℂ)) / (N : ℂ)) / (Real.sqrt (m : ℝ) : ℂ)
     Uᴴ * U = 1) →
    m ∣ N ∧ ∃ T : Finset (ZMod N), Function.Bijective
      (fun z : A × T => (z.1.val + z.2.val : ZMod N)))
