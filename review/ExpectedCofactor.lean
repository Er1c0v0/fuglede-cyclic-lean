import ReviewSpec
import Fuglede.CofAll
open FugledeCyclic

-- The target has no restriction on the common number of points beyond nonemptiness.
#check (@Cofactor.three_prime_all_unitary :
    ∀ {N p q r : ℕ} [NeZero N],
    p.Prime → q.Prime → r.Prime → p < q → q < r →
    N = (p*q*r)^2 → ReviewSpec.AllSizes N)

#check (@Cofactor.three_prime_all_fourier :
    ∀ {N p q r : ℕ} [NeZero N],
    p.Prime → q.Prime → r.Prime → p < q → q < r → N = (p*q*r)^2 →
    ∀ A B : Finset (ZMod N), A.Nonempty → A.card = B.card →
    (∀ u ∈ B, ∀ v ∈ B, u ≠ v →
      ∑ x ∈ A, Complex.exp (2 * Real.pi * Complex.I *
        ((x * (u - v)).val : ℂ) / (N : ℂ)) = 0) →
    ∃ T : Finset (ZMod N), Function.Bijective
       (fun z : A × T => (z.1.val + z.2.val : ZMod N)))

#check (@Cofactor.spectral_tiles :
    ∀ {N p q r : ℕ} [NeZero N] {A : Finset (ZMod N)},
    p.Prime → q.Prime → r.Prime → p < q → q < r → N = (p*q*r)^2 →
    (∃ B : Finset (ZMod N), A.Nonempty ∧ A.card = B.card ∧
      ∀ u ∈ B, ∀ v ∈ B, u ≠ v →
        ∑ x ∈ A, Complex.exp (2 * Real.pi * Complex.I *
          ((x * (u - v)).val : ℂ) / (N : ℂ)) = 0) →
    ∃ T : Finset (ZMod N), A.Nonempty ∧ T.Nonempty ∧
      ∀ g : ZMod N, ∃! z : ZMod N × ZMod N, z.1 ∈ A ∧ z.2 ∈ T ∧ z.1 + z.2 = g)

#check (@Cofactor.three_prime_both :
    ∀ {N p q r : ℕ} [NeZero N] {A B : Finset (ZMod N)},
    p.Prime → q.Prime → r.Prime → p < q → q < r → N = (p*q*r)^2 →
    IsSpectralPair N A B → Tiles N A ∧ Tiles N B)

#check (@Cofactor.three_prime_divides :
    ∀ {N p q r : ℕ} [NeZero N] {A B : Finset (ZMod N)},
    p.Prime → q.Prime → r.Prime → p < q → q < r → N = (p*q*r)^2 →
    IsSpectralPair N A B → A.card ∣ N)
