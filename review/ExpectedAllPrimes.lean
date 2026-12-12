import Fuglede
open Finset FugledeCyclic
-- Check the two separately quantified tilings, including uniqueness of representations.
#check (@Independent.three_prime_tiles :
    ∀ {N p q r : ℕ} [NeZero N] {A B : Finset (ZMod N)},
    p.Prime → q.Prime → r.Prime → p < q → q < r →
    N = (p*q*r)^2 → A.card = p*q*r →
    (A.Nonempty ∧ A.card = B.card ∧
      ∀ u ∈ B, ∀ v ∈ B, u ≠ v →
       ∑ x ∈ A, Complex.exp (2 * Real.pi * Complex.I *
         ((x * (u - v)).val : ℂ) / (N : ℂ)) = 0) →
    (∃ T : Finset (ZMod N), A.Nonempty ∧ T.Nonempty ∧
      ∀ g : ZMod N, ∃! z : ZMod N × ZMod N, z.1 ∈ A ∧ z.2 ∈ T ∧ z.1 + z.2 = g) ∧
    (∃ T : Finset (ZMod N), B.Nonempty ∧ T.Nonempty ∧
      ∀ g : ZMod N, ∃! z : ZMod N × ZMod N, z.1 ∈ B ∧ z.2 ∈ T ∧ z.1 + z.2 = g))
#check (@Independent.sample_3_5_7 :
    ∀ {A B : Finset (ZMod 11025)}, A.card = 105 →
    (A.Nonempty ∧ A.card = B.card ∧
      ∀ u ∈ B, ∀ v ∈ B, u ≠ v →
       ∑ x ∈ A, Complex.exp (2 * Real.pi * Complex.I *
         ((x * (u - v)).val : ℂ) / (11025 : ℕ)) = 0) →
    ∃ T : Finset (ZMod 11025),
      Function.Bijective (fun z : A × T => (z.1.val + z.2.val : ZMod 11025)))
