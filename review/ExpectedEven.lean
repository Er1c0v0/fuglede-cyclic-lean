import Fuglede
open Finset FugledeCyclic
-- Only the prime order, two cardinalities and actual character orthogonality are inputs.
#check (Independent.two_odd_primes :
   ∀ {q r N : ℕ} [NeZero N],
    Nat.Prime q → Nat.Prime r → 2 < q → q < r →
    N = (2*q*r)^2 →
    ∀ A B : Finset (ZMod N), A.card = 2*q*r → B.card = 2*q*r →
    (∀ u ∈ B, ∀ v ∈ B, u ≠ v →
      ∑ x ∈ A, Complex.exp (2 * Real.pi * Complex.I *
         ((x * (u - v)).val : ℂ) / (N : ℂ)) = 0) →
    ∃ T : Finset (ZMod N), Function.Bijective
       (fun z : A × T => (z.1.val + z.2.val : ZMod N)))
#check (Independent.binary_tiles :
    ∀ {q r N : ℕ} [NeZero N] {A B : Finset (ZMod N)},
    q.Prime → r.Prime → 2 < q → q < r → N = (2*q*r)^2 → A.card = 2*q*r →
    IsSpectralPair N A B → Tiles N A ∧ Tiles N B)
#check (Independent.sample_2_3_5 :
    ∀ {A B : Finset (ZMod 900)}, A.card = 30 →
    (A.Nonempty ∧ A.card = B.card ∧
      ∀ u ∈ B, ∀ v ∈ B, u ≠ v →
       ∑ x ∈ A, Complex.exp (2 * Real.pi * Complex.I *
         ((x * (u - v)).val : ℂ) / (900 : ℕ)) = 0) →
    ∃ T : Finset (ZMod 900),
      Function.Bijective (fun z : A × T => (z.1.val + z.2.val : ZMod 900)))
