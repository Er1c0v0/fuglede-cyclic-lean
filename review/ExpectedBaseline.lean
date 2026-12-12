import Fuglede
open Finset
-- This is a type check only. It creates no new declaration.
#check (Independent.large_prime :
    ∀ {N : ℕ} [NeZero N] {p q r : ℕ},
    Nat.Prime p → Nat.Prime q → Nat.Prime r →
    p < q → q < r → p*q < r → N = (p*q*r)^2 →
    ∀ A B : Finset (ZMod N), A.card = p*q*r → B.card = p*q*r →
    (∀ u ∈ B, ∀ v ∈ B, u ≠ v →
      ∑ x ∈ A, Complex.exp (2 * Real.pi * Complex.I *
         ((x * (u - v)).val : ℂ) / (N : ℂ)) = 0) →
    ∃ T : Finset (ZMod N), Function.Bijective (fun z : A × T => (z.1.val + z.2.val : ZMod N)))
