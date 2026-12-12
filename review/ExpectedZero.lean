import Fuglede
open Finset
open scoped Classical
-- The test makes the spectrum and the two alternatives explicit.
-- It gives no extra assumption about either zero.
#check (Independent.third_prime_zero :
    ∀ {p q r N : ℕ} [NeZero N] {A B : Finset (ZMod N)},
    p.Prime → q.Prime → r.Prime → p < q → q < r → N = (p*q*r)^2 →
    A.card = p*q*r →
    (A.Nonempty ∧ A.card = B.card ∧
      ∀ u ∈ B, ∀ v ∈ B, u ≠ v →
      ∑ x ∈ A, Complex.exp (2 * Real.pi * Complex.I *
        ((x * (u - v)).val : ℂ) / (N : ℂ)) = 0) →
    ((Finset.Icc 1 2).filter (fun j =>
       ∑ x ∈ A, Complex.exp (2 * Real.pi * Complex.I *
         ((x * (↑(N / r^j) : ZMod N)).val : ℂ) / (N : ℂ)) = 0)).Nonempty ∨
    ((Finset.Icc 1 2).filter (fun j =>
       ∑ x ∈ B, Complex.exp (2 * Real.pi * Complex.I *
         ((x * (↑(N / r^j) : ZMod N)).val : ℂ) / (N : ℂ)) = 0)).Nonempty)
