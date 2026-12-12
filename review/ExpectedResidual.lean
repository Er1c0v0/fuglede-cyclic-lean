import Fuglede
open Finset FugledeCyclic

#check (@Independent.remaining_size :
    ∀ {p q r N : ℕ} [NeZero N] {A B : Finset (ZMod N)},
    p.Prime → q.Prime → r.Prime → p < q → q < r →
    N = (p*q*r)^2 → IsSpectralPair N A B → ¬Tiles N A →
    2 < p ∧ ∃ t : ℕ, 1 < t ∧ t*r < p*q ∧ t.Coprime (p*q*r) ∧ A.card = p*q*r*t)
#check (@Independent.three_prime_iff_dvd :
    ∀ {p q r N : ℕ} [NeZero N] {A B : Finset (ZMod N)},
    p.Prime → q.Prime → r.Prime → p < q → q < r → N = (p*q*r)^2 →
    (A.Nonempty ∧ A.card = B.card ∧
      ∀ u ∈ B, ∀ v ∈ B, u ≠ v →
       ∑ x ∈ A, Complex.exp (2 * Real.pi * Complex.I *
         ((x * (u - v)).val : ℂ) / (N : ℂ)) = 0) →
    ((∃ T : Finset (ZMod N), A.Nonempty ∧ T.Nonempty ∧
      ∀ g : ZMod N, ∃! z : ZMod N × ZMod N, z.1 ∈ A ∧ z.2 ∈ T ∧ z.1 + z.2 = g) ↔ A.card ∣ N))
#check (@Independent.three_prime_large_all :
    ∀ {p q r N : ℕ} [NeZero N] {A B : Finset (ZMod N)},
    p.Prime → q.Prime → r.Prime → p < q → q < r → N = (p*q*r)^2 →
    p*q ≤ 2*r → IsSpectralPair N A B → Tiles N A)
