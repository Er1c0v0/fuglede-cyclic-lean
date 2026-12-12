import Fuglede
open Finset FugledeCyclic

#check (@Independent.binary_all :
    ∀ {N q r : ℕ} [NeZero N] {A B : Finset (ZMod N)},
    q.Prime → r.Prime → 2 < q → q < r → N = (2*q*r)^2 →
    IsSpectralPair N A B → Tiles N A)
#check (@Independent.all_900 :
    ∀ {A B : Finset (ZMod 900)},
    (A.Nonempty ∧ A.card = B.card ∧
      ∀ u ∈ B, ∀ v ∈ B, u ≠ v →
       ∑ x ∈ A, Complex.exp (2 * Real.pi * Complex.I *
         ((x * (u - v)).val : ℂ) / (900 : ℕ)) = 0) →
    ∃ T : Finset (ZMod 900), A.Nonempty ∧ T.Nonempty ∧
      ∀ g : ZMod 900, ∃! z : ZMod 900 × ZMod 900, z.1 ∈ A ∧ z.2 ∈ T ∧ z.1 + z.2 = g)
#check (@Independent.OddReduction.odd_saturated :
    ∀ {N p r a : ℕ} [NeZero N] {A B : Finset (ZMod N)},
    p.Prime → r.Prime → p < r → 2 < p → N = 2^a*(p*r)^2 →
    0 < a → IsSpectralPair N A B → A.card = p*r^2 → Tiles N A)
#check (@Independent.Sizes.odd_three :
    ∀ {N q r : ℕ} [NeZero N] {A B : Finset (ZMod N)},
    q.Prime → r.Prime → 3 < q → q < r →
    N = (2*q*r)^2 → IsSpectralPair N A B → A.card = 3*q*r → Tiles N A)
