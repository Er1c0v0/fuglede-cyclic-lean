import ReviewSpec
import Fuglede
open Finset FugledeCyclic

#print ReviewSpec.CommonTranslations
#check (@Cofactor.Shared.common_unitary :
    ∀ {N p q r : ℕ} [NeZero N],
    p.Prime → q.Prime → r.Prime → p < q → q < r →
    N = (p*q*r)^2 → ReviewSpec.CommonTranslations N)
#check (@Cofactor.Shared.common_fourier :
    ∀ {N p q r : ℕ} [NeZero N],
    p.Prime → q.Prime → r.Prime → p < q → q < r →
    N = (p*q*r)^2 →
    ∀ B : Finset (ZMod N), ∃ T : Finset (ZMod N),
    ∀ A : Finset (ZMod N), A.Nonempty → A.card = B.card →
    (∀ u ∈ B, ∀ v ∈ B, u ≠ v →
      ∑ x ∈ A, Complex.exp (2 * Real.pi * Complex.I *
        ((x * (u - v)).val : ℂ) / (N : ℂ)) = 0) →
    Function.Bijective (fun z : A × T => (z.1.val + z.2.val : ZMod N)))
#check (@Cofactor.Shared.three_prime_common :
    ∀ {N p q r : ℕ} [NeZero N],
    p.Prime → q.Prime → r.Prime → p < q → q < r →
    N = (p*q*r)^2 → ∀ m : ℕ, ∀ B : Finset (ZMod N), ∃ T : Finset (ZMod N),
    ∀ A : Finset (ZMod N), A.card = m → IsSpectralPair N A B → TilesWith N A T)

#print Cofactor.Shared.weight
#check (@Cofactor.Shared.tail_unitary :
    ∀ {N p q r s : ℕ} [NeZero N],
    p.Prime → q.Prime → r.Prime → p < q → q < r →
    Squarefree s →
    (∀ l : ℕ, l.Prime → l ∣ s → (if p = 2 then 4 else p)*q*r < l) →
    N = (p*q*r)^2*s → ReviewSpec.CommonTranslations N)
#check (@Cofactor.Shared.tail_power_common :
    ∀ {N p q r L a s : ℕ} [NeZero N],
    p.Prime → q.Prime → r.Prime → p < q → q < r →
    Squarefree s →
    (∀ l : ℕ, l.Prime → l ∣ s → (if p = 2 then 4 else p)*q*r < l) →
    L.Prime → (if p = 2 then 4 else p)*q*r < L → ¬ L ∣ s →
    0 < a → N = (p*q*r)^2*s*L^a →
    ∀ m : ℕ, ∀ B : Finset (ZMod N), ∃ T : Finset (ZMod N),
    ∀ A : Finset (ZMod N), A.card = m → IsSpectralPair N A B → TilesWith N A T)
#check (@Cofactor.Shared.four_prime_odd :
    ∀ {N p q r L a : ℕ} [NeZero N],
    p.Prime → q.Prime → r.Prime → 2 < p → p < q → q < r →
    L.Prime → p*q*r < L → 0 < a → N = (p*q*r)^2*L^a → ∀ m : ℕ, Independent.Common N m)
#check (@Cofactor.Shared.four_prime_two :
    ∀ {N q r L a : ℕ} [NeZero N],
    q.Prime → r.Prime → 2 < q → q < r →
    L.Prime → 4*q*r < L → 0 < a → N = (2*q*r)^2*L^a → ∀ m : ℕ, Independent.Common N m)
