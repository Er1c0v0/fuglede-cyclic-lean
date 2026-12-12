import ReviewSpec
import Fuglede.MultiResidual
open FugledeCyclic

#check (@Independent.three_prime_wide_unitary :
  ∀ {p q r N : ℕ} [NeZero N],
    p.Prime → q.Prime → r.Prime → p < q → q < r →
    N = (p*q*r)^2 → p*q^2 ≤ r^2 → ReviewSpec.AllSizes N)
#check (@Independent.remaining_narrow :
  ∀ {p q r N : ℕ} [NeZero N] {A B : Finset (ZMod N)},
    p.Prime → q.Prime → r.Prime → p < q → q < r →
    N = (p*q*r)^2 → IsSpectralPair N A B → ¬Tiles N A →
    2 < p ∧ ∃ t : ℕ, 1 < t ∧ r < q*t ∧ t*r < p*q ∧ t.Coprime (p*q*r) ∧
      A.card = p*q*r*t)
