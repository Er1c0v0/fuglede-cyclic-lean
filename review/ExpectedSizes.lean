import Fuglede.SizeOdd
open Finset FugledeCyclic

-- For fixed B, the complement must be chosen before the quantified A.
#check (@Independent.common_pair_square :
    ∀ {N p q m : ℕ} [NeZero N], p.Prime → q.Prime → p < q →
    N = (p*q)^2 →
    ∀ B : Finset (ZMod N), ∃ T : Finset (ZMod N), ∀ A : Finset (ZMod N),
      A.card = m → IsSpectralPair N A B → TilesWith N A T)

#check (@Independent.partial_all :
    ∀ {N p q r : ℕ} [NeZero N],
    p.Prime → q.Prime → r.Prime → p < q → q < r → N = (p*q*r)^2 →
    ∀ {A B : Finset (ZMod N)}, IsSpectralPair N A B →
     ((¬ r ∣ A.card) ∨ (¬ q ∣ A.card) ∨ (2 < p ∧ ¬ p ∣ A.card) ∨
      (p ∣ A.card ∧ (p^2 ∣ A.card ∨ q^2 ∣ A.card ∨ r^2 ∣ A.card)) ∨
      (r ∣ A.card ∧ ¬ r^2 ∣ A.card ∧ (p*q)^2 < A.card) ∨
      A.card = p*q*r) → Tiles N A)

#check (@Independent.Sizes.odd_pair :
    ∀ {N r q : ℕ} [NeZero N] {A B : Finset (ZMod N)},
    q.Prime → r.Prime → 2 < q → q < r → N = (2*q*r)^2 →
    IsSpectralPair N A B → A.card = q*r → Tiles N A ∧ Tiles N B)
