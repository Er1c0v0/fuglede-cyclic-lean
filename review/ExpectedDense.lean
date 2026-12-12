import Fuglede
open Finset FugledeCyclic
-- Unfolded input and output. In particular, no (T1) or existence of a complement is assumed.
#check (Independent.intermediate_prime :
   ∀ {N p q r : ℕ} [NeZero N],
    p.Prime → q.Prime → r.Prime → p < q → q < r →
    r < p*q → p^2 < r → r < 2*p^2 → q^2 < 2*r →
    p*q^2 < (2*r - q^2)*(r - p^2) →
    p^2*(p*q) < r^2 → 2*(p+q)*(p*q) < r^2 →
    p*q < 2*r → (p*q)^3 < (r*(r-1))^2 →
    N = (p*q*r)^2 →
    ∀ A B : Finset (ZMod N), A.card = p*q*r → B.card = p*q*r →
    (∀ u ∈ B, ∀ v ∈ B, u ≠ v →
      ∑ x ∈ A, Complex.exp (2 * Real.pi * Complex.I *
         ((x * (u - v)).val : ℂ) / (N : ℂ)) = 0) →
    ∃ T : Finset (ZMod N), Function.Bijective
       (fun z : A × T => (z.1.val + z.2.val : ZMod N)))
#check (Independent.dense_tiles :
    ∀ {N p q r : ℕ} [NeZero N] {A B : Finset (ZMod N)},
    Independent.Range3 p q r → N = (p*q*r)^2 → A.card = p*q*r →
    IsSpectralPair N A B → Tiles N A ∧ Tiles N B)
#check (Independent.sample_range : Independent.Range3 11 13 139)
#check (Independent.sample_11_13_139 :
    ∀ {A B : Finset (ZMod 395095129)}, A.card = 19877 →
    (A.Nonempty ∧ A.card = B.card ∧
      ∀ u ∈ B, ∀ v ∈ B, u ≠ v →
       ∑ x ∈ A, Complex.exp (2 * Real.pi * Complex.I *
         ((x * (u - v)).val : ℂ) / (395095129 : ℕ)) = 0) →
    ∃ T : Finset (ZMod 395095129),
      Function.Bijective (fun z : A × T => (z.1.val + z.2.val : ZMod 395095129)))
