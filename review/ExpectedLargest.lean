import Fuglede.Orientation
open Finset FugledeCyclic

#print Independent.Gap3
#print FugledeCyclic.pureZeroLevels
#check (@Independent.largest_digit :
    ∀ {N p q r : ℕ} [NeZero N] {A B : Finset (ZMod N)},
    p.Prime → q.Prime → r.Prime → p < q → q < r → r < p*q →
    N = (p*q*r)^2 → IsSpectralPair N A B → A.card = p*q*r →
    (1 ∈ pureZeroLevels N r 2 A ∧ 2 ∈ pureZeroLevels N r 2 B) ∨
    (2 ∈ pureZeroLevels N r 2 A ∧ 1 ∈ pureZeroLevels N r 2 B))
