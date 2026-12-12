import ReviewSpec
import Fuglede
open FugledeCyclic
#check (@Independent.Case210.structural_unitary :
    ∀ {N p q r : ℕ} [NeZero N],
    p.Prime → q.Prime → r.Prime → p < q → q < r →
    N = (p*q*r)^2 → ReviewSpec.AllSizes N)
#check (@Independent.Case210.structural_all :
    ∀ {N p q r : ℕ} [NeZero N] {A B : Finset (ZMod N)},
    p.Prime → q.Prime → r.Prime → p < q → q < r →
    N = (p*q*r)^2 → IsSpectralPair N A B → Tiles N A)
