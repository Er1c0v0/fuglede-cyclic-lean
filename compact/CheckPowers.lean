import Statement
import Fuglede.AllPowers

open PaperSpec

#check (@Fuglede.all_powers_unitary :
    ∀ {N p q r a b n : ℕ} [NeZero N],
    p.Prime → q.Prime → r.Prime → p < q → q < r →
    0 < b → 0 < n → N = p^a*q^b*r^n → SharedAt N (p*q*r))
#check (@Fuglede.all_powers_common :
    ∀ {N p q r a b n : ℕ} [NeZero N],
    p.Prime → q.Prime → r.Prime → p < q → q < r →
    0 < b → 0 < n → N = p^a*q^b*r^n → PaperSpec.C N (p*q*r))
#check (@Fuglede.all_powers_fourier :
    ∀ {N p q r a b n : ℕ} [NeZero N],
    p.Prime → q.Prime → r.Prime → p < q → q < r →
    0 < b → 0 < n → N = p^a*q^b*r^n →
    ∀ B : Finset (ZMod N), ∃ T : Finset (ZMod N), ∀ A : Finset (ZMod N),
    A.card = p*q*r → B.card = p*q*r → Orthogonal A B → OneSum A T)
#check @Fuglede.all_powers_tiles
#print axioms Fuglede.all_powers_unitary
#print axioms Fuglede.all_powers_common
#print axioms Fuglede.all_powers_fourier
#print axioms Fuglede.all_powers_tiles
#print axioms Fuglede.Middle.unique_place
#print axioms Fuglede.Middle.transfer_middle
