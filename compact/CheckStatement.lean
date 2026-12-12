import Statement
import Fuglede.Main

open PaperSpec

#check (@Fuglede.unitary_tiles :
    ∀ {N p q r : ℕ} [NeZero N],
    p.Prime → q.Prime → r.Prime → p < q → q < r →
    N = (p*q*r)^2 → PaperSpec.Forward N)
#check (@Fuglede.common_unitary :
    ∀ {N p q r : ℕ} [NeZero N],
    p.Prime → q.Prime → r.Prime → p < q → q < r →
    N = (p*q*r)^2 → PaperSpec.Shared N)
#check (@Fuglede.common_fourier :
    ∀ {N p q r : ℕ} [NeZero N],
    p.Prime → q.Prime → r.Prime → p < q → q < r → N = (p*q*r)^2 →
    ∀ B : Finset (ZMod N), ∃ T : Finset (ZMod N), ∀ A : Finset (ZMod N),
    A.Nonempty → A.card = B.card → Orthogonal A B → OneSum A T)
#check (@Fuglede.common :
    ∀ {N p q r : ℕ} [NeZero N],
    p.Prime → q.Prime → r.Prime → p < q → q < r →
    N = (p*q*r)^2 → ∀ m, PaperSpec.C N m)
#check (@Fuglede.spectral_divides :
    ∀ {N p q r : ℕ} [NeZero N] {A : Finset (ZMod N)},
    p.Prime → q.Prime → r.Prime → p < q → q < r → N = (p*q*r)^2 →
    (∃ B : Finset (ZMod N), A.Nonempty ∧ A.card = B.card ∧ Orthogonal A B) →
    A.card ∣ N)
#check (@Fuglede.transfer :
    ∀ {N r h c n : ℕ} [NeZero N] [NeZero h] [NeZero (h*r)],
    r.Prime → 2 < r → 0 < n → 0 < c → N = h*r^n → r.Coprime h →
    (∀ u : ℕ, 0 < u → u ≤ c → r ∣ u → c.Coprime u) →
    PaperSpec.C (h*r) (c*r) → PaperSpec.C N (c*r))
#check (@Fuglede.powers_unitary :
    ∀ {N p q r a b n : ℕ} [NeZero N],
    p.Prime → q.Prime → r.Prime → p < q → q < r →
    p^a < p*q → 0 < n → N = p^a*q^b*r^n → PaperSpec.SharedAt N (p*q*r))

#print axioms Fuglede.unitary_tiles
#print axioms Fuglede.common_unitary
#print axioms Fuglede.powers_unitary
#print axioms Fuglede.transfer
