import Fuglede
open Finset FugledeCyclic
-- A type check with the multiplicity inequalities and projection spelled out.
#check (Independent.project_of_gap :
    ∀ {N h P n a b : ℕ} [NeZero N] [NeZero h] {A B : Finset (ZMod N)},
    P.Prime → N = h * P^n → P.Coprime h → 0 < n → IsSpectralPair N A B →
    (∀ x : ZMod h, (A.filter (fun z => red h z = x)).card ≤ a) →
    (∀ x : ZMod h, (B.filter (fun z => red h z = x)).card ≤ b) →
    a*b*h < (P-1)*A.card →
    Set.InjOn (red (N := N) h) ↑A ∧ Set.InjOn (red (N := N) h) ↑B ∧
    IsSpectralPair h (A.image (red h)) (B.image (red h)))
#check (Independent.multiplicity_obstruction :
    ∀ {p q r N n : ℕ} [NeZero N] {A B : Finset (ZMod N)} {a b : ℕ},
    p.Prime → q.Prime → r.Prime → p < q → p < r → q ≠ r →
    0 < n → N = (p*q)^2*r^n → A.card = p*q*r → IsSpectralPair N A B →
    (∀ x : ZMod ((p*q)^2), (A.filter (fun z => red ((p*q)^2) z = x)).card ≤ a) →
    (∀ x : ZMod ((p*q)^2), (B.filter (fun z => red ((p*q)^2) z = x)).card ≤ b) →
    (r-1)*r ≤ a*b*(p*q))
