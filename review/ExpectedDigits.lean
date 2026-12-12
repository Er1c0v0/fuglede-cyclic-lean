import Fuglede.High
open Finset FugledeCyclic
-- Report every arithmetic assumption in the scope, not just the name Range3.
#print Independent.Range3
#check (Independent.complementary_digits :
   ∀ {N p q r : ℕ} [NeZero N] [NeZero r] {A B : Finset (ZMod N)},
   Independent.Range3 p q r → N = (p*q)^2*r^2 →
   IsSpectralPair N A B → A.card = p*q*r →
   (1 ∈ pureZeroLevels N r 2 A ∧ 2 ∈ pureZeroLevels N r 2 B) ∨
   (2 ∈ pureZeroLevels N r 2 A ∧ 1 ∈ pureZeroLevels N r 2 B))
