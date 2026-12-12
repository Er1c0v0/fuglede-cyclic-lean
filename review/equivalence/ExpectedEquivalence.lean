import SpecEquivalence
import CyclicEquivalence
open CheckEquivalence
#print UnitPair
#print SumOnce
#print Eqv
#print Reverse
#check (@Independent.Reverse.literal_equivalence :
  ∀ {N p q r : ℕ} [NeZero N],
  p.Prime → q.Prime → r.Prime → p < q → q < r →
  N = (p*q*r)^2 → CheckEquivalence.Eqv N)
#check (@Independent.Reverse.tile_to_unitary :
  ∀ {N : ℕ} [NeZero N], CheckEquivalence.Reverse N)
#print axioms Independent.Reverse.literal_equivalence
#print axioms Independent.Reverse.tile_to_unitary
