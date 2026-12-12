import Fuglede
import Restriction
import CarryShort
import Statement

#check (@Fuglede.one_digit_iff :
    ∀ {N : ℕ} [NeZero N] {h r n c : ℕ} [NeZero h] [NeZero (h*r)],
    r.Prime → 2 < r → 0 < n → 0 < c → N = h*r^n → r.Coprime h →
    (∀ u : ℕ, 0 < u → u ≤ c → r ∣ u → c.Coprime u) →
    (PaperSpec.C (h*r) (c*r) ↔ PaperSpec.C N (c*r)))
#check (@Fuglede.single_middle :
    ∀ {N p q r a n : ℕ} [NeZero N],
    p.Prime → q.Prime → r.Prime → p < q → q < r → 0 < n →
    N = p^a*q*r^n → PaperSpec.C N (p*q*r))
#check Fuglede.Carry.five_images
#check Fuglede.Carry.original_tiles
#print axioms Fuglede.restrict_common
#print axioms Fuglede.one_digit_iff
#print axioms Fuglede.single_middle
#print axioms Fuglede.Carry.a36
#print axioms Fuglede.Carry.ai
#print axioms Fuglede.Carry.bi
#print axioms Fuglede.Carry.a6
#print axioms Fuglede.Carry.a25
#print axioms Fuglede.Carry.size
#print axioms Fuglede.Carry.identity
#print axioms Fuglede.Carry.pair
#print axioms Fuglede.Carry.b5
#print axioms Fuglede.Carry.b36
#print axioms Fuglede.Carry.middle
#print axioms Fuglede.Carry.targets
#print axioms Fuglede.Carry.cols
#print axioms Fuglede.Carry.ac
#print axioms Fuglede.Carry.digit25
#print axioms Fuglede.Carry.calc25
#print axioms Fuglede.Carry.rows
#print axioms Fuglede.Carry.t0_card
#print axioms Fuglede.Carry.residue_injective
#print axioms Fuglede.Carry.reduced_tiles
#print axioms Fuglede.Carry.original_tiles
#print axioms Fuglede.Carry.frequencies
#print axioms Fuglede.Carry.compare_digits
#print axioms Fuglede.Carry.row_sets
#print axioms Fuglede.Carry.five_images
