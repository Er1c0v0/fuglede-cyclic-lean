module
public import Fuglede.SizeReciprocal

/-! A second cardinality family, with prime 2 absent from the size. -/
@[expose] public section
namespace Independent.Sizes
open Finset FugledeCyclic
variable {N h c r q : ℕ} [NeZero N] [NeZero h] [NeZero r] {A B : Finset (ZMod N)}

theorem match_small (g : Parameters h c r) (he : N = h*r^2)
    (hs : IsSpectralPair N A B) (hk : A.card = c*r)
    (ha : Low r A) (hb : High r B) (hsmall : c < r) (a w : ZMod N) :
    ∀ s t : ZMod r, compress h A B a w s = compress h A B a w t := by
  by_contra hm
  obtain ⟨hx,_⟩ := reciprocal g he hs hk ha hb a w hm
  exact hsmall.not_ge (((hx.2 0).trans (card_le_card (filter_subset ..))).trans (hx.1 0))

theorem binary_orient (g : Parameters h c r) (hh : h = (2*q)^2) (he : N = h*r^2)
    (hq : q.Prime) (h2q : 2 < q) (hqr : q < r)
    (hc : q ≤ c) (hc' : c ≤ 3*q) (hne : ¬ q^2 ∣ c*r)
    (hs : IsSpectralPair N A B) (hk : A.card = c*r) :
    (Low r A ∧ High r B) ∨ (Low r B ∧ High r A) := by
  have h4 : 4 < r := by
    by_contra! hn
    have ht : r = 4 := by omega
    exact absurd (ht ▸ g.hr : Nat.Prime 4) (by decide)
  have hsize : h < (r-1)*(c*r) := by
    rw [hh,mul_pow,show 2^2 = 4 by decide,pow_two,←mul_assoc, mul_comm 4 q,
      mul_left_comm (r-1) c r, ←mul_assoc]
    exact (Nat.mul_lt_mul_of_pos_left hqr (Nat.mul_pos hq.pos (by decide))).trans_le
      (Nat.mul_le_mul_right r (Nat.mul_le_mul hc (by omega)))
  have hcr : c < r^2 := by
    rw [pow_two]
    exact hc'.trans_lt ((Nat.mul_lt_mul_of_pos_left hqr (by decide : 0 < 3)).trans_le
      (Nat.mul_le_mul_right r (by omega)))
  have hlarge : q*4 < c*r :=
    (Nat.mul_lt_mul_of_pos_left h4 hq.pos).trans_le (Nat.mul_le_mul_right _ hc)
  have hh' : h = q^2*4 := by rw [hh,mul_pow,mul_comm]; rfl
  have hcop : q.Coprime 4 := ((Nat.coprime_primes hq Nat.prime_two).mpr h2q.ne').pow_right 2
  rcases low_single g (common_pair_square Nat.prime_two hq h2q hh) hsize hcr he hs hk hq
    hh' hcop hqr.ne hne hlarge h4 with hl|hl
  · exact Or.inl ⟨hl, high_single g he hs hk hl hq hh' hcop hqr.ne hne h4⟩
  · exact Or.inr ⟨hl, high_single g he hs.symm (hs.2.1.symm.trans hk) hl hq hh' hcop hqr.ne hne h4⟩

omit [NeZero h] [NeZero r] in
theorem odd_pair (hq : q.Prime) (hr : r.Prime) (h2q : 2 < q) (hqr : q < r)
    (he : N = (2*q*r)^2) (hs : IsSpectralPair N A B) (hk : A.card = q*r) :
    Tiles N A ∧ Tiles N B := by
  have : NeZero r := ⟨hr.ne_zero⟩
  have : NeZero ((2*q)^2) := ⟨pow_ne_zero _ (Nat.mul_pos (by decide) hq.pos).ne'⟩
  have hcop := (Nat.coprime_primes hr hq).mpr hqr.ne'
  have g : Parameters ((2*q)^2) q r := ⟨hr,h2q.trans hqr,
    (((Nat.coprime_primes hr Nat.prime_two).mpr (h2q.trans hqr).ne').mul_right hcop).pow_right _,
    hcop,hq.pos⟩
  have hne : ¬q^2 ∣ q*r := by
    rw [pow_two]
    exact fun hh => hq.coprime_iff_not_dvd.mp hcop.symm (Nat.dvd_of_mul_dvd_mul_left hq.pos hh)
  have ht : Common ((2*q)^2) q := common_pair_square Nat.prime_two hq h2q rfl
  rw [mul_pow (2*q)] at he
  rcases binary_orient g rfl he hq h2q hqr le_rfl (by omega) hne hs hk with ⟨ha,hb⟩|⟨hb,ha⟩
  · exact mixed_of_match g ht he hs hk ha hb (match_small g he hs hk ha hb hqr)
  · have hk' := hs.2.1.symm.trans hk
    exact (mixed_of_match g ht he hs.symm hk' hb ha (match_small g he hs.symm hk' hb ha hqr)).symm

end Independent.Sizes
