module
public import Fuglede.NoParity
public import Fuglede.Dense

/-! The branch with one of the three prime factors equal to two. -/
@[expose] public section
namespace Independent
open Finset FugledeCyclic
variable {q r h N : ℕ} [NeZero N] [NeZero h] [NeZero r] {A B : Finset (ZMod N)}

theorem match_binary (g : BinaryRange q r) (hh : h = (2*q)^2)
    (he : N = h*r^2) (hs : IsSpectralPair N A B) (hk : A.card = 2*q*r)
    (ha : Low r A) (hb : High r B) (a w : ZMod N) :
    ∀ s t : ZMod r, compress h A B a w s = compress h A B a w t := by
  by_contra hn
  have hc : r.Coprime h := hh.symm ▸ g.gap.cop.pow_right 2
  have hbl := not_both_low g.gap (he.trans (by rw [hh])) hk hs ha
  obtain ⟨hx,hy,hw⟩ := reciprocal g.gap hh he hs hk ha hb a w hn
  obtain ⟨h1,h2⟩ := cross_families g.hr he hc hs hbl w
  rcases lines_or_parity g hh hx hy h2 h1 with ⟨hX,hY⟩ | ⟨hX,hY⟩
  · exact no_lines g hh he hs hk hb w hX hY
  · exact no_parity g hh he hs hk ha a w hX hY hw

omit [NeZero h] [NeZero r] in
theorem binary_short (g : BinaryRange q r) (he : N = (2*q*r)^2)
    (hk : A.card = 2*q*r) (hs : IsSpectralPair N A B) : Tiles N A ∧ Tiles N B := by
  have : NeZero r := ⟨g.hr.ne_zero⟩
  have : NeZero ((2*q)^2) := ⟨pow_ne_zero _ (Nat.mul_pos (by decide) g.hq.pos).ne'⟩
  rw [mul_pow (2*q)] at he
  rcases some_low_gap g.gap he hs hk with ha|hb
  · have hb' := binary_complement g he hs hk ha
    exact mixed_of_match g.gap rfl he hs hk ha hb' (match_binary g rfl he hs hk ha hb')
  · have hk' := hs.2.1.symm.trans hk
    have ha' := binary_complement g he hs.symm hk' hb
    exact (mixed_of_match g.gap rfl he hs.symm hk' hb ha'
      (match_binary g rfl he hs.symm hk' hb ha')).symm

omit [NeZero h] [NeZero r] in
theorem binary_tiles (hq : q.Prime) (hr : r.Prime) (h2q : 2 < q) (hqr : q < r)
    (he : N = (2*q*r)^2) (hk : A.card = 2*q*r) (hs : IsSpectralPair N A B) :
    Tiles N A ∧ Tiles N B := by
  rcases lt_trichotomy r (2*q) with hl|heq|hg
  · exact binary_short ⟨hq,hr,h2q,hqr,hl⟩ he hk hs
  · have hdiv : 2 ∣ r := ⟨q,heq⟩
    have he' := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hr).mp hdiv
    exact ((h2q.trans hqr).ne he').elim
  · have hbig := big_prime_common Nat.prime_two hq hr h2q hqr hg he
    obtain ⟨T,hT⟩ := hbig B
    obtain ⟨U,hU⟩ := hbig A
    exact ⟨⟨T,hT A hk hs⟩,⟨U,hU B (hs.2.1.symm.trans hk) hs.symm⟩⟩

omit [NeZero h] [NeZero r] in
/-- All odd primes q < r. The order and the tested size are the only
arithmetic restrictions besides primality and order. -/
theorem two_odd_primes (hq : q.Prime) (hr : r.Prime) (h2q : 2 < q) (hqr : q < r)
    (he : N = (2*q*r)^2) (A B : Finset (ZMod N))
    (ha : A.card = 2*q*r) (hb : B.card = 2*q*r)
    (hf : ∀ u ∈ B, ∀ v ∈ B, u ≠ v →
      ∑ x ∈ A, Complex.exp (2 * Real.pi * Complex.I *
        ((x * (u-v)).val : ℂ) / (N : ℂ)) = 0) :
    ∃ T : Finset (ZMod N), Function.Bijective
      (fun z : A × T => z.1.val + z.2.val) := by
  have hs : IsSpectralPair N A B :=
    ⟨card_pos.mp (ha.symm ▸ Nat.mul_pos (Nat.mul_pos (by decide) hq.pos) hr.pos),
      ha.trans hb.symm,hf⟩
  obtain ⟨T,hT⟩ := (binary_tiles hq hr h2q hqr he ha hs).1
  exact ⟨T,hT.bijective⟩

theorem sample_2_3_5 {X Y : Finset (ZMod 900)} (hc : X.card = 30)
    (hs : IsSpectralPair 900 X Y) :
    ∃ T : Finset (ZMod 900), Function.Bijective (fun z : X × T => z.1.val + z.2.val) := by
  obtain ⟨T,hT⟩ := (binary_tiles (q := 3) (r := 5) (by decide) (by decide)
    (by decide) (by decide) (by decide) hc hs).1
  exact ⟨T,hT.bijective⟩

end Independent
