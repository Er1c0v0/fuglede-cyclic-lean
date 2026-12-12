import Fuglede.Main

/-! Boundary checks for size, exponent and pivot conditions.
These verify statements for all sets at the displayed parameters. -/
open Independent FugledeCyclic Cofactor.Cubic

-- Only positive multiples count in SmallTest. Zero is intentionally excluded.
example : SmallTest 3 5 := SmallTest.lt (by decide)
example : ¬Nat.Coprime 3 0 := by decide
example : ¬SmallTest 6 3 := by
  intro h
  exact (by decide : ¬Nat.Coprime 6 3) (h (by decide) (by decide) (by decide))

-- Size zero has no spectral pair. The prime 2 may be the smallest prime.
example : Common 900 0 :=
  Fuglede.common (p := 2) (q := 3) (r := 5) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) 0
example : Common 900 1 :=
  Fuglede.common (p := 2) (q := 3) (r := 5) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) 1
example : Common 900 900 :=
  Fuglede.common (p := 2) (q := 3) (r := 5) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) 900

-- For n = 1 the smaller and larger group coincide. Here h = c = 1.
example : Common 3 3 := by
  have base : Common (1*3) (1*3) := by
    intro B
    exact ⟨coreComplement _ 3 1 1 (pureZeroLevels _ 3 1 B),
      fun A _ hs => hs.saturated_tiles (by decide) (by decide) (by decide) (one_dvd _)⟩
  exact Fuglede.transfer (h := 1) (n := 1) (r := 3) (c := 1)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun _ _ _ _ => Nat.coprime_one_left _) base

-- The odd-cardinality lemma includes r^0, even though transfer requires n > 0.
example : Common 36 3 := by
  simpa using OddPower.odd_saturated (N := 36) (a := 2) (q := 3) (r := 5) (n := 0)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
example : Common 180 15 :=
  Short.one_qr (q := 3) (r := 5) (a := 2)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
example : Common 4500 30 :=
  larger_exponents (p := 2) (q := 3) (r := 5) (b := 2) (n := 3)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

-- A zero exponent on either smaller prime gives only a vacuous size-pqr result.
example {N p q r a b n : ℕ} [NeZero N] (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p < q) (hqr : q < r) (hlt : p^a < p*q) (hn : 0 < n)
    (he : N = p^a*q^b*r^n) (hz : a = 0 ∨ b = 0)
    {A B : Finset (ZMod N)} (hs : IsSpectralPair N A B) (hk : A.card = p*q*r) :
    False := by
  obtain ⟨T,hT⟩ := (flexible_common hp hq hr hpq hqr hlt hn he).tiles hk hs
  have hdiv : p*q*r ∣ p^a*q^b*r^n :=
    ⟨T.card,he.symm.trans (hT.card.symm.trans (by rw [hk]))⟩
  have hpq' := (Nat.coprime_primes hp hq).mpr hpq.ne
  rcases hz with hz|hz
  · rw [hz,pow_zero,one_mul] at hdiv
    have hpr := (Nat.coprime_primes hp hr).mpr (hpq.trans hqr).ne
    exact hp.coprime_iff_not_dvd.mp ((hpq'.pow_right b).mul_right (hpr.pow_right n))
      ((dvd_mul_of_dvd_left (dvd_mul_right ..) _).trans hdiv)
  · rw [hz,pow_zero,mul_one] at hdiv
    have hqr' := (Nat.coprime_primes hq hr).mpr hqr.ne
    exact hq.coprime_iff_not_dvd.mp ((hpq'.symm.pow_right a).mul_right (hqr'.pow_right n))
      ((dvd_mul_of_dvd_left (dvd_mul_left ..) _).trans hdiv)
