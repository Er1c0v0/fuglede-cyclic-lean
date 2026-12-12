module
public import Fuglede.LargeSize

/-! Arithmetic and exclusions for the remaining cofactor range.
The sole extra hypothesis in the obstruction lemmas is non-tiling. -/
@[expose] public section
namespace Independent.Sizes
open Finset FugledeCyclic
variable {N h p q r t : ℕ} [NeZero N] [NeZero h] [NeZero r] {A B : Finset (ZMod N)}

structure Narrow (p q r t : ℕ) : Prop extends Multi p q r t where
  hp2 : 2 < p
  ht2 : 1 < t
  hqt : r < q*t
  htr : t*r < p*q

omit [NeZero h] [NeZero r] in
theorem no_single (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hpq : p < q)
    (hr2 : 2 < r) (hrp : r ≠ p) (hrq : r ≠ q) (ht : 1 < t) (hcop : t.Coprime (p*q*r))
    (hqt : q < t*r) (he : N = (p*q*r)^2)
    (hs : IsSpectralPair N A B) (hk : A.card = p*q*t*r) (hn : ¬Tiles N A)
    (hl : Low r A) : Low p A ∨ Low q A := by
  have : NeZero r := ⟨hr.ne_zero⟩
  have : NeZero ((p*q)^2) := ⟨pow_ne_zero _ (Nat.mul_pos hp.pos hq.pos).ne'⟩
  have hpos := Nat.mul_pos hp.pos hq.pos
  have hc := ((Nat.coprime_primes hr hp).mpr hrp).mul_right
    ((Nat.coprime_primes hr hq).mpr hrq)
  have u : Parameters ((p*q)^2) (p*q*t) r := ⟨hr,hr2,hc.pow_right 2,
    hc.mul_right (hcop.symm.of_dvd_left (dvd_mul_left ..)),Nat.mul_pos hpos (by omega)⟩
  have hbig : (p*q)^2 < p*A.card := by
    rw [hk,pow_two,show p*(p*q*t*r) = p*q*(p*(t*r)) by ac_rfl]
    exact Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_left hqt hp.pos) hpos
  have hsmall : p*q < p*q*t := by simpa using Nat.mul_lt_mul_of_pos_left ht hpos
  rw [mul_pow (p*q)] at he
  by_contra! hh
  exact hn (single_low u rfl he hp hq hpq hs hk hbig hsmall hl hh.1 hh.2).1

omit [NeZero h] [NeZero r] in
theorem Narrow.lowR (g : Narrow p q r t)
    (he : N = (p*q*r)^2) (hs : IsSpectralPair N A B) (hk : A.card = p*q*t*r)
    (hn : ¬Tiles N A) (hl : Low r A) : Low p A ∨ Low q A :=
  no_single g.hp g.hq g.hr g.hpq (g.hq.two_le.trans_lt g.hqr) g.hpr.ne' g.hqr.ne'
    g.ht2 g.hcop (g.hqr.trans_le (Nat.le_mul_of_pos_left _ g.ht)) he hs hk hn hl

omit [NeZero h] [NeZero r] in
theorem Narrow.lowQ (g : Narrow p q r t)
    (he : N = (p*q*r)^2) (hs : IsSpectralPair N A B) (hk : A.card = p*q*t*r)
    (hn : ¬Tiles N A) (hl : Low q A) : Low p A ∨ Low r A :=
  no_single g.hp g.hr g.hq g.hpr (g.hp.two_le.trans_lt g.hpq) g.hpq.ne' g.hqr.ne
    g.ht2 (by rw [mul_right_comm p r q]; exact g.hcop) (by rw [mul_comm]; exact g.hqt)
    (by rwa [mul_right_comm p r q]) hs (by rw [hk]; ac_rfl) hn hl

omit [NeZero h] [NeZero r] in
theorem Narrow.lowP (g : Narrow p q r t) (ht : r < p*t)
    (he : N = (p*q*r)^2) (hs : IsSpectralPair N A B) (hk : A.card = p*q*t*r)
    (hn : ¬Tiles N A) (hl : Low p A) : Low q A ∨ Low r A :=
  no_single g.hq g.hr g.hp g.hqr g.hp2 g.hpq.ne g.hpr.ne
    g.ht2 (by rw [mul_comm (q*r),←mul_assoc]; exact g.hcop) (by rw [mul_comm]; exact ht)
    (by rwa [mul_comm (q*r),←mul_assoc]) hs (by rw [hk]; ac_rfl) hn hl

omit [NeZero h] [NeZero r] in
theorem Narrow.no_bothP (g : Narrow p q r t)
    (he : N = (p*q*r)^2) (hs : IsSpectralPair N A B) (hk : A.card = p*q*t*r)
    (hl : Low p A) : ¬Low p B := by
  have hc := ((Nat.coprime_primes g.hp g.hq).mpr g.hpq.ne).mul_right
    ((Nat.coprime_primes g.hp g.hr).mpr g.hpr.ne)
  exact no_double g.hp (show N = (q*r)^2*p^2 by rw [he]; ring) (hc.pow_right _)
    (show A.card = q*r*t*p by rw [hk]; ac_rfl)
    (Nat.mul_pos (Nat.mul_pos g.hq.pos g.hr.pos) g.ht)
    (hc.mul_right (g.hcop.symm.of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right ..) r))) hs hl

omit [NeZero h] [NeZero r] in
theorem Narrow.no_bothQ (g : Narrow p q r t)
    (he : N = (p*q*r)^2) (hs : IsSpectralPair N A B) (hk : A.card = p*q*t*r)
    (hl : Low q A) : ¬Low q B := by
  have hc := ((Nat.coprime_primes g.hq g.hp).mpr g.hpq.ne').mul_right
    ((Nat.coprime_primes g.hq g.hr).mpr g.hqr.ne)
  exact no_double g.hq (show N = (p*r)^2*q^2 by rw [he]; ring) (hc.pow_right _)
    (show A.card = p*r*t*q by rw [hk]; ac_rfl)
    (Nat.mul_pos (Nat.mul_pos g.hp.pos g.hr.pos) g.ht)
    (hc.mul_right (g.hcop.symm.of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left ..) r))) hs hl

omit [NeZero h] [NeZero r] in
theorem Narrow.no_oppositeQ (g : Narrow p q r t)
    (he : N = (p*q*r)^2) (hs : IsSpectralPair N A B) (hk : A.card = p*q*t*r)
    (hn : ¬Tiles N A) (hn' : ¬Tiles N B) (hl : Low r A) : ¬Low q B := by
  intro hq
  have u := g.params (rfl : (p*q)^2 = (p*q)^2)
  have hr := low_unique u (he.trans (mul_pow ..)) hs hk hl
  have hp := (g.lowQ he hs.symm (hs.2.1.symm.trans hk) hn' hq).resolve_right hr
  rcases g.lowR he hs hk hn hl with h|h
  · exact g.no_bothP he hs hk h hp
  · exact g.no_bothQ he hs hk h hq

end Independent.Sizes
