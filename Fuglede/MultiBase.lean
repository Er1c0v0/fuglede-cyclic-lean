module
public import Fuglede.SizeResidual

/-! A cofactor in the size of an unsaturated spectral pair. -/
@[expose] public section
namespace Independent.Sizes
open Finset FugledeCyclic

variable {N h p q r t c L K : ℕ} [NeZero N] [NeZero h] [NeZero r] {A B : Finset (ZMod N)}

structure Multi (p q r t : ℕ) : Prop extends Gap3 p q r where
  ht : 0 < t
  hcop : t.Coprime (p*q*r)

omit [NeZero r] in
theorem Multi.hpr (g : Multi p q r t) : p < r := g.hpq.trans g.hqr

omit [NeZero r] in
theorem Multi.size (g : Multi p q r t) : p*q ≤ p*q*t := Nat.le_mul_of_pos_right _ g.ht

omit [NeZero r] in
theorem Multi.big (g : Multi p q r t) {L K} (h : p*q = L*K)
    (hK : K < r) : L*K^2 < p*q*t*r := by
  have hh := (Nat.mul_lt_mul_of_pos_left hK (Nat.mul_pos g.hp.pos g.hq.pos)).trans_le
    (Nat.mul_le_mul_right r g.size)
  rw [pow_two,← mul_assoc,←h]
  exact hh

omit [NeZero r] in
theorem Multi.factor (g : Multi p q r t) (h : p*q = L*K)
    (hL : L.Prime) (hK : K.Prime) (hLK : L ≠ K) : L.Coprime (K*t) := by
  have hd : L ∣ p*q*r := by rw [h]; exact dvd_mul_of_dvd_left (dvd_mul_right ..) _
  exact ((Nat.coprime_primes hL hK).mpr hLK).mul_right (g.hcop.symm.of_dvd_left hd)

omit [NeZero r] in
theorem Multi.unsat (g : Multi p q r t) (h : p*q = L*K)
    (hL : L.Prime) (hK : K.Prime) (hLK : L ≠ K) (hLr : L < r) :
    ¬L^2 ∣ p*q*t*r := by
  have hu := (g.factor h hL hK hLK).mul_right ((Nat.coprime_primes hL g.hr).mpr hLr.ne)
  rw [h,pow_two,mul_assoc L K,mul_assoc]
  exact fun hd => hL.coprime_iff_not_dvd.mp hu (Nat.dvd_of_mul_dvd_mul_left hL.pos hd)

omit [NeZero h] [NeZero r] in
theorem Multi.params (g : Multi p q r t) (hh : h = (p*q)^2) :
    Parameters h (p*q*t) r := by
  have hc := g.toGap3.cop
  exact ⟨g.hr,g.hq.two_le.trans_lt g.hqr,hh.symm ▸ hc.pow_right _,
    hc.mul_right (g.hcop.symm.of_dvd_left (dvd_mul_left ..)),
    Nat.mul_pos (Nat.mul_pos g.hp.pos g.hq.pos) g.ht⟩

omit [NeZero r] in
theorem Multi.spread (g : Multi p q r t) :
    (p*q)^2 < (r-1)*(p*q*t*r) := by
  rw [pow_two,mul_left_comm (r-1) (p*q*t),mul_comm (r-1) r]
  exact (Nat.mul_lt_mul_of_pos_left g.toGap3.rbig (Nat.mul_pos g.hp.pos g.hq.pos)).trans_le
    (Nat.mul_le_mul_right _ g.size)

omit [NeZero r] in
theorem Multi.smaller (g : Multi p q r t) (hw : q*t < r) : p*t < r :=
  (Nat.mul_lt_mul_of_pos_right g.hpq g.ht).trans hw

omit [NeZero r] in
theorem Multi.low_bound (g : Multi p q r t) (hw : q*t < r) : p*q*t < r^2 := by
  rw [mul_assoc,pow_two]
  exact (Nat.mul_lt_mul_of_pos_left hw g.hp.pos).trans_le (Nat.mul_le_mul_right _ g.hpr.le)

theorem low_double (g : Multi p q r t) (hh : h = (p*q)^2) (he : N = h*r^2)
    (hs : IsSpectralPair N A B) (hk : A.card = p*q*t*r) (hcr : p*q*t < r^2) :
    Low r A ∨ Low r B := by
  let u := g.params hh
  have hsize : h < (r-1)*(p*q*t*r) := hh.trans_lt g.spread
  have hpq := (Nat.coprime_primes g.hp g.hq).mpr g.hpq.ne
  have hp2 := g.unsat rfl g.hp g.hq g.hpq.ne g.hpr
  have hq2 := g.unsat (mul_comm p q) g.hq g.hp g.hpq.ne' g.hqr
  have heq : h = p^2*q^2 := hh.trans (mul_pow ..)
  have aux {A B : Finset (ZMod N)} (hs : IsSpectralPair N A B) (hk : A.card = p*q*t*r)
      (ha : ¬Low r A) (hb : ¬Low r B) (hf : Free h r A B) : False := by
    have hu := high_if_free u (common_pair_square g.hp g.hq g.hpq hh) hsize he hs hk ha hb hf
    apply hb
    apply uniform_of_counts u he
    have hle (i : ZMod r) := (bound_low u he hs hk ha hf g.hp heq (hpq.pow_right _) hp2 i).trans_lt
      (show p*q^2 < p*q*r by rw [pow_two,←mul_assoc]; exact Nat.mul_lt_mul_of_pos_left g.hqr (Nat.mul_pos g.hp.pos g.hq.pos))
    intro i j
    have h1 := mod_q_low u he hs hk ha hb hf g.hp heq (hpq.pow_right _) hp2 (g.big rfl g.hqr) i j
    have h2 := mod_q_low u he hs hk ha hb hf g.hq (heq.trans (mul_comm ..))
      (hpq.symm.pow_right _) hq2 (g.big (mul_comm p q) g.hpr) i j
    have h3 := mod_r_low u he hs hk hu ha i j
    exact Nat.ModEq.eq_of_lt_of_lt
      ((Nat.modEq_and_modEq_iff_modEq_mul g.toGap3.cop.symm).mp
        ⟨(Nat.modEq_and_modEq_iff_modEq_mul hpq).mp ⟨h1,h2⟩,h3⟩) (hle i) (hle j)
  by_contra hh'
  obtain ⟨ha,hb⟩ := not_or.mp hh'
  rcases free_or_free u hcr hsize he hs hk ha hb with hf|hf
  · exact aux hs hk ha hb hf
  · exact aux hs.symm (hs.2.1.symm.trans hk) hb ha hf

end Independent.Sizes
