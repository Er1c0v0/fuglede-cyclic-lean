module
public import Fuglede.NarrowMatch

/-! Second proof of the full forward result, based on projected
multiplicities and rectangular Gram matrices. No Cofactor imports. -/
@[expose] public section
namespace Independent.Sizes
open Finset FugledeCyclic
open scoped Matrix

variable {N h p q r t : ℕ} [NeZero N] [NeZero h] [NeZero r] {A B : Finset (ZMod N)}

theorem narrow_oriented (g : Narrow p q r t) (hh : h = (p*q)^2) (he : N = h*r^2)
    (hs : IsSpectralPair N A B) (hk : A.card = p*q*t*r)
    (hn : ¬Tiles N A) (hn' : ¬Tiles N B) (hl : Low r A) : False := by
  have hu := largest_high g hh he hs hk hn hl
  have u := g.params hh
  apply hn
  suffices hm : Matched h r A B from
    (matched_tiles u (common_pair_square g.hp g.hq g.hpq hh) he hs hk hm).1
  rcases avoid_one g hh he hs hk hn hn' hl hu with ha|ha
  · exact all_match g.axes hh he hs hk hl hu ha
  · exact all_match g.axes.swap (hh.trans (by rw [mul_comm])) he hs
      (by rw [mul_comm q p]; exact hk) hl hu ha

omit [NeZero h] [NeZero r] in
theorem gram_all (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p < q) (hqr : q < r) (he : N = (p*q*r)^2)
    (hs : IsSpectralPair N A B) : Tiles N A := by
  by_contra hn
  have hnd := mt (three_prime_iff_dvd hp hq hr hpq hqr he hs).mpr hn
  have hn' : ¬Tiles N B := by
    rintro ⟨T,hT⟩
    apply hnd
    rw [hs.2.1]
    exact ⟨_,hT.card.symm⟩
  obtain ⟨hp2,t,ht,hqt,htr,hc,hk⟩ := remaining_narrow hp hq hr hpq hqr he hs hn
  have hsmall : r < p*q := (Nat.le_mul_of_pos_left _ (by omega : 0 < t)).trans_lt htr
  have g : Narrow p q r t := ⟨⟨⟨hp,hq,hr,hpq,hqr,hsmall⟩,by omega,hc⟩,hp2,ht,hqt,htr⟩
  have : NeZero r := ⟨hr.ne_zero⟩
  have : NeZero ((p*q)^2) := ⟨pow_ne_zero _ (Nat.mul_pos hp.pos hq.pos).ne'⟩
  rw [mul_pow (p*q)] at he
  rw [mul_right_comm (p*q) r] at hk
  rcases largest_low g rfl he hs hk hn hn' with hl|hl
  · exact narrow_oriented g rfl he hs hk hn hn' hl
  · exact narrow_oriented g rfl he hs.symm (hs.2.1.symm.trans hk) hn' hn hl

omit [NeZero h] [NeZero r] in
theorem gram_no_extra (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p < q) (hqr : q < r) (he : N = (p*q*r)^2)
    (hs : IsSpectralPair N A B) (hk : A.card = p*q*r*t)
    (ht : 1 < t) (hc : t.Coprime (p*q*r)) : False := by
  obtain ⟨T,hT⟩ := gram_all hp hq hr hpq hqr he hs
  have hd : A.card ∣ N := ⟨_,hT.card.symm⟩
  rw [hk,he,pow_two] at hd
  have hdiv := Nat.dvd_of_mul_dvd_mul_left (Nat.mul_pos (Nat.mul_pos hp.pos hq.pos) hr.pos) hd
  exact ht.ne' ((Nat.gcd_eq_left hdiv).symm.trans hc.gcd_eq_one)

omit [NeZero h] [NeZero r] in
theorem gram_unitary (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p < q) (hqr : q < r) (he : N = (p*q*r)^2)
    (A B : Finset (ZMod N)) (ha : A.Nonempty) (hb : A.card = B.card)
    (hu : let U : Matrix A B ℂ := Matrix.of fun x y =>
        Complex.exp (2 * Real.pi * Complex.I *
          ((x.val.val : ℂ) * (y.val.val : ℂ)) / (N : ℂ)) / (Real.sqrt (A.card : ℝ) : ℂ)
      Uᴴ * U = 1) :
    ∃ T : Finset (ZMod N), Function.Bijective (fun z : A × T => z.1.val + z.2.val) := by
  obtain ⟨T,hT⟩ := gram_all hp hq hr hpq hqr he (normalized_pair ha hb hu)
  exact ⟨T,hT.bijective⟩

end Independent.Sizes
