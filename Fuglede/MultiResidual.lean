module
public import Fuglede.MultiMatch

/-! A stronger size-independent range and the excluded cofactor region. -/
@[expose] public section
namespace Independent
open Finset FugledeCyclic
open scoped Matrix
variable {p q r t N : ℕ} [NeZero N] {A B : Finset (ZMod N)}

theorem multi_wide (g : Sizes.Multi p q r t) (hp2 : 2 < p) (hw : q*t < r)
    (he : N = (p*q*r)^2) (hs : IsSpectralPair N A B) (hk : A.card = p*q*r*t) :
    Tiles N A ∧ Tiles N B := by
  have : NeZero r := ⟨g.hr.ne_zero⟩
  have : NeZero ((p*q)^2) := ⟨pow_ne_zero _ (Nat.mul_pos g.hp.pos g.hq.pos).ne'⟩
  rw [mul_right_comm (p*q) r t] at hk
  rw [mul_pow (p*q)] at he
  have u := g.params (rfl : (p*q)^2 = (p*q)^2)
  have ht : Common ((p*q)^2) (p*q*t) := common_pair_square g.hp g.hq g.hpq rfl
  rcases Sizes.low_double g rfl he hs hk (g.low_bound hw) with ha|hb
  · have hb := Sizes.high_double g rfl he hs hk hw ha
    exact Sizes.mixed_of_match u ht he hs hk ha hb (Sizes.match_odd g hp2 hw rfl he hs hk ha hb)
  · have hk' := hs.2.1.symm.trans hk
    have ha := Sizes.high_double g rfl he hs.symm hk' hw hb
    exact (Sizes.mixed_of_match u ht he hs.symm hk' hb ha
      (Sizes.match_odd g hp2 hw rfl he hs.symm hk' hb ha)).symm

theorem remaining_narrow (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p < q) (hqr : q < r) (he : N = (p*q*r)^2)
    (hs : IsSpectralPair N A B) (hn : ¬Tiles N A) :
    2 < p ∧ ∃ t : ℕ, 1 < t ∧ r < q*t ∧ t*r < p*q ∧ t.Coprime (p*q*r) ∧
      A.card = p*q*r*t := by
  obtain ⟨hp2,t,ht,hl,hc,hk⟩ := remaining_size hp hq hr hpq hqr he hs hn
  have hsmall : r < p*q := (Nat.le_mul_of_pos_left r (by omega : 0 < t)).trans_lt hl
  have g : Sizes.Multi p q r t := ⟨⟨hp,hq,hr,hpq,hqr,hsmall⟩,by omega,hc⟩
  refine ⟨hp2,t,ht,?_,hl,hc,hk⟩
  rcases lt_trichotomy r (q*t) with h|h|h
  · exact h
  · exact (hqr.ne ((Nat.prime_dvd_prime_iff_eq hq hr).mp ⟨t,h⟩)).elim
  · exact (hn (multi_wide g hp2 h he hs hk).1).elim

theorem three_prime_wide_all (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p < q) (hqr : q < r) (he : N = (p*q*r)^2)
    (hsize : p*q^2 ≤ r^2) (hs : IsSpectralPair N A B) : Tiles N A := by
  by_contra hn
  obtain ⟨_,t,_,h1,h2,_⟩ := remaining_narrow hp hq hr hpq hqr he hs hn
  rw [pow_two,pow_two,←mul_assoc,mul_comm (p*q)] at hsize
  have hlt := Nat.mul_lt_mul_of_pos_right h1 hr.pos
  rw [mul_assoc] at hlt
  exact ((hlt.trans (Nat.mul_lt_mul_of_pos_left h2 hq.pos)).not_ge hsize)

theorem three_prime_wide_unitary (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p < q) (hqr : q < r) (he : N = (p*q*r)^2) (hsize : p*q^2 ≤ r^2)
    (A B : Finset (ZMod N)) (ha : A.Nonempty) (hb : A.card = B.card)
    (hu : let U : Matrix A B ℂ := Matrix.of fun x y =>
        Complex.exp (2 * Real.pi * Complex.I *
          ((x.val.val : ℂ) * (y.val.val : ℂ)) / (N : ℂ)) / (Real.sqrt (A.card : ℝ) : ℂ)
      Uᴴ * U = 1) :
    ∃ T : Finset (ZMod N), Function.Bijective (fun z : A × T => z.1.val + z.2.val) := by
  obtain ⟨T,hT⟩ := three_prime_wide_all hp hq hr hpq hqr he hsize (normalized_pair ha hb hu)
  exact ⟨T,hT.bijective⟩

end Independent
