module
public import Fuglede.MiddleCount

/-! Two complementary links would force a large column prefix.
Its ancestors cannot be equidistributed modulo the smallest prime. -/
@[expose] public section
namespace Fuglede.Middle
open Finset Independent Cofactor.Cubic FugledeCyclic

structure Setup (N h p q r a b : ℕ) : Prop where
  hp : p.Prime
  hq : q.Prime
  hr : r.Prime
  hpq : p < q
  hqr : q < r
  hh : h = p^a*r
  he : N = h*q^b

variable {N h p q r a b i j k l d : ℕ} [NeZero N] [NeZero h] [NeZero q]
variable {A B : Finset (ZMod N)}

namespace Setup
omit [NeZero N] [NeZero h] [NeZero q]
theorem pq (g : Setup N h p q r a b) : p.Coprime q :=
  (Nat.coprime_primes g.hp g.hq).mpr g.hpq.ne
theorem pr (g : Setup N h p q r a b) : p.Coprime r :=
  (Nat.coprime_primes g.hp g.hr).mpr (g.hpq.trans g.hqr).ne
theorem qr (g : Setup N h p q r a b) : q.Coprime r :=
  (Nat.coprime_primes g.hq g.hr).mpr g.hqr.ne
theorem qh (g : Setup N h p q r a b) : q.Coprime h := by
  rw [g.hh]; exact (g.pq.symm.pow_right _).mul_right g.qr
theorem q2 (g : Setup N h p q r a b) : 2 < q := g.hp.two_le.trans_lt g.hpq
end Setup

/-- At the first linked cut, q-divisible row children force r-divisible
column children and a column parent of size at least q*r. -/
theorem deep (g : Setup N h p q r a b) (hs : IsSpectralPair N A B)
    (hm : A.card = p*r*q) (hij : i+j+1=b) (hi : Link h q i j A B)
    (hd : ∀ x, q ∣ (fiber A (q^(i+1)) x).card) :
    (∀ y, r ∣ (fiber B (q^(j+1)) y).card) ∧
    ∃ y, p*r < (fiber B (q^j) y).card := by
  obtain ⟨x,hx⟩ := (hi.flip g.hq g.he g.qh hij hs).full g.hq g.he g.qh (by omega) hs.symm
  let f := fun t : ZMod q => (fiber A (q^(i+1)) (child (q^i) x t)).card
  have he : q^i*q ∣ N := by rw [←pow_succ]; exact pow_dvd g.he (by omega)
  obtain ⟨t,_,ht⟩ := exists_min_image univ f univ_nonempty
  have hu : f t ≤ p*r := by
    have hv := sum_le_sum (s := univ) (fun z hz => ht z hz)
    have hsum : ∑ z, f z = (fiber A (q^i) x).card := fiber_counts he x
    rw [hsum,sum_const,card_univ,ZMod.card,smul_eq_mul,mul_comm] at hv
    exact Nat.le_of_mul_le_mul_right
      (hv.trans ((card_le_card (filter_subset ..)).trans_eq hm)) g.hq.pos
  have hnd : ¬r ∣ f t := by
    intro h
    have hh := Nat.le_of_dvd (hx t) (g.qr.mul_dvd_of_dvd_of_dvd (hd _) h)
    exact (Nat.mul_lt_mul_of_pos_right g.hpq g.hr.pos).not_ge (hh.trans hu)
  have hdiv (y) : r ∣ (fiber B (q^(j+1)) y).card :=
    (g.hr.coprime_iff_not_dvd.mpr hnd).dvd_of_dvd_mul_left
      ((dvd_mul_left r p).trans (child_cut g.hq g.q2 g.he g.qh hij hs hm _ _))
  refine ⟨hdiv,?_⟩
  obtain ⟨y,hy⟩ := hi.full g.hq g.he g.qh hij hs
  have hj : q^j*q ∣ N := by rw [←pow_succ]; exact pow_dvd g.he (by omega)
  have hu' := sum_le_sum (s := univ) fun z _ => Nat.le_of_dvd (hy z) (hdiv _)
  rw [fiber_counts hj,sum_const,card_univ,ZMod.card,smul_eq_mul] at hu'
  exact ⟨y,(Nat.mul_lt_mul_of_pos_right g.hpq g.hr.pos).trans_le hu'⟩

/-- Between the two linked column positions there can be no level whose
siblings have congruent counts modulo p at every parent. -/
theorem gap (g : Setup N h p q r a b) (hs : IsSpectralPair N A B)
    (hm : A.card = p*r*q) (hij : i+j+1=b) (hkl : k+l+1=b)
    (hi : Link h q i j A B) (hk : Link h q k l A B)
    (ha : ∀ x, q ∣ (fiber A (q^(i+1)) x).card) (hl : l ≤ d) (hj : d < j)
    (hv : ∀ x y : ZMod N, red (q^d) x = red (q^d) y →
      (fiber B (q^(d+1)) x).card ≡ (fiber B (q^(d+1)) y).card [MOD p]) :
    False := by
  obtain ⟨hrd,hbig⟩ := deep g hs hm hij hi ha
  have hb := hs.2.1.symm.trans hm
  have hd : q^(d+1) ∣ N := pow_dvd g.he (by omega)
  have hpd : p ∣ B.card := by rw [hb]; exact dvd_mul_of_dvd_left (dvd_mul_right ..) _
  have hrd' := prefix_divides g.hq g.he (by omega : j+1 ≤ b)
    (by omega : d+1 ≤ j+1) hrd
  have huv (t : ZMod q) : p*r ∣ (part B q d t).card :=
    g.pr.mul_dvd_of_dvd_of_dvd (part_mod_dvd hd g.pq hpd hv t) (part_dvd hd hrd' t)
  obtain ⟨t,ht⟩ := part_must_miss hb hj hbig huv
  have hpd' := empty_part_dvd hd hv ht
  have hl' : q^(l+1) ∣ N := pow_dvd g.he (by omega)
  have hdl : ∀ x, p*r ∣ (fiber B (q^(l+1)) x).card :=
    prefix_divides g.hq g.he (by omega : d+1 ≤ b) (by omega : l+1 ≤ d+1)
      (fun x => g.pr.mul_dvd_of_dvd_of_dvd (hpd' x) (hrd' x))
  obtain ⟨s,hs'⟩ := part_must_miss hb (hl.trans_lt hj) hbig (part_dvd hl' hdl)
  exact (card_pos.mpr (part_nonempty g.hq g.he g.qh hkl hs hk s)).ne' hs'

end Fuglede.Middle
