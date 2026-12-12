module
public import Fuglede.Narrow

/-! At least one side has a low zero at the largest prime, with no
restriction on the size of the cofactor. -/
@[expose] public section
namespace Independent.Sizes
open Finset FugledeCyclic
variable {N h p q r t c : ℕ} [NeZero N] [NeZero h] [NeZero r] {A B : Finset (ZMod N)}

theorem impossible_free (g : Multi p q r t) (hh : h = (p*q)^2) (he : N = h*r^2)
    (hs : IsSpectralPair N A B) (hk : A.card = p*q*t*r) 
    (ha : ¬Low r A) (hb : ¬Low r B) (hf : Free h r A B) : False := by
  let u := g.params hh
  have hsize : h < (r-1)*(p*q*t*r) := hh.trans_lt g.spread
  have hpq := (Nat.coprime_primes g.hp g.hq).mpr g.hpq.ne
  have hp2 := g.unsat rfl g.hp g.hq g.hpq.ne g.hpr
  have hq2 := g.unsat (mul_comm p q) g.hq g.hp g.hpq.ne' g.hqr
  have heq : h = p^2*q^2 := hh.trans (mul_pow ..)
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

theorem full_high (g : Multi p q r t) (hh : h = (p*q)^2) (he : N = h*r^2)
    (hs : IsSpectralPair N A B) (hk : A.card = p*q*t*r)
    (ha : ¬Low r A) (hb : ¬Low r B) : High r B ∧ ∀ w, (fiber A r w).Nonempty := by
  let u := g.params hh
  have hf := impossible_free g hh he hs hk ha hb
  constructor
  · by_contra hu
    apply hf
    apply free_of_small g.hr he u.hc hs ha
      (mult_one (inj_of_empty g.hr he hs (empty_levels hb hu))) (by decide)
    rw [one_mul,hk,hh]
    exact g.spread
  · intro w
    by_contra hn
    exact hf (free_of_missing g.hr u.hr2 he u.hc hs ⟨w,not_nonempty_iff_eq_empty.mp hn⟩)

omit [NeZero h] in
theorem many_per_low (u : Parameters h c r) (he : N = h*r^2)
    (hs : IsSpectralPair N A B) (hk : A.card = c*r)
    (ha : High r A) (hb : High r B)
    (hfa : ∀ w, (fiber A r w).Nonempty) (hfb : ∀ w, (fiber B r w).Nonempty)
    (w : ZMod N) : r^2 ≤ (fiber A r w).card := by
  obtain ⟨x,hx⟩ := hfa w
  obtain ⟨hx,hxw⟩ := mem_filter.mp hx
  have hle (v) : c*r*r ≤ (fiber A r w).card * (fiber B r v).card := by
    obtain ⟨y,hy⟩ := hfb v
    obtain ⟨hy,hyv⟩ := mem_filter.mp hy
    simpa only [fiber,hxw,hyv] using high_box_product u he hs hk ha hb x hx y hy
  have hd := (dvd_pow_self r (by decide : 2 ≠ 0)).trans
    (show r^2 ∣ N by rw [he]; exact dvd_mul_left ..)
  have hh (i : ZMod r) : c*r*r ≤ (fiber A r w).card * (lowSet B i).card := by
    rw [lowSet_eq hd]; exact hle _
  have hsum : ∑ i : ZMod r, (lowSet B i).card = c*r :=
    (card_eq_sum_card_fiberwise (f := red r) (t := univ) (by intro _ _; simp)).symm.trans
      (hs.2.1.symm.trans hk)
  have ht := sum_le_sum (s := univ) (fun i _ => hh i)
  rw [sum_const,card_univ,ZMod.card,smul_eq_mul,← mul_sum,hsum,
    show r*(c*r*r) = r^2*(c*r) by ring] at ht
  exact Nat.le_of_mul_le_mul_right ht (Nat.mul_pos u.cp u.hr.pos)

theorem high_high_needs_low (g : Multi p q r t) (hh : h = (p*q)^2) (he : N = h*r^2)
    (hs : IsSpectralPair N A B) (hk : A.card = p*q*t*r)
    (ha : ¬Low r A) (hb : ¬Low r B) : Low p A ∨ Low q A := by
  let u := g.params hh
  obtain ⟨hu',hfa⟩ := full_high g hh he hs hk ha hb
  obtain ⟨hu,hfb⟩ := full_high g hh he hs.symm (hs.2.1.symm.trans hk) hb ha
  have hsize (i : ZMod r) : p*q < (rows h A i).card := by
    rw [rows,card_image_of_injOn (low_inj g.hr he u.hc hs hb _)]
    have hlt : p*q < r^2 := by
      rw [pow_two]
      exact (Nat.mul_lt_mul_of_pos_right g.hpr g.hq.pos).trans_le
        (Nat.mul_le_mul_left _ g.hqr.le)
    exact hlt.trans_le (many_per_low u he hs hk hu hu' hfa hfb _)
  have hbig : h < p*A.card := by
    rw [hk,hh,show (p*q)^2 = p*(p*q^2) by ring]
    exact Nat.mul_lt_mul_of_pos_left (g.big rfl g.hqr) g.hp.pos
  by_contra! hn
  exact ha (match_low u he hs hk
    (match_avoiding u hh he g.hp g.hq g.hpq hs hb hbig hsize hn.1 hn.2))

theorem largest_low (g : Narrow p q r t) (hh : h = (p*q)^2) (he : N = h*r^2)
    (hs : IsSpectralPair N A B) (hk : A.card = p*q*t*r)
    (hn : ¬Tiles N A) (hn' : ¬Tiles N B) : Low r A ∨ Low r B := by
  have hN : N = (p*q*r)^2 := by rw [he,hh,mul_pow (p*q)]
  have hk' := hs.2.1.symm.trans hk
  by_contra! h
  obtain ⟨ha,hb⟩ := h
  have h1 := high_high_needs_low g.toMulti hh he hs hk ha hb
  have h2 := high_high_needs_low g.toMulti hh he hs.symm hk' hb ha
  have hp : Low p A := h1.elim id (fun hq => (g.lowQ hN hs hk hn hq).resolve_right ha)
  have hp' : Low p B := h2.elim id (fun hq => (g.lowQ hN hs.symm hk' hn' hq).resolve_right hb)
  exact g.no_bothP hN hs hk hp hp'

end Independent.Sizes
