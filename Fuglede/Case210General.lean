module
public import Fuglede.MultiResidual
public import Fuglede.Case210Low

@[expose] public section
namespace Independent.Case210
open Finset FugledeCyclic Sizes
variable {N h p q r t : ℕ} [NeZero N] [NeZero h] [NeZero r]
variable {A B : Finset (ZMod N)}

theorem low_general (g : Multi p q r t) (hh : h = (p*q)^2) (he : N = h*r^2)
    (hs : IsSpectralPair N A B) (hk : A.card = p*q*t*r) (ht : t < r) :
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
  have hg : 1*h < (r-1)*A.card := by rwa [one_mul,hk]
  by_cases hB : High r B
  case neg =>
    exact aux hs hk ha hb (free_of_small g.hr he u.hc hs ha
      (mult_one (inj_of_empty g.hr he hs (empty_levels hb hB))) (by decide) hg)
  by_cases hA : High r A
  case neg =>
    exact aux hs.symm (hs.2.1.symm.trans hk) hb ha (free_of_small g.hr he u.hc hs.symm hb
      (mult_one (inj_of_empty g.hr he hs.symm (empty_levels ha hA))) (by decide) (by rwa [← hs.2.1]))
  by_cases hfa : AtEvery r A
  case neg =>
    unfold AtEvery at hfa
    push Not at hfa
    obtain ⟨x,hx⟩ := hfa
    exact aux hs hk ha hb (free_of_missing g.hr u.hr2 he u.hc hs
      ⟨x,hx⟩)
  by_cases hfb : AtEvery r B
  case neg =>
    unfold AtEvery at hfb
    push Not at hfb
    obtain ⟨x,hx⟩ := hfb
    exact aux hs.symm (hs.2.1.symm.trans hk) hb ha (free_of_missing g.hr u.hr2 he u.hc hs.symm
      ⟨x,hx⟩)
  by_cases hp : AllDiv r p A
  · exact high_conflict g hh he ht hs hk hA hB ha hb hfa hfb
      (axes_of g g.hq g.hp g.hpq.ne' g.hqr g.hpr) (mul_comm ..)
      (not_both_div g hh he ht hk hA hfa hp)
  exact high_conflict g hh he ht hs hk hA hB ha hb hfa hfb
    (axes_of g g.hp g.hq g.hpq.ne g.hpr g.hqr) rfl hp


end Independent.Case210
