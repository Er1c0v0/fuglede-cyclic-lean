module
public import Fuglede.MultiBase

@[expose] public section
namespace Independent.Sizes
open Finset FugledeCyclic
variable {N h p q r t c L K : ℕ} [NeZero N] [NeZero h] [NeZero r] {A B : Finset (ZMod N)}

theorem mod_slice (g : Parameters h c r) (he : N = h*r^2)
    (hs : IsSpectralPair N A B) (hk : A.card = c*r) (hl : Low r A)
    (hi : Set.InjOn (red (N := N) h) ↑A)
    (hL : L.Prime) (hh : h = L^2*K) (hcop : L.Coprime K) (hd : L ∣ c)
    (hne : ¬L^2 ∣ c*r) (hlarge : L*K < c*r) (hsmall : c < L*r)
    (w : ZMod N) (s t : ZMod r) :
    (slice r B w s).card ≡ (slice r B w t).card [MOD L] := by
  have hex : ∃ x ∈ A, ∃ y ∈ A, red r x ≠ red r y ∧
      ∃ k, addOrderOf (red h x - red h y) = L^(k+1) := by
    by_contra! hm
    have ht : A.card ≤ L*K := by
      apply cap hL he hh hcop hs.symm.1 (by rwa [← hs.2.1,hk]) hi
      intro x hx y hy hxy hdiv
      obtain ⟨k,_,ho⟩ := (Nat.dvd_prime_pow hL).mp hdiv
      cases k with
      | zero =>
        rw [pow_zero] at ho
        have hu := addOrderOf_dvd_iff_nsmul_eq_zero.mp (dvd_of_eq ho)
        rw [one_smul,sub_eq_zero] at hu
        exact (hxy (hi hx hy hu)).elim
      | succ k =>
        have hlow : red r x = red r y := by
          by_contra h
          exact hm x hx y hy h k ho
        by_cases hfull : red (r^2) x = red (r^2) y
        · exact unphase_exact g.hr he g.hc hs hx hy hxy hfull
        exact same_low_empty g.hr he g.hc hs
          (force_empty g he hs hk hl hL hd hsmall hx hy hfull hlow ho) hx hy hxy hlow
    exact hlarge.not_ge (hk.ge.trans ht)
  obtain ⟨x,hx,y,hy,hxy,k,ho⟩ := hex
  have hu := prime_mod hL ho (cross_low g.hr he g.hc hs hx hy hxy w s t)
  unfold slice at hu ⊢
  rwa [card_image_of_injOn (exact_inj he g.hc B _),
    card_image_of_injOn (exact_inj he g.hc B _)] at hu

theorem high_double (g : Multi p q r t) (hh : h = (p*q)^2) (he : N = h*r^2)
    (hs : IsSpectralPair N A B) (hk : A.card = p*q*t*r)
    (hw : q*t < r) (hl : Low r A) : High r B := by
  let u := g.params hh
  have hpq := (Nat.coprime_primes g.hp g.hq).mpr g.hpq.ne
  have hp2 := g.unsat rfl g.hp g.hq g.hpq.ne g.hpr
  have hq2 := g.unsat (mul_comm p q) g.hq g.hp g.hpq.ne' g.hqr
  have heq : h = p^2*q^2 := hh.trans (mul_pow ..)
  by_contra hu
  have hi := inj_of_empty g.hr he hs (empty_levels (low_unique u he hs hk hl) hu)
  apply hu
  apply high_of_slices g.hr (by rw [he]; exact dvd_mul_left ..)
  intro w i
  have hle (s : ZMod r) := (bound_slice u he hs hk g.hp heq (hpq.pow_right _) hp2 w s).trans_lt
    (show p*q^2 < p*q*r by rw [pow_two,←mul_assoc]; exact Nat.mul_lt_mul_of_pos_left g.hqr (Nat.mul_pos g.hp.pos g.hq.pos))
  have h1 := mod_slice u he hs hk hl hi g.hp heq (hpq.pow_right _)
    (dvd_mul_of_dvd_left (dvd_mul_right ..) _) hp2 (g.big rfl g.hqr)
    (by rw [mul_assoc]; exact Nat.mul_lt_mul_of_pos_left hw g.hp.pos) w i 0
  have h2 := mod_slice u he hs hk hl hi g.hq (heq.trans (mul_comm ..)) (hpq.symm.pow_right _)
    (dvd_mul_of_dvd_left (dvd_mul_left ..) _) hq2 (g.big (mul_comm p q) g.hpr)
    (by rw [mul_comm p q,mul_assoc]; exact Nat.mul_lt_mul_of_pos_left (g.smaller hw) g.hq.pos) w i 0
  have h3 := mod_r_slice u he hs hk hl w i 0
  exact Nat.ModEq.eq_of_lt_of_lt
    ((Nat.modEq_and_modEq_iff_modEq_mul g.toGap3.cop.symm).mp
      ⟨(Nat.modEq_and_modEq_iff_modEq_mul hpq).mp ⟨h1,h2⟩,h3⟩) (hle i) (hle 0)

end Independent.Sizes
