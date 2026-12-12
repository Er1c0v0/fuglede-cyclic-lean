module
public import Fuglede.NarrowHinge

/-! When the column family is fixed modulo p, all p-coordinates of
order at most p give the same comparison on that family. -/
@[expose] public section
namespace Independent.Sizes
open Finset FugledeCyclic OddReduction

variable {N h c p q r t d : ℕ} [NeZero N] [NeZero h] [NeZero r] {A B : Finset (ZMod N)}
variable {F G : ZMod r → Finset (ZMod h)}

theorem fixed_translate (hf : FixedLow p G) (hne : (pool G).Nonempty)
    {z u : ZMod h} (hzu : addOrderOf (z-u) ∣ p) (i j : ZMod r)
    (heq : coeff (G i) u = coeff (G j) u) : coeff (G i) z = coeff (G j) z := by
  obtain ⟨a,ha⟩ := hne
  have h (l : ZMod r) : coeff (G l) z = charPair h a (z-u) * coeff (G l) u := by
    unfold coeff
    rw [mul_sum]
    refine sum_congr rfl (fun y hy => ?_)
    rw [eq_char_of_red hzu (hf a ha y (pool_mem.mpr ⟨l,hy⟩)),←charPair_add,sub_add_cancel]
  rw [h i,h j,heq]

theorem fixed_period (g : Axes p q r t) (hh : h = (p*q)^2)
    (hc : CrossEq F G) (hf : Hit F h) (hg : FixedLow p G) (hne : (pool G).Nonempty)
    (hpair : ∃ i j, i ≠ j ∧ ∃ x ∈ F i, ∃ y ∈ F j,
      red p x = red p y ∧ red q x ≠ red q y) (i j : ZMod r) :
    Whole (p^2*q) (G i \ G j) := by
  have he := hh.trans (mul_pow p q 2)
  have hd : h = p^2*q*q := by rw [he,pow_two q,mul_assoc]
  have hpd : p^2 ∣ h := ⟨_,he⟩
  have hqd : q^2 ∣ h := by rw [he]; exact dvd_mul_left ..
  have hp' := dvd_pow_self p (by decide : 2 ≠ 0)
  have hq' := dvd_pow_self q (by decide : 2 ≠ 0)
  have : NeZero (p^2) := ⟨pow_ne_zero _ g.hp.ne_zero⟩
  have : NeZero (q^2) := ⟨pow_ne_zero _ g.hq.ne_zero⟩
  intro v hv b hb
  refine PeriodDiff.sdiff_dvd (show p^2*q ∣ h from ⟨_,hd⟩) ?_ hv hb
  intro z hz
  have hq0 : red q z ≠ 0 := mt (red_zero (Nat.mul_pos (pow_pos g.hp.pos 2) g.hq.pos)
    hd z).mp hz
  by_cases hp0 : red p z = 0
  case neg =>
    have hz' : addOrderOf z = h := by
      simpa using full_order g.hp g.hq hh (x := z) (y := 0)
        (by rw [red_eq (hp'.trans hpd) 0,map_zero]; exact hp0)
        (by rw [red_eq (hq'.trans hqd) 0,map_zero]; exact hq0)
    exact hit_coeff hc hf hz' i j
  obtain ⟨l,k,hlk,x,hx,y,hy,hxy,hxy'⟩ := hpair
  obtain ⟨u,hu,hu'⟩ := crt_exists he ((g.cop.pow_left 2).pow_right 2)
    (red (p^2) (x-y)) (red (q^2) z)
  have hv : red p u = 0 := (lesser hu).trans ((red_sub_eq (hp'.trans hpd) x y).mpr hxy)
  have hzu : addOrderOf (z-u) ∣ p :=
    (order_dvd_iff_modEq g.hp.pos (show h = p*(p*q^2) by rw [hh]; ring)).mpr
      ((red_eq_iff ..).mp ((red_mul_iff (g.cop.pow_right 2) z u).mpr
        ⟨hp0.trans hv.symm,hu'.symm⟩))
  have hqu : red q u ≠ 0 := (lesser hu').trans_ne hq0
  have ho : addOrderOf (x-y) = addOrderOf u := by
    apply match_order g.hp g.hq g.cop he
    · exact iff_of_true hxy hv
    · rw [hu,red_sub_eq hpd]
    · exact iff_of_false hxy' hqu
    · exact iff_of_false (mt lesser hxy') (fun e => hqu (by rw [←red_red hq' u,e,red_eq hq',map_zero]))
  exact fixed_translate hg hne hzu i j
    (hit_coeff hc (show Hit F (addOrderOf u) from ⟨l,k,hlk,x,hx,y,hy,ho⟩) rfl i j)

theorem avoid_of_fixed (g : Axes p q r t) (hh : h = (p*q)^2)
    (he : N = h*r^2) (hs : IsSpectralPair N A B) (hk : A.card = p*q*t*r)
    (hl : Low r A) (hu : High r B) (w : ZMod N)
    (ha : Avoid (rows h A (r := r)) q) (hp : ¬Avoid (rows h A (r := r)) p)
    (hf : Hit (rows h A (r := r)) h) (hg : FixedLow p (cols h B w (r := r)))
    (hm : Many (cols h B w (r := r)) c) :
    ∀ i j : ZMod r, Whole (p^2*q) (cols h B w i \ cols h B w j) := by
  let u := g.params hh
  have hc := (cross_families g.hr he u.hc hs (low_unique u he hs hk hl) w).1
  have hd : p^2 ∣ h := by rw [hh,mul_pow]; exact dvd_mul_right ..
  have hpN : N = (q*r)^2*p^2 := by rw [he,hh]; ring
  have hcp := g.cop.mul_right ((Nat.coprime_primes g.hp g.hr).mpr g.hpr.ne)
  have hks : A.card = q*t*r*p := by rw [hk]; ac_rfl
  by_cases hpa : Low p A
  case neg =>
    have hva := cols_avoid_general u he hs w g.hp hd hpa
    exact whole_from_cube g.hq g.hp g.hp2 (hh.trans (by rw [mul_comm]))
      (by rw [hh]; ring) (show h = p*(p*q^2) by rw [hh]; ring) hc hf hva
  have hpb := no_double g.hp hpN (hcp.pow_right 2) hks
    (Nat.mul_pos (Nat.mul_pos g.hq.pos g.positive) g.hr.pos)
    (g.hp.coprime_iff_not_dvd.mpr g.nondiv) hs hpa
  obtain ⟨hins,hall⟩ := split_pure u he hs g.hp hd hpb hp
  have hpt := inside_bound g hh he hs hk hl hu hins hall
  have hrd := (dvd_pow_self r (by decide : 2 ≠ 0)).trans
    (show r^2 ∣ N by rw [he]; exact dvd_mul_left ..)
  have hcnt := size_low g.hp hpN (hcp.pow_right 2) hks hpa ((0 : ZMod h).val : ZMod N)
  rw [row_count ((dvd_pow_self p (by decide : 2 ≠ 0)).trans hd) (show h ∣ N from ⟨_,he⟩) hrd
    (low_inj g.hr he u.hc hs (low_unique u he hs hk hl)) 0] at hcnt
  exact fixed_period g hh hc hf hg (card_pos.mp ((pow_pos g.hr.pos 2).trans_le (pool_many hm)))
    (same_low_pair g hh ha hpt _ hcnt)

end Independent.Sizes
