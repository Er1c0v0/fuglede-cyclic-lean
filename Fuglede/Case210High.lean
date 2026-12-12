module
public import Fuglede.MultiResidual

/-! High-digit balance by counting the labels of a projected fibre. -/
@[expose] public section
namespace Independent.Case210
open FugledeCyclic Finset Sizes
variable {N h p q r c t b : ℕ} [NeZero N] [NeZero h] [NeZero r]
variable {A B : Finset (ZMod N)}

theorem labels_mod (u : Parameters h c r) (he : N = h*r^2)
    (hs : IsSpectralPair N A B) (hk : A.card = c*r) (ha : Low r A)
    (hi : Set.InjOn (red (N := N) h) ↑A)
    (hp : p.Prime) (hh : h = p^2*q) (hb : p^2*b < c) (hd : q < (b+1)*r)
    (w : ZMod N) (s t : ZMod r) :
    (slice r B w s).card ≡ (slice r B w t).card [MOD p] := by
  have hq : 0 < q := Nat.pos_of_mul_pos_left (hh ▸ NeZero.pos h : 0 < p^2*q)
  have : NeZero q := ⟨hq.ne'⟩
  have hrn : r ∣ N := (dvd_pow_self r (by decide : 2 ≠ 0)).trans
    (by rw [he]; exact dvd_mul_left ..)
  let X := rows h A (r := r)
  let V := fun i => (X i).image (red q)
  have hl (i) : b+1 ≤ (V i).card := by
    have hc : (X i).card = c := by
      unfold X rows
      rw [card_image_of_injOn (hi.mono (show (fiber A r (i.val : ZMod N) : Set (ZMod N)) ⊆ ↑A from filter_subset ..)),size_low u.hr he u.hc hk ha]
    have hle : (X i).card ≤ p^2 * (V i).card :=
      card_le_mul_card_image (X i) _ (fun z _ => fiber_le hq hh _ z)
    rw [hc] at hle
    by_contra! hn
    exact hb.not_ge (hle.trans (Nat.mul_le_mul_left _ (by omega)))
  have hoverlap : ∃ i j, i ≠ j ∧ ∃ z ∈ V i, z ∈ V j := by
    by_contra! hn
    have hdis : (↑(univ : Finset (ZMod r)) : Set (ZMod r)).PairwiseDisjoint V :=
      fun i _ j _ hij => disjoint_left.mpr (fun _ hx hy => hn i j hij _ hx hy)
    have hle := card_le_univ (univ.biUnion V)
    rw [card_biUnion hdis,ZMod.card] at hle
    have ht := (sum_le_sum (s := univ) (fun i _ => hl i)).trans hle
    rw [sum_const,card_univ,ZMod.card,smul_eq_mul,mul_comm] at ht
    exact hd.not_ge ht
  obtain ⟨i,j,hij,z,hzi,hzj⟩ := hoverlap
  obtain ⟨a,hai,rfl⟩ := mem_image.mp hzi
  obtain ⟨d,hdj,hda⟩ := mem_image.mp hzj
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hai
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hdj
  obtain ⟨hx',hxi⟩ := mem_filter.mp hx
  obtain ⟨hy',hyj⟩ := mem_filter.mp hy
  have hne : red r y ≠ red r x := by
    rw [hxi,hyj,red_cast hrn,red_cast hrn,ZMod.natCast_zmod_val,ZMod.natCast_zmod_val]
    exact hij.symm
  obtain ⟨k,hk',ho⟩ := diff_order hp hh
    (show red h y ≠ red h x from fun e => hne (congrArg _ (hi hy' hx' e))) ((red_eq_iff ..).mp hda)
  rw [← Nat.sub_add_cancel (mem_Icc.mp hk').1] at ho
  have hm := prime_mod hp ho (cross_low u.hr he u.hc hs hy' hx' hne w s t)
  unfold slice at hm ⊢
  rwa [card_image_of_injOn (exact_inj he u.hc B _),
    card_image_of_injOn (exact_inj he u.hc B _)] at hm

/-- The two-auxiliary-prime variant only needs a rounding gain for p. -/
theorem high_round (g : Multi p q r t) (hh : h = (p*q)^2) (he : N = h*r^2)
    (hs : IsSpectralPair N A B) (hk : A.card = p*q*t*r) (ha : Low r A)
    (hpt : p*t < r) (hb : p^2*b < p*q*t) (hd : q^2 < (b+1)*r) : High r B := by
  let u := g.params hh
  have hc := (Nat.coprime_primes g.hp g.hq).mpr g.hpq.ne
  have hq2 := g.unsat (mul_comm p q) g.hq g.hp g.hpq.ne' g.hqr
  have hh' := hh.trans (mul_pow p q 2)
  have heq := hh'.trans (mul_comm ..)
  by_contra hu
  have hi := inj_of_empty g.hr he hs (empty_levels (low_unique u he hs hk ha) hu)
  apply hu
  apply high_of_slices g.hr (by rw [he]; exact dvd_mul_left ..)
  intro w i
  have hle (s : ZMod r) := (bound_slice u he hs hk g.hq heq (hc.symm.pow_right _) hq2 w s).trans_lt
    (show q*p^2 < p*q*r by
      rw [pow_two,← mul_assoc,mul_comm q p]; exact Nat.mul_lt_mul_of_pos_left g.hpr
        (Nat.mul_pos g.hp.pos g.hq.pos))
  have h1 := labels_mod u he hs hk ha hi g.hp hh' hb hd w i 0
  have h2 := mod_slice u he hs hk ha hi g.hq heq (hc.symm.pow_right _)
    (dvd_mul_of_dvd_left (dvd_mul_left ..) _) hq2 (g.big (mul_comm p q) g.hpr)
    (by rw [mul_comm p q,mul_assoc]; exact Nat.mul_lt_mul_of_pos_left hpt g.hq.pos) w i 0
  have h3 := mod_r_slice u he hs hk ha w i 0
  exact Nat.ModEq.eq_of_lt_of_lt
    ((Nat.modEq_and_modEq_iff_modEq_mul g.toGap3.cop.symm).mp
      ⟨(Nat.modEq_and_modEq_iff_modEq_mul hc).mp ⟨h1,h2⟩,h3⟩) (hle i) (hle 0)

theorem high_210 {A B : Finset (ZMod 11025)} (hs : IsSpectralPair 11025 A B)
    (hk : A.card = 210) (ha : Low 7 A) : High 7 B := by
  have g : Multi 3 5 7 2 := ⟨⟨by decide,by decide,by decide,by decide,by decide,by decide⟩,
    by decide,by decide⟩
  exact high_round g rfl rfl hs hk ha (by decide) (b := 3) (by decide) (by decide)

end Independent.Case210
