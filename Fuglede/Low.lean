module
public import Fuglede.Choice

@[expose] public section
namespace Independent
open Finset FugledeCyclic

variable {N p q r n h j : ℕ} [NeZero N] [NeZero h] [NeZero r] {A B : Finset (ZMod N)}

theorem dvd_average (hn : r.Coprime n) (f : ZMod r → ℕ)
    (hs : ∑ i, f i = n*r) {a : ℕ} (he : ∀ i, f i ≡ a [MOD n]) : n ∣ a := by
  have hh : (↑(∑ i, f i) : ZMod n) = ↑(r*a) := by
    rw [Nat.cast_sum]
    simp only [fun i => (ZMod.natCast_eq_natCast_iff ..).mpr (he i),
      sum_const,card_univ,ZMod.card,nsmul_eq_mul,Nat.cast_mul]
  rw [hs,Nat.cast_mul,ZMod.natCast_self,zero_mul,eq_comm,ZMod.natCast_eq_zero_iff] at hh
  exact hn.symm.dvd_of_dvd_mul_left hh

theorem all_equal_average (f : ZMod r → ℕ) (hs : ∑ i, f i = n*r)
    (hb : ∀ i, n ≤ f i) (t : ZMod r) : f t = n := by
  symm
  apply (hb t).eq_of_not_lt
  intro ht
  have hh : ∑ _ : ZMod r, n < ∑ i, f i :=
    sum_lt_sum (fun i _ => hb i) ⟨t,mem_univ _,ht⟩
  rw [hs,sum_const,card_univ,ZMod.card,smul_eq_mul,mul_comm r n] at hh
  exact lt_irrefl _ hh

omit [NeZero h] [NeZero N] [NeZero r] in
theorem diff_layer {x y : ZMod N} {i l : ZMod r}
    (hx : x ∈ layer A r j (fun _ => i)) (hy : y ∈ layer A r j (fun _ => l))
    (hne : i ≠ l) : red (r^(j+1)) x ≠ red (r^(j+1)) y := by
  intro he
  have h1 := (mem_filter.mp hx).2
  have h2 := (mem_filter.mp hy).2
  dsimp only at h1 h2
  apply hne
  rw [← h1,← h2,ZMod.natCast_eq_natCast_iff]
  rw [red_eq_iff,pow_succ] at he
  change x.val / r^j % r = y.val / r^j % r
  rw [← Nat.mod_mul_right_div_self,← Nat.mod_mul_right_div_self y.val]
  exact congrArg (· / r^j) he

theorem period_layers (g : Range3 p q r) (hh : h = (p*q)^2) (he : N = h*r^2)
    (hk : A.card = p*q*r) (hi : Set.InjOn (red (N := N) h) ↑A)
    (hj : j+1 ∈ pureZeroLevels N r 2 A) {X Y : Finset (ZMod h)}
    (hz : ∀ x ∈ A, ∀ y ∈ A, red (r^(j+1)) x ≠ red (r^(j+1)) y →
      coeff X (red h x - red h y) = coeff Y (red h x - red h y)) : PeriodDiff (p*q) X Y := by
  let F := fun t : ZMod r => (layer A r j (fun _ => t)).image (red h)
  have hc : r.Coprime h := hh.symm ▸ g.cop.pow_right _
  apply period_of_cross g hh F
  · intro t
    unfold F
    rw [card_image_of_injOn (hi.mono (layer_subset ..))]
    have hl := layer_card g.hr he hc hj (fun _ => t)
    rw [hk,mul_comm (p*q)] at hl
    rw [Nat.eq_of_mul_eq_mul_left g.hr.pos hl]
    exact g.hrn.le
  · intro i l hil
    apply disjoint_left.mpr
    intro z hx hy
    obtain ⟨x,hX,rfl⟩ := mem_image.mp hx
    obtain ⟨y,hY,hyx⟩ := mem_image.mp hy
    have hy' := hi (mem_filter.mp hY).1 (mem_filter.mp hX).1 hyx
    exact diff_layer hX hY hil (congrArg _ hy'.symm)
  · intro i l hil x hx y hy
    obtain ⟨x,hX,rfl⟩ := mem_image.mp hx
    obtain ⟨y,hY,rfl⟩ := mem_image.mp hy
    exact hz x (mem_filter.mp hX).1 y (mem_filter.mp hY).1 (diff_layer hX hY hil)

omit [NeZero h] [NeZero r] [NeZero N] in
theorem impossible_proj [NeZero ((p*q)^2)] (g : Gap3 p q r) (hk : A.card = p*q*r)
    (hpr : Projects ((p*q)^2) A B) : False :=
  no_two_prime g.hp g.hq g.hr g.hpq (g.hpq.trans g.hqr) g.hqr.ne rfl
    ((card_image_of_injOn hpr.1).trans hk) hpr.2.2

omit [NeZero h] in
theorem contradiction_low (g : Gap3 p q r) (he : N = (p*q)^2*r^2)
    (hs : IsSpectralPair N A B) (hk : A.card = p*q*r)
    (hb : ¬ Low r B) (hf : Free ((p*q)^2) r A B)
    (hmod : ∀ w v : ZMod N, (fiber B r w).card ≡ (fiber B r v).card [MOD p*q]) :
    False := by
  have : NeZero ((p*q)^2) := ⟨pow_ne_zero _ (Nat.mul_pos g.hp.pos g.hq.pos).ne'⟩
  have hc := g.cop.pow_right 2
  have hd : r ∣ N := (dvd_pow_self r (by decide : 2 ≠ 0)).trans
    (show r^2 ∣ N by rw [he]; exact dvd_mul_left ..)
  let f := fun t => (B.filter (fun x => red r x = t)).card
  have hsum : ∑ t, f t = p*q*r :=
    (card_eq_sum_card_fiberwise (f := red r) (t := univ)
      (by intro z _; simp) (s := B)).symm.trans (hs.2.1.symm.trans hk)
  have hbound (t) : p*q ≤ f t := by
    have hne : (fiber B r (t.val : ZMod N)).Nonempty := by
      by_contra! hn
      exact impossible_proj g hk (project_empty_low g.hr he hc hs hf ⟨_,hn⟩)
    have hp : 0 < f t := by
      simpa only [f,fiber,red_cast hd,ZMod.natCast_zmod_val] using card_pos.mpr hne
    apply Nat.le_of_dvd hp
    apply dvd_average g.cop f hsum
    intro i
    simpa only [f,fiber,red_cast hd,ZMod.natCast_zmod_val] using
      hmod (i.val : ZMod N) (t.val : ZMod N)
  apply hb
  apply uniform_zero (j := 0) g.hr (by rw [he]; exact dvd_mul_left ..) (by decide)
  intro w
  rw [pow_zero,fiber_one,pow_one,← hs.2.1,hk,mul_comm (p*q)]
  exact congrArg (r * ·) (all_equal_average f hsum hbound (red r w)).symm

omit [NeZero h] in
theorem low_of_free (g : Range3 p q r) (he : N = (p*q)^2*r^2)
    (hs : IsSpectralPair N A B) (hk : A.card = p*q*r)
    (ha : ¬ Low r A) (hb : ¬ Low r B) (hf : Free ((p*q)^2) r A B) : False := by
  have : NeZero ((p*q)^2) := ⟨pow_ne_zero _ (Nat.mul_pos g.hp.pos g.hq.pos).ne'⟩
  have hc := g.cop.pow_right 2
  have hi := hf.inj g.hr he hc hs hb
  have hhi : High r A := by
    by_contra hn
    have hB := inj_of_empty g.hr he hs.symm (empty_levels ha hn)
    have hle := multiplicity_obstruction g.hp g.hq g.hr g.hpq (g.hpq.trans g.hqr)
      g.hqr.ne (by decide) he hk hs (mult_one hi) (mult_one hB)
    rw [one_mul,one_mul,mul_comm (r-1)] at hle
    exact g.rbig.not_ge hle
  have hj := low_inj g.hr he hc hs.symm ha
  have hmod (w v : ZMod N) : (fiber B r w).card ≡ (fiber B r v).card [MOD p*q] := by
    rw [← card_image_of_injOn (hj w),← card_image_of_injOn (hj v)]
    apply PeriodDiff.modEq rfl
    apply period_layers (j := 1) g rfl he hk hi hhi
    intro x hx y hy hne
    rw [coeff,coeff,sum_image (hj w),sum_image (hj v)]
    exact cross_free g.hr he hc hs hf hx hy hne w v
  exact contradiction_low g.gap he hs hk hb hf hmod

omit [NeZero h] in
theorem some_low (g : Range3 p q r) (he : N = (p*q)^2*r^2)
    (hs : IsSpectralPair N A B) (hk : A.card = p*q*r) : Low r A ∨ Low r B := by
  by_contra hh
  obtain ⟨ha,hb⟩ := not_or.mp hh
  rcases free_or_free g.gap he hs hk ha hb with hf|hf
  · exact low_of_free g he hs hk ha hb hf
  · exact low_of_free g he hs.symm (hs.2.1.symm.trans hk) hb ha hf

end Independent
