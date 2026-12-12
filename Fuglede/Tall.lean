module
public import Fuglede.PureCross

@[expose] public section
namespace Independent
open Finset FugledeCyclic

variable {N h p q r : ℕ} [NeZero N] [NeZero h] [NeZero r] {A B : Finset (ZMod N)}

omit [NeZero h] in
theorem high_missing_low (g : Gap3 p q r) (he : N = (p*q)^2*r^2)
    (hs : IsSpectralPair N A B) (hk : A.card = p*q*r) (hl : Low r A)
    (hi : Set.InjOn (red (N := N) ((p*q)^2)) ↑A)
    (hem : ∃ w, fiber B r w = ∅) : High r B := by
  have : NeZero ((p*q)^2) := ⟨pow_ne_zero _ (Nat.mul_pos g.hp.pos g.hq.pos).ne'⟩
  have hc := g.cop.pow_right 2
  apply high_from_mod g he hs hk hl hi
  intro w s t
  unfold slice
  rw [← card_image_of_injOn (exact_inj he hc B (child r w s)),
    ← card_image_of_injOn (exact_inj he hc B (child r w t))]
  apply crossed_congr (j := 1) g rfl he hs hk hi
  · rw [pow_one]
    exact fun _ hx _ hy hne hxy => same_low_empty g.hr he hc hs hem hx hy hne hxy
  · rw [pow_one]
    exact fun _ hx _ hy hne => cross_low g.hr he hc hs hx hy hne w s t

omit [NeZero h] in
theorem cross_q_mod (g : Gap3 p q r) (he : N = (p*q)^2*r^2)
    (hs : IsSpectralPair N A B) (hk : A.card = p*q*r) (hl : Low r A)
    (hi : Set.InjOn (red (N := N) ((p*q)^2)) ↑A)
    (hp2 : p^2 < r) (w : ZMod N) (s t : ZMod r) :
    (slice r B w s).card ≡ (slice r B w t).card [MOD q] := by
  have : NeZero ((p*q)^2) := ⟨pow_ne_zero _ (Nat.mul_pos g.hp.pos g.hq.pos).ne'⟩
  have : NeZero (p^2) := ⟨pow_ne_zero _ g.hp.ne_zero⟩
  have hc := g.cop.pow_right 2
  have hd : r ∣ N := (dvd_pow_self r (by decide : 2 ≠ 0)).trans
    (show r^2 ∣ N by rw [he]; exact dvd_mul_left ..)
  have hall (i : ZMod r) : ∃ z ∈ A, red r z = i := by
    have hh := low_card g.hr he hc hk hl (i.val : ZMod N)
    have hne : (fiber A r (i.val : ZMod N)).Nonempty := card_pos.mp
      (hh.symm ▸ Nat.mul_pos g.hp.pos g.hq.pos)
    simpa only [fiber,red_cast hd,ZMod.natCast_zmod_val,filter_nonempty_iff] using hne
  choose z hz hzi using hall
  let f := fun i => red (p^2) (red ((p*q)^2) (z i))
  have hm : ¬ Function.Injective f := by
    intro hu
    have ht := Fintype.card_le_of_injective f hu
    rw [ZMod.card,ZMod.card] at ht
    exact hp2.not_ge ht
  unfold Function.Injective at hm
  push Not at hm
  obtain ⟨i,l,hf,hil⟩ := hm
  have heq : red r (z i) ≠ red r (z l) := by rw [hzi,hzi]; exact hil
  have hv : red ((p*q)^2) (z i) ≠ red ((p*q)^2) (z l) :=
    fun e => heq (congrArg _ (hi (hz i) (hz l) e))
  obtain ⟨k,hk',ho⟩ := diff_order g.hq
    (show (p*q)^2 = q^2*p^2 by rw [mul_pow,mul_comm]) hv
    ((red_eq_iff ..).mp (show red (p^2) (red ((p*q)^2) (z i)) =
      red (p^2) (red ((p*q)^2) (z l)) from hf))
  have h1 := (mem_Icc.mp hk').1
  rw [← Nat.sub_add_cancel h1] at ho
  have hw := prime_mod g.hq ho (cross_low g.hr he hc hs (hz i) (hz l) heq w s t)
  unfold slice at hw ⊢
  rwa [card_image_of_injOn (exact_inj he hc B _),
    card_image_of_injOn (exact_inj he hc B _)] at hw

omit [NeZero h] in
theorem tall_full (g : Gap3 p q r) (he : N = (p*q)^2*r^2)
    (hs : IsSpectralPair N A B) (hk : A.card = p*q*r) (hl : Low r A)
    (htall : p*q < q + (r-1))
    (hfull : ∀ w, (fiber B r w).Nonempty)
    (hm : ∀ w s t, (slice r B w s).card ≡ (slice r B w t).card [MOD q]) :
    ∀ w t, (slice r B w t).Nonempty := by
  have hc := g.cop.pow_right 2
  have hd : r ∣ N := (dvd_pow_self r (by decide : 2 ≠ 0)).trans
    (show r^2 ∣ N by rw [he]; exact dvd_mul_left ..)
  let f := fun i => (B.filter (fun z => red r z = i)).card
  have hf (i : ZMod r) : r ≤ f i := by
    let w : ZMod N := i.val
    have hdiv := cut_dvd g.hr he hc (by decide) (j := 1) (by decide) hs 0 w
    change B.card ∣ (fiber B (r^1) w).card * (fiber A (r^1) 0).card at hdiv
    rw [← hs.2.1,hk,pow_one,low_card g.hr he hc hk hl,mul_comm (p*q) r] at hdiv
    have hl' := Nat.le_of_dvd (card_pos.mpr (hfull w))
      (Nat.dvd_of_mul_dvd_mul_right (Nat.mul_pos g.hp.pos g.hq.pos) hdiv)
    simpa only [f,w,fiber,red_cast hd,ZMod.natCast_zmod_val] using hl'
  intro w t
  by_contra! ht
  obtain ⟨z,hz⟩ := hfull w
  obtain ⟨hz,hzw⟩ := mem_filter.mp hz
  have hcounts := fiber_counts (j := 1) (A := B) (p := r)
    (show r^1*r ∣ N by rw [← pow_succ,he]; exact dvd_mul_left ..) w
  rw [pow_one] at hcounts
  have hbig : q*r ≤ f (red r w) := by
    change q*r ≤ (fiber B r w).card
    rw [← hcounts]
    have hpos : ∃ u : ZMod r, (slice r B w u).Nonempty := by
      by_contra! h0
      have h0' : ∀ u : ZMod r, fiber B (r^(1+1)) (child r w u) = ∅ := h0
      simp only [h0',card_empty,sum_const_zero,eq_comm] at hcounts
      exact (card_pos.mpr (hfull w)).ne' hcounts
    obtain ⟨u,hu⟩ := hpos
    have hqu := hm w u t
    rw [ht,card_empty,Nat.modEq_zero_iff_dvd] at hqu
    have hdv := ((Nat.coprime_primes g.hq g.hr).mpr g.hqr.ne).mul_dvd_of_dvd_of_dvd
      hqu (slice_dvd g he hs hk hl w t u ht)
    exact (Nat.le_of_dvd (card_pos.mpr hu) hdv).trans
      (single_le_sum (f := fun i : ZMod r => (slice r B w i).card)
        (fun _ _ => Nat.zero_le _) (mem_univ u))
  have hsum : ∑ t, f t = p*q*r :=
    (card_eq_sum_card_fiberwise (f := red r) (t := univ)
      (by intro i _; simp) (s := B)).symm.trans (hs.2.1.symm.trans hk)
  have hh := sum_le_sum (s := univ.erase (red r w)) (fun i _ => hf i)
  rw [sum_const,card_erase_of_mem (mem_univ _),card_univ,ZMod.card,smul_eq_mul] at hh
  have hu := Nat.add_le_add hbig hh
  rw [← add_mul,add_sum_erase _ f (mem_univ _),hsum] at hu
  exact (Nat.mul_lt_mul_of_pos_right htall g.hr.pos).not_ge hu

omit [NeZero h] in
theorem tall_complement (g : Gap3 p q r) (he : N = (p*q)^2*r^2)
    (hs : IsSpectralPair N A B) (hk : A.card = p*q*r) (hl : Low r A)
    (htall : p*q < q + (r-1)) (hp2 : p^2 < r) : High r B := by
  have : NeZero ((p*q)^2) := ⟨pow_ne_zero _ (Nat.mul_pos g.hp.pos g.hq.pos).ne'⟩
  have hd : r^2 ∣ N := by rw [he]; exact dvd_mul_left ..
  by_contra hu
  have hi := inj_of_empty g.hr he hs (empty_levels (not_both_low g he hk hs hl) hu)
  by_cases hem : ∃ w, fiber B r w = ∅
  · exact hu (high_missing_low g he hs hk hl hi hem)
  push Not at hem
  have hm := cross_q_mod g he hs hk hl hi hp2
  have hall := tall_full g he hs hk hl htall hem hm
  have hkb := hs.2.1.symm.trans hk
  have hdiv (f : ZMod (r^1) → ZMod r) : q ∣ (layer B r 1 f).card := by
    apply g.cop.symm.of_dvd_left (dvd_mul_left q p) |>.dvd_of_dvd_mul_left (m := r)
    have hh : (r : ZMod q) * (↑(layer B r 1 f).card : ZMod q) = 0 := by
      have hzero : ((↑(∑ t : ZMod r, (layer B r 1 (fun z => f z+t)).card) : ZMod q)) = 0 := by
        rw [layers_card,hkb,ZMod.natCast_eq_zero_iff]
        exact dvd_mul_of_dvd_left (dvd_mul_left ..) _
      have eq (t : ZMod r) : (↑(layer B r 1 (fun z => f z+t)).card : ZMod q) =
          (↑(layer B r 1 f).card : ZMod q) := by
        rw [layer_counts hd,layer_counts hd,Nat.cast_sum,Nat.cast_sum]
        exact sum_congr rfl fun i _ => (ZMod.natCast_eq_natCast_iff ..).mpr (hm _ _ _)
      simpa only [Nat.cast_sum,eq,sum_const,card_univ,ZMod.card,nsmul_eq_mul] using hzero
    rwa [← ZMod.natCast_eq_zero_iff,Nat.cast_mul]
  have hle (f : ZMod (r^1) → ZMod r) : p*q ≤ (layer B r 1 f).card := by
    have hh : r ≤ (layer B r 1 f).card := by
      have ht := sum_le_sum (s := univ) (fun i : ZMod (r^1) => fun _ =>
        show 1 ≤ (slice r B i.val (f i)).card from card_pos.mpr (hall _ _))
      rw [layer_counts hd]
      simpa only [sum_const,card_univ,ZMod.card,pow_one,smul_eq_mul,mul_one] using ht
    obtain ⟨k,hk'⟩ := hdiv f
    rw [hk'] at hh ⊢
    rw [mul_comm p q]
    apply Nat.mul_le_mul_left
    by_contra! hk''
    have hk1 : q*k+q ≤ p*q := by
      rw [← Nat.mul_succ,mul_comm p q]
      exact Nat.mul_le_mul_left _ hk''
    omega
  have hsiz (f : ZMod (r^1) → ZMod r) : (layer B r 1 f).card = p*q := by
    have hh := all_equal_average (fun t => (layer B r 1 (fun z => f z+t)).card)
      ((layers_card B f).trans hkb) (fun t => hle _) 0
    simpa using hh
  apply hu
  apply (pureZero_iff hd (mem_Icc.mpr (by decide : 1 ≤ 2 ∧ 2 ≤ 2)) (order_div hd)).mpr
  have hsum (f f' : ZMod (r^1) → ZMod r) :
      ∑ _ ∈ layer B r 1 f, (1 : ℂ) = ∑ _ ∈ layer B r 1 f', (1 : ℂ) := by simp [hsiz]
  simpa using layer_cancel (j := 1) g.hr hd (fun _ => 1) (order_div hd) hsum

structure BinaryRange (q r : ℕ) : Prop where
  hq : q.Prime
  hr : r.Prime
  h2q : 2 < q
  hqr : q < r
  hrn : r < 2*q

omit [NeZero r] in
theorem BinaryRange.sep (g : BinaryRange q r) : q+2 ≤ r := by
  have hh := g.hq.odd_of_ne_two g.h2q.ne'
  have hl := g.hr.odd_of_ne_two (g.h2q.trans g.hqr).ne'
  obtain ⟨a,ha⟩ := hh
  obtain ⟨b,hb⟩ := hl
  have := g.hqr
  omega

omit [NeZero r] in
theorem BinaryRange.eight (g : BinaryRange q r) : 8*q < r^2 := by
  have h1 := g.sep
  have h2 := g.h2q
  nlinarith [Nat.pow_le_pow_left h1 2]

omit [NeZero r] in
theorem BinaryRange.gap (g : BinaryRange q r) : Gap3 2 q r := by
  exact ⟨Nat.prime_two,g.hq,g.hr,g.h2q,g.hqr,g.hrn⟩

omit [NeZero h] in
theorem binary_complement (g : BinaryRange q r) (he : N = (2*q)^2*r^2)
    (hs : IsSpectralPair N A B) (hk : A.card = 2*q*r) (hl : Low r A) : High r B :=
  tall_complement g.gap he hs hk hl (by have := g.sep; omega)
    (by have := g.sep; have := g.h2q; omega)

end Independent
