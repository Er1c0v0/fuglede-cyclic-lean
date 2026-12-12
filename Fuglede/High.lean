module
public import Fuglede.Low

@[expose] public section
namespace Independent
open Finset FugledeCyclic

variable {N p q r h : ℕ} [NeZero N] [NeZero h] [NeZero r] {A B : Finset (ZMod N)}

omit [NeZero h] [NeZero r] in
theorem slice_trace (U B : Finset (ZMod N)) (w : ZMod N) (t : ZMod r) :
    (rectangle U B r 2 h 2 (child r w t)).trace =
      (↑(U.card * (slice r B w t).card) : ℂ) := by
  simp [Matrix.trace,rectangle,piece,slice]

omit [NeZero h] in
theorem slice_dvd (g : Gap3 p q r) (he : N = (p*q)^2*r^2)
    (hs : IsSpectralPair N A B) (hk : A.card = p*q*r) (hl : Low r A)
    (w : ZMod N) (s t : ZMod r) (hz : slice r B w s = ∅) :
    r ∣ (slice r B w t).card := by
  let U := fiber A (r^(2-1)) 0
  let D := fun i : ZMod r => rectangle U B r 2 ((p*q)^2) 2 (child r w i)
  have hd (i : ZMod r) :
      (A.card : ℂ) • D i - D i * D i = (A.card : ℂ) • D 0 - D 0 * D 0 := by
    have hh := rectangle_difference g.hr he (g.cop.pow_right 2)
      (by decide : 1 < 2) hs 0 w i
    simpa only [D,U,pow_one,child_zero] using! hh
  have hzero : D s = 0 := by
    ext x y
    simp only [D,rectangle,Matrix.of_apply,piece,top_zero he,↓reduceIte,Matrix.zero_apply]
    unfold slice at hz
    rw [hz,sum_empty]
  have hh := (hd t).trans (hd s).symm
  rw [hzero,smul_zero,Matrix.zero_mul,sub_self,sub_eq_zero] at hh
  have hv := scaled_trace_dvd (D t) (card_pos.mpr hs.1).ne' hh.symm
    (slice_trace U B w t)
  unfold U at hv
  rw [show r^(2-1)=r from pow_one r,hk,low_card g.hr he (g.cop.pow_right 2) hk hl] at hv
  exact Nat.dvd_of_mul_dvd_mul_left (Nat.mul_pos g.hp.pos g.hq.pos) hv

omit [NeZero h] in
theorem layer_congr (g : Range3 p q r) (he : N = (p*q)^2*r^2)
    (hs : IsSpectralPair N A B) (hk : A.card = p*q*r) (hl : Low r A)
    (hi : Set.InjOn (red (N := N) ((p*q)^2)) ↑A)
    (w : ZMod N) (s t : ZMod r) :
    (slice r B w s).card ≡ (slice r B w t).card [MOD p*q] := by
  have : NeZero ((p*q)^2) := ⟨pow_ne_zero _ (Nat.mul_pos g.hp.pos g.hq.pos).ne'⟩
  have h_inj (z) := exact_inj he (g.cop.pow_right 2) B z
  unfold slice
  rw [← card_image_of_injOn (h_inj _),← card_image_of_injOn (h_inj (child r w t))]
  apply PeriodDiff.modEq rfl
  apply period_layers (j := 0) g rfl he hk hi hl
  intro x hx y hy hne
  rw [pow_one] at hne
  exact cross_low g.hr he (g.cop.pow_right 2) hs hx hy hne w s t

omit [NeZero h] in
theorem layer_counts (hd : r^2 ∣ N) (f : ZMod (r^1) → ZMod r) :
    (layer B r 1 f).card = ∑ i : ZMod (r^1), (slice r B i.val (f i)).card := by
  rw [card_eq_sum_card_fiberwise (f := red (r^1)) (t := univ) (by intro i _; simp)]
  apply sum_congr rfl
  intro i _
  rw [layer_fiber (j := 1) hd]
  simp only [chosen,slice,pow_one]

omit [NeZero h] in
theorem high_from_mod (g : Gap3 p q r) (he : N = (p*q)^2*r^2)
    (hs : IsSpectralPair N A B) (hk : A.card = p*q*r) (hl : Low r A)
    (hi : Set.InjOn (red (N := N) ((p*q)^2)) ↑A)
    (hm : ∀ (w : ZMod N) (s t : ZMod r),
      (slice r B w s).card ≡ (slice r B w t).card [MOD p*q]) : High r B := by
  have : NeZero ((p*q)^2) := ⟨pow_ne_zero _ (Nat.mul_pos g.hp.pos g.hq.pos).ne'⟩
  have hd : r^2 ∣ N := by rw [he]; exact dvd_mul_left ..
  by_contra hu
  have hkb := hs.2.1.symm.trans hk
  have hdiv (f : ZMod (r^1) → ZMod r) : p*q ∣ (layer B r 1 f).card := by
    apply dvd_average g.cop (fun t => (layer B r 1 (fun z => f z + t)).card)
      ((layers_card B f).trans hkb)
    intro t
    rw [layer_counts hd,layer_counts hd,← ZMod.natCast_eq_natCast_iff,Nat.cast_sum,Nat.cast_sum]
    exact sum_congr rfl fun i _ => (ZMod.natCast_eq_natCast_iff ..).mpr (hm _ _ _)
  have hex : ∃ f : ZMod (r^1) → ZMod r, layer B r 1 f = ∅ := by
    by_contra! hn
    have hsiz (f : ZMod (r^1) → ZMod r) : (layer B r 1 f).card = p*q := by
      have hh := all_equal_average (fun t => (layer B r 1 (fun z => f z + t)).card)
        ((layers_card B f).trans hkb)
        (fun t => Nat.le_of_dvd (card_pos.mpr (hn _)) (hdiv _)) 0
      simpa using hh
    apply hu
    apply (pureZero_iff hd (mem_Icc.mpr (by decide : 1 ≤ 2 ∧ 2 ≤ 2)) (order_div hd)).mpr
    have hsum (f f' : ZMod (r^1) → ZMod r) :
        ∑ _ ∈ layer B r 1 f, (1 : ℂ) = ∑ _ ∈ layer B r 1 f', (1 : ℂ) := by simp [hsiz]
    simpa using layer_cancel (j := 1) g.hr hd (fun _ => 1) (order_div hd) hsum
  obtain ⟨f,hf⟩ := hex
  obtain ⟨x,hx⟩ := hs.symm.1
  let i := red (r^1) x
  let w : ZMod N := i.val
  let t : ZMod r := (x.val / r^1 : ℕ)
  have h0 : slice r B w (f i) = ∅ := by
    have hh := layer_fiber (j := 1) (A := B) hd f i
    rw [hf,filter_empty] at hh
    simpa only [slice,w,chosen,pow_one] using hh.symm
  have hmemb : x ∈ slice r B w t := by
    have hh := layer_fiber (j := 1) (A := B) hd (fun _ => t) i
    have hx' : x ∈ fiber B (r^2) (chosen (fun _ : ZMod (r^1) => t) i) := by
      rw [← hh]
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨hx,rfl⟩,rfl⟩
    simpa only [slice,w,chosen,pow_one] using hx'
  have hpn := hm w t (f i)
  rw [h0,card_empty,Nat.modEq_zero_iff_dvd] at hpn
  have hdv := g.cop.symm.mul_dvd_of_dvd_of_dvd hpn (slice_dvd g he hs hk hl w _ t h0)
  have hb : slice r B w t = B :=
    eq_of_subset_of_card_le (filter_subset ..)
      (hkb.le.trans (Nat.le_of_dvd (card_pos.mpr ⟨x,hmemb⟩) hdv))
  have hi' := exact_inj he (g.cop.pow_right 2) B (child r w t)
  change Set.InjOn (red (N := N) ((p*q)^2)) (↑(slice r B w t) : Set (ZMod N)) at hi'
  rw [hb] at hi'
  have hh := multiplicity_obstruction g.hp g.hq g.hr g.hpq (g.hpq.trans g.hqr)
    g.hqr.ne (by decide) he hk hs (mult_one hi) (mult_one hi')
  rw [one_mul,one_mul,mul_comm (r-1)] at hh
  exact g.rbig.not_ge hh

omit [NeZero h] in
theorem high_of_low (g : Range3 p q r) (he : N = (p*q)^2*r^2)
    (hs : IsSpectralPair N A B) (hk : A.card = p*q*r) (hl : Low r A) : High r B := by
  have : NeZero ((p*q)^2) := ⟨pow_ne_zero _ (Nat.mul_pos g.hp.pos g.hq.pos).ne'⟩
  by_contra hu
  have hi := inj_of_empty g.hr he hs (empty_levels (not_both_low g.gap he hk hs hl) hu)
  have hm := layer_congr g he hs hk hl hi
  exact hu (high_from_mod g.gap he hs hk hl hi hm)

omit [NeZero h] in
theorem complementary_digits (g : Range3 p q r) (he : N = (p*q)^2*r^2)
    (hs : IsSpectralPair N A B) (hk : A.card = p*q*r) :
    (Low r A ∧ High r B) ∨ (High r A ∧ Low r B) := by
  rcases some_low g he hs hk with ha|hb
  · exact Or.inl ⟨ha,high_of_low g he hs hk ha⟩
  · exact Or.inr ⟨high_of_low g he hs.symm (hs.2.1.symm.trans hk) hb,hb⟩

end Independent
