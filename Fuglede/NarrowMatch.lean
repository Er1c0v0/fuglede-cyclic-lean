module
public import Fuglede.FixedPeriod

/-! Rigidity of the largest digit rectangle throughout the cofactor range. -/
@[expose] public section
namespace Independent.Sizes
open Finset FugledeCyclic OddReduction Matrix
open scoped MatrixOrder ComplexOrder

variable {N h p q r t c : ℕ} [NeZero N] [NeZero h] [NeZero r]
variable {A B : Finset (ZMod N)}

theorem axis_row (g : Axes p q r t) (hh : h = (p*q)^2)
    (he : N = h*r^2) (hs : IsSpectralPair N A B) (hk : A.card = p*q*t*r)
    (hl : Low r A) (a w : ZMod N)
    (hm : ¬∀ s t : ZMod r, compress h A B a w s = compress h A B a w t) :
    ¬FixedLow p (rows h A (r := r)) := by
  intro hf
  let u := g.params hh
  have hd : p^2 ∣ h := by rw [hh,mul_pow]; exact dvd_mul_right ..
  have hdp := (dvd_pow_self p (by decide : 2 ≠ 0)).trans hd
  have hdr : r ∣ N := (dvd_pow_self r (by decide : 2 ≠ 0)).trans
    (show r^2 ∣ N by rw [he]; exact dvd_mul_left ..)
  have hc := g.cop.mul_right ((Nat.coprime_primes g.hp g.hr).mpr g.hpr.ne)
  have hN : N = (q*r)^2*p^2 := by rw [he,hh]; ring
  have hsize : A.card = q*t*r*p := by rw [hk]; ac_rfl
  have hn : ¬ Low p A := by
    apply no_heavy g.hp hN hc hsize (Subset.refl A)
    · rw [hsize]
      simpa only [mul_one] using Nat.mul_lt_mul_of_pos_left g.hp.one_lt
        (Nat.mul_pos (Nat.mul_pos g.hq.pos g.positive) g.hr.pos)
    · intro x hx y hy
      simpa only [red_red hdp] using hf _ (in_rows hdr hx) _ (in_rows hdr hy)
  exact hm (match_fixed u he hs (low_unique u he hs hk hl) g.hp
    (show h = p*(p*q^2) by rw [hh]; ring) (by rw [hk]; exact g.big hh)
    hf a w (cols_avoid_general u he hs w g.hp hd hn))

theorem axis_column (g : Axes p q r t) (hh : h = (p*q)^2)
    (he : N = h*r^2) (hk : A.card = p*q*t*r)
    (w : ZMod N) (hf : FixedLow p (cols h B w (r := r)))
    (hw : Witness A.card (fun x : fiber B (r^2) w => red h x.val) (rows h A (0 : ZMod r))) :
    ¬Avoid (rows h A (r := r)) p := by
  intro ha
  have hd : r^2 ∣ N := by rw [he]; exact dvd_mul_left ..
  have hfac : h = p*(p*q^2) := by rw [hh]; ring
  have hin := exact_inj he (g.params hh).hc B w
  have hfm (x : fiber B (r^2) w) : red h x.val ∈ pool (cols h B w (r := r)) := by
    apply pool_mem.mpr
    exact ⟨0,mem_image_of_mem _ (by simpa only [slice,child_zero] using x.property)⟩
  exact not_fixed_of_witness g.hp hfac (by rw [hk]; exact g.big hh) _
    (fun x y h => Subtype.ext (hin x.property y.property h))
    (fun x y => hf _ (hfm x) _ (hfm y)) _ (ha.inj g.hp hfac 0) hw

theorem fixed_small (g : Axes p q r t) (hh : h = (p*q)^2)
    (he : N = h*r^2) (hs : IsSpectralPair N A B) (hk : A.card = p*q*t*r)
    (hu : High r B) (w : ZMod N) (hp : ¬Avoid (rows h A (r := r)) p)
    (hf : FixedLow p (cols h B w (r := r))) (i : ZMod r) : (cols h B w i).card ≤ q*t := by
  let u := g.params hh
  have hd : r^2 ∣ N := by rw [he]; exact dvd_mul_left ..
  have hp2 : p^2 ∣ h := by rw [hh,mul_pow]; exact dvd_mul_right ..
  have hdp := (dvd_pow_self p (by decide : 2 ≠ 0)).trans hp2
  unfold cols slice
  rw [card_image_of_injOn (exact_inj he u.hc B _)]
  apply Nat.le_of_mul_le_mul_left _ g.hr.pos
  rw [←slice_eq g.hr he u.hc hu w i,mul_comm r]
  by_cases hpb : Low p B
  · have hN : N = (q*r)^2*p^2 := by rw [he,hh]; ring
    have hc := g.cop.mul_right ((Nat.coprime_primes g.hp g.hr).mpr g.hpr.ne)
    have hsize : B.card = q*t*r*p := by rw [←hs.2.1,hk]; ac_rfl
    by_contra! h
    apply no_heavy g.hp hN hc hsize (filter_subset ..) h _ hpb
    intro x hx y hy
    simpa only [red_red hdp] using hf _ (Case210.in_columns hd hx) _ (Case210.in_columns hd hy)
  obtain ⟨⟨x,hx,y,hy,hxy,hlo,ho⟩,_⟩ := split_pure u he hs g.hp hp2 hpb hp
  apply (Case210.fixed_fibre_le u he hs hk w hf hx hy hxy hlo ho).trans
  rw [mul_assoc p q t,mul_comm p]
  exact Nat.mul_le_mul_left _ g.hpr.le

theorem matching_primitive (g : Axes p q r t) (hh : h = (p*q)^2)
    (he : N = h*r^2) (hs : IsSpectralPair N A B) (hk : A.card = p*q*t*r)
    (hl : Low r A) (w : ZMod N)
    (ha : Avoid (rows h A (r := r)) q)
    (hx : Many (rows h A (r := r)) c)
    (hfx : Hit (rows h A (r := r)) h) (hfy : Hit (cols h B w (r := r)) h)
    (hex : Case210.Exceptional (p*q*t*r) (rows h A (r := r)) (cols h B w)) : False := by
  let u := g.params hh
  have hsp : h = p*(p*q^2) := by rw [hh]; ring
  have hsq : h = q*(p^2*q) := by rw [hh]; ring
  obtain ⟨h1,h2⟩ := cross_families g.hr he u.hc hs (low_unique u he hs hk hl) w
  have hX := whole_from_cube g.hp g.hq g.hq2 hh hsp hsq h2 hfy ha
  have hY (i j : ZMod r) : Whole (p^2*q) (cols h B w i \ cols h B w j) := by
    by_cases hp : Low p A
    case neg =>
      have hv := cols_avoid_general u he hs w g.hp
        (by rw [hh,mul_pow]; exact dvd_mul_right ..) hp
      exact whole_from_cube g.hq g.hp g.hp2 (hh.trans (by rw [mul_comm]))
        hsq hsp h1 hfx hv i j
    have hc := shared_pair g hh he hs hk hl hp ha hx hX
    intro x hxi y hy
    apply PeriodDiff.sdiff_dvd (show p^2*q ∣ h by rw [hsq]; exact dvd_mul_left ..) _ hxi hy
    intro z hz
    exact hit_coeff h1 (full_cross g hh hfx hc (period_exclusive g.hr hX) hz) rfl i j
  exact small_lines g hh ha hY (Or.inr ⟨hX,cell_obstruction g hh he hs hk hl w ha hx hX hY⟩) hex

theorem all_match (g : Axes p q r t) (hh : h = (p*q)^2)
    (he : N = h*r^2) (hs : IsSpectralPair N A B) (hk : A.card = p*q*t*r)
    (hl : Low r A) (hu : High r B) (ha : Avoid (rows h A (r := r)) q) : Matched h r A B := by
  let u := g.params hh
  have hks : A.card = q*p*t*r := by rw [mul_comm q p]; exact hk
  have hhs : h = (q*p)^2 := by rw [mul_comm q p]; exact hh
  intro a w
  by_contra hm
  obtain ⟨hx,hy,hw⟩ := reciprocal u he hs hk hl hu a w hm
  have hex := Case210.exceptional_rows u he hs hk hl a w hm
  have hfx := (g.dichotomy hh hx).resolve_right (not_or.mpr
    ⟨axis_row g hh he hs hk hl a w hm,axis_row g.swap hhs he hs hks hl a w hm⟩)
  obtain ⟨E,hE,heig,_⟩ := hw 0
  unfold compress at heig
  rw [child_zero] at heig
  have hwY := dual_witness u he hs hk hl a w hE heig
  rcases g.dichotomy hh hy with hfy|hf|hf
  · exact matching_primitive g hh he hs hk hl w ha hx hfx hfy hex
  · have hp := axis_column g hh he hk w hf hwY
    have hY := avoid_of_fixed g hh he hs hk hl hu w ha hp hfx hf hy
    exact small_lines g hh ha hY (Or.inl (fixed_small g hh he hs hk hu w hp hf)) hex
  · exact axis_column g.swap hhs he hks w hf hwY ha

end Independent.Sizes
