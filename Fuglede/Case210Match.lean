module
public import Fuglede.MultiResidual
public import Fuglede.Case210Fixed

/-! Both sides of an exceptional rectangle can serve as the
side carrying q-lines. -/
@[expose] public section
namespace Independent.Case210
open Finset FugledeCyclic Sizes Matrix
open scoped MatrixOrder ComplexOrder
variable {N h p q r t c : ℕ} [NeZero N] [NeZero h] [NeZero r]
variable {A B : Finset (ZMod N)}

theorem exceptional_rows (u : Parameters h c r) (he : N = h*r^2)
    (hs : IsSpectralPair N A B) (hk : A.card = c*r) (ha : Low r A)
    (a w : ZMod N) (hm : ¬ ∀ s t : ZMod r, compress h A B a w s = compress h A B a w t) :
    Exceptional (c*r) (rows h A (r := r)) (cols h B w) := by
  let X := rows h A (r := r)
  let U := fiber A r a
  let D := fun z : ZMod r => compress h A B a w z
  let f := fun x : U => red h x.val
  let i := red r a
  have hbl := low_unique u he hs hk ha
  have h1 := (cross_families u.hr he u.hc hs hbl w).1
  have hd : r ∣ N := (dvd_pow_self r (by decide : 2 ≠ 0)).trans
    (show r^2 ∣ N by rw [he]; exact dvd_mul_left ..)
  have hin := low_inj u.hr he u.hc hs hbl a
  have hfi : Function.Injective f := fun x y h => Subtype.ext (hin x.property y.property h)
  have heq : X i = U.image (red h) := by
    simp only [X,rows,i,U,fiber,red_cast hd,ZMod.natCast_zmod_val]
  have hmem (x : U) : f x ∈ X i := heq.symm ▸ mem_image_of_mem _ x.property
  have hsur (z) (hz : z ∈ X i) : ∃ x, f x = z := by
    rw [heq] at hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    exact ⟨⟨x,hx⟩,rfl⟩
  have hD : Defect (c*r) D := by
    rw [← hk]
    exact ⟨compress_le u.hr he u.hc hs a w,compress_difference u.hr he u.hc hs a w⟩
  exact ⟨i,exclusive_kernel h1 hfi hmem hsur (compress_entry he u.hc A B a w) hD hm⟩

theorem exceptional_cols (u : Parameters h c r) (he : N = h*r^2)
    (hs : IsSpectralPair N A B) (hk : A.card = c*r) (ha : Low r A)
    (a w : ZMod N) {E : Matrix (fiber A r a) (fiber A r a) ℂ} (hne : E ≠ 0)
    (heig : rectangle (fiber A r a) B r 2 h 2 w * E = (A.card : ℂ) • E) :
    Exceptional (c*r) (cols h B w (r := r)) (rows h A) := by
  let Y := cols h B w (r := r)
  let V := fiber B (r^2) w
  let D := fun z : ZMod r => dualBlock h A B w z
  let f := fun x : V => red h x.val
  have hbl := low_unique u he hs hk ha
  have h2 := (cross_families u.hr he u.hc hs hbl w).2
  have hin := exact_inj he u.hc B w
  have hfi : Function.Injective f := fun x y h => Subtype.ext (hin x.property y.property h)
  have heq : Y 0 = V.image (red h) := by simp only [Y,V,cols,slice,child_zero]
  have hmem (x : V) : f x ∈ Y 0 := heq.symm ▸ mem_image_of_mem _ x.property
  have hsur (z) (hz : z ∈ Y 0) : ∃ x, f x = z := by
    rw [heq] at hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    exact ⟨⟨x,hx⟩,rfl⟩
  have hD : Defect (c*r) D := by
    rw [← hk,hs.2.1]
    exact ⟨(dual_total u.hr he u.hc hs w).le,dual_relation u.hr he u.hc hs w⟩
  have he' (z : ZMod r) (x y : V) : D z x y = coeff (rows h A z) (f x - f y) := by
    unfold D
    rw [dual_atom u.hr he u.hc hs hbl,Matrix.sum_apply]
    rfl
  exact ⟨0,exclusive_kernel h2 hfi hmem hsur he' hD
    (dual_not_equal u.hr he u.hc hs a w hne heig)⟩

theorem fixed_eliminate (g : Multi p q r t) (hp : 2 < p) (hh : h = (p*q)^2)
    (he : N = h*r^2) (hs : IsSpectralPair N A B) (hk : A.card = p*q*t*r)
    (hb : High r B) (hpt : p*t < r) (w : ZMod N)
    (hy : Many (cols h B w (r := r)) (p*q*t))
    (hc : CrossEq (rows h A (r := r)) (cols h B w))
    (hX : Hit (rows h A (r := r)) h)
    (hq : Avoid (rows h A (r := r)) q ∨ Avoid (cols h B w (r := r)) q)
    (hf : FixedLow p (cols h B w (r := r)))
    (hw : Witness A.card (fun x : fiber B (r^2) w => red h x.val) (rows h A (0 : ZMod r)))
    (hE : Exceptional (p*q*t*r) (cols h B w (r := r)) (rows h A)) : False := by
  have hbl := fixed_cols_low g hh he hs hk hb hpt w hf hy hw
  have hcop := ((Nat.coprime_primes g.hp g.hq).mpr g.hpq.ne).mul_right
    ((Nat.coprime_primes g.hp g.hr).mpr g.hpr.ne)
  have hn : N = (q*r)^2*p^2 := by rw [he,hh]; ring
  have ha' : ¬Low p A := by
    intro ha
    exact no_double g.hp hn (hcop.pow_right _) (show A.card = q*t*r*p by rw [hk]; ac_rfl)
      (Nat.mul_pos (Nat.mul_pos g.hq.pos g.ht) g.hr.pos)
      ((g.factor rfl g.hp g.hq g.hpq.ne).mul_right
        ((Nat.coprime_primes g.hp g.hr).mpr g.hpr.ne)) hs ha hbl
  have hp' := cols_avoid (r := r) g.toGap3 hh he hs w g.hp (dvd_mul_right ..) ha'
  have u := g.params hh
  have hcard (i : ZMod r) : (fiber B r w).card = r*(cols h B w i).card := by
    unfold cols slice
    rw [card_image_of_injOn (exact_inj he u.hc B _)]
    exact slice_eq g.hr he u.hc hb w i
  have hsmall : (cols h B w (0 : ZMod r)).card ≤ q*t := by
    by_contra! hbig
    have hsize : B.card = q*t*r*p := by rw [← hs.2.1,hk]; ac_rfl
    apply Sizes.no_heavy g.hp hn hcop hsize (show fiber B r w ⊆ B from filter_subset ..) _ _ hbl
    · rw [hcard 0,mul_comm r]
      exact Nat.mul_lt_mul_of_pos_right hbig g.hr.pos
    · have hd : r^2 ∣ N := by rw [he]; exact dvd_mul_left ..
      have hdh : p ∣ h := by rw [hh,pow_two]; exact dvd_mul_of_dvd_left (dvd_mul_right ..) _
      intro x hx y hy
      simpa only [red_red hdh] using hf _ (in_columns hd hx) _ (in_columns hd hy)
  exact short_eliminate g hp hh hpt hy hc hX hq hp' hsmall hE
    (fun i => Nat.eq_of_mul_eq_mul_left g.hr.pos ((hcard i).symm.trans (hcard 0)))

theorem match_of_low_high (g : Multi p q r t) (hp : 2 < p) (hh : h = (p*q)^2)
    (he : N = h*r^2) (hs : IsSpectralPair N A B) (hk : A.card = p*q*t*r)
    (ha : Low r A) (hb : High r B) (hpt : p*t < r) (hbig : p^2*q < r^2)
    (a w : ZMod N) :
    ∀ s t : ZMod r, compress h A B a w s = compress h A B a w t := by
  by_contra hm
  let u := g.params hh
  obtain ⟨hx,hy,hwit⟩ := Sizes.reciprocal u he hs hk ha hb a w hm
  obtain ⟨hc,hd⟩ := cross_families g.hr he u.hc hs (low_unique u he hs hk ha) w
  obtain ⟨E,hE,heig,_⟩ := hwit 0
  have hwX : Witness A.card (fun x : fiber A r a => red h x.val) (cols h B w (0 : ZMod r)) := by
    refine ⟨E,hE,?_⟩
    rw [compress_sum he u.hc] at heig
    exact heig
  unfold compress at heig
  rw [child_zero] at heig
  have hwY := Sizes.dual_witness u he hs hk ha a w hE heig
  have hX := rows_primitive g hh he hs hk ha hpt a w hx hwX
  have hq := Sizes.avoid_pair g.toGap3 u hh he hs hk ha w g.hq g.hp (mul_comm p q)
    g.hpq.ne g.hqr (by rw [mul_comm p q,mul_assoc]) (g.factor (mul_comm p q) g.hq g.hp g.hpq.ne') hpt
  have hE' := exceptional_cols u he hs hk ha a w hE heig
  have hnYq := Sizes.cols_not_fixed g hh he hs hk ha hb w g.hq g.hp (mul_comm p q)
    g.hpq.ne hpt g.hqr hy hwY
  rcases hit_or_fixed g.toGap3 hh hy with hY|hfix|hfix
  · rcases hq with hq|hq
    · exact hit_eliminate g hp hh hpt hbig hx hy hc hd hX hY hq hE'
    · exact hit_eliminate g hp hh hpt hbig hy hx hd hc hY hX hq
        (exceptional_rows u he hs hk ha a w hm)
  · exact fixed_eliminate g hp hh he hs hk hb hpt w hy hc hX hq hfix hwY hE'
  · exact hnYq hfix

end Independent.Case210
