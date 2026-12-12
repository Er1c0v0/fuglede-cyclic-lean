module
public import Fuglede.MultiResidual
public import Fuglede.Case210Lines

/-! A large column fibre cannot be constant modulo p unless B is low
at p. A p-low B in turn forces that column fibre to have short slices. -/
@[expose] public section
namespace Independent.Case210
open Finset FugledeCyclic Sizes
variable {N h p q r t c : ℕ} [NeZero N] [NeZero h] [NeZero r]
variable {A B : Finset (ZMod N)}

omit [NeZero h] [NeZero r] in
theorem small_coeff (g : Multi p q r t) (hpt : p*t < r) : p*q*t < r^2 := by
  rw [mul_comm p q,mul_assoc,pow_two]
  exact Nat.mul_lt_mul_of_lt_of_lt g.hqr hpt

theorem rows_primitive (g : Multi p q r t) (hh : h = (p*q)^2) (he : N = h*r^2)
    (hs : IsSpectralPair N A B) (hk : A.card = p*q*t*r) (ha : Low r A)
    (hpt : p*t < r) (a w : ZMod N) (hx : Many (rows h A (r := r)) (p*q*t))
    (hw : Witness A.card (fun x : fiber A r a => red h x.val) (cols h B w (0 : ZMod r))) :
    Hit (rows h A (r := r)) h := by
  apply (hit_or_fixed g.toGap3 hh hx).resolve_right
  refine not_or.mpr ⟨?_,Sizes.rows_not_fixed g hh he hs hk ha a w g.hq g.hp
      (mul_comm p q) g.hpq.ne hpt g.hqr hw⟩
  intro hf
  have hd : p ∣ p*q := dvd_mul_right ..
  have hdh : p ∣ h := hd.trans (by rw [hh,pow_two]; exact dvd_mul_right ..)
  have hdr : r ∣ N := (dvd_pow_self r (by decide : 2 ≠ 0)).trans
    (show r^2 ∣ N by rw [he]; exact dvd_mul_left ..)
  have hc := ((Nat.coprime_primes g.hp g.hq).mpr g.hpq.ne).mul_right
    ((Nat.coprime_primes g.hp g.hr).mpr g.hpr.ne)
  have hN : N = (q*r)^2*p^2 := by rw [he,hh]; ring
  have hsize : A.card = q*t*r*p := by rw [hk]; ac_rfl
  have low (x) (hx : x ∈ A) (y) (hy : y ∈ A) :=
    hf _ (in_rows hdr hx) _ (in_rows hdr hy)
  have hn : ¬ Low p A := by
    apply Sizes.no_heavy g.hp hN hc hsize (Subset.refl A)
    · rw [hsize]; simpa only [mul_one] using Nat.mul_lt_mul_of_pos_left g.hp.one_lt
        (Nat.mul_pos (Nat.mul_pos g.hq.pos g.ht) g.hr.pos)
    · intro x hx y hy; simpa only [red_red hdh] using low _ hx _ hy
  have u := g.params hh
  have hin := low_inj g.hr he u.hc hs (low_unique u he hs hk ha) a
  have hfac : h = p*(p*q^2) := by rw [hh]; ring
  have hlt : h < p*A.card := by
    rw [hk,hfac]
    exact Nat.mul_lt_mul_of_pos_left (g.big rfl g.hqr) g.hp.pos
  exact not_fixed_of_witness g.hp hfac hlt _ (fun x y h => Subtype.ext
    (hin x.property y.property h))
    (fun x y => low _ (mem_filter.mp x.property).1 _ (mem_filter.mp y.property).1) _
    ((cols_avoid g.toGap3 hh he hs w g.hp hd hn).inj g.hp hfac 0) hw

omit [NeZero h] in
theorem in_columns (hd : r^2 ∣ N) {w x : ZMod N} (hx : x ∈ fiber B r w) :
    red h x ∈ pool (cols h B w (r := r)) := by
  have hdr : r^1*r ∣ N := by rwa [← pow_succ]
  have hu := fiber_children (A := B) hdr (pow_pos (NeZero.pos r) 1) w
    (fun z => if z = x then 1 else 0)
  rw [pow_one] at hu
  by_contra hh
  have ht (i : ZMod r) : x ∉ fiber B (r*r) (child r w i) := by
    intro hn
    apply hh
    exact pool_mem.mpr ⟨i,mem_image_of_mem _ (by simpa only [slice,pow_two] using hn)⟩
  simp only [sum_ite_eq',ht,hx,↓reduceIte,sum_const_zero] at hu
  exact zero_ne_one hu

/-- In the fixed column fibre every summand has the same phase. For
a pair with different high r digits, the common sum on every low
r fibre would therefore have modulus at least the size of this one. -/
theorem fixed_fibre_le (u : Parameters h c r) (he : N = h*r^2)
    (hs : IsSpectralPair N A B) (hk : A.card = c*r)
    (w : ZMod N) (hf : FixedLow p (cols h B w (r := r)))
    {x y : ZMod N} (hx : x ∈ A) (hy : y ∈ A)
    (hxy : red (r^2) x ≠ red (r^2) y) (hl : red r x = red r y)
    (ho : addOrderOf (red h x - red h y) = p) :
    (fiber B r w).card ≤ c := by
  have hd : r^2 ∣ N := by rw [he]; exact dvd_mul_left ..
  have hdr := (dvd_pow_self r (by decide : 2 ≠ 0)).trans hd
  by_cases hem : (fiber B r w).Nonempty
  case neg => simp [not_nonempty_iff_eq_empty.mp hem]
  obtain ⟨a,ha⟩ := hem
  let f := fun z : ZMod N => charPair h (red h z) (red h x - red h y)
  have hn (z) : ‖f z‖ = 1 := by
    unfold f; rw [charPair_std,ZMod.stdAddChar_apply,Circle.norm_coe]
  have same (z) (hz : z ∈ fiber B r w) : f z = f a :=
    eq_char_of_red (dvd_of_eq ho) (hf _ (in_columns hd hz) _ (in_columns hd ha))
  let V := fun i : ZMod r => B.filter (fun z => red r z = i)
  have hle (i : ZMod r) : (fiber B r w).card ≤ (V i).card := by
    have hh : ∑ z ∈ fiber B r w, f z = ∑ z ∈ V i, f z := by
      simpa only [f,V,fiber,red_cast hdr,ZMod.natCast_zmod_val] using
        cross_same_low u.hr he u.hc hs hx hy hxy hl w (i.val : ZMod N)
    have ht := norm_sum_le (V i) f
    rw [← hh,sum_congr rfl same,sum_const,nsmul_eq_mul,norm_mul,Complex.norm_natCast,hn,mul_one] at ht
    simpa only [hn,sum_const,nsmul_eq_mul,mul_one,Nat.cast_le] using ht
  have hsum : ∑ i, (V i).card = c*r :=
    (card_eq_sum_card_fiberwise (f := red r) (t := univ) (s := B)
      (by intro i _; simp)).symm.trans (hs.2.1.symm.trans hk)
  have hle' := sum_le_sum (s := univ) (fun i _ => hle i)
  rw [hsum,sum_const,card_univ,ZMod.card,smul_eq_mul,mul_comm c r] at hle'
  exact Nat.le_of_mul_le_mul_left hle' u.hr.pos

theorem fixed_cols_low (g : Multi p q r t) (hh : h = (p*q)^2) (he : N = h*r^2)
    (hs : IsSpectralPair N A B) (hk : A.card = p*q*t*r) (hb : High r B)
    (hpt : p*t < r) (w : ZMod N) (hf : FixedLow p (cols h B w (r := r)))
    (hm : Many (cols h B w (r := r)) (p*q*t))
    (hw : Witness A.card (fun x : fiber B (r^2) w => red h x.val) (rows h A (0 : ZMod r))) :
    Low p B := by
  let u := g.params hh
  have hfac : h = p*(p*q^2) := by rw [hh]; ring
  have hlt : h < p*A.card := by
    rw [hk,hfac]
    exact Nat.mul_lt_mul_of_pos_left (g.big rfl g.hqr) g.hp.pos
  have hin := exact_inj he u.hc B w
  have hfm (x : fiber B (r^2) w) : red h x.val ∈ pool (cols h B w (r := r)) := by
    apply pool_mem.mpr
    exact ⟨0,mem_image_of_mem _ (by simpa only [slice,child_zero] using x.property)⟩
  have hna : ¬ Avoid (rows h A (r := r)) p := fun hav =>
    not_fixed_of_witness g.hp hfac hlt _ (fun x y h => Subtype.ext
      (hin x.property y.property h)) (fun x y => hf _ (hfm x) _ (hfm y)) _
      (hav.inj g.hp hfac 0) hw
  unfold Avoid at hna
  push Not at hna
  obtain ⟨i,x,hx,y,hy,ho⟩ := hna
  obtain ⟨x,hx',rfl⟩ := mem_image.mp hx
  obtain ⟨y,hy',rfl⟩ := mem_image.mp hy
  obtain ⟨hx',h1⟩ := mem_filter.mp hx'
  obtain ⟨hy',h2⟩ := mem_filter.mp hy'
  by_cases hxy : red (r^2) x = red (r^2) y
  · have hne : x ≠ y := by
      rintro rfl
      rw [sub_self,addOrderOf_zero] at ho
      exact g.hp.ne_one ho.symm
    exact pure_lift g.toGap3 hh he hs g.hp (dvd_mul_right ..) ho
      (unphase_exact g.hr he u.hc hs hx' hy' hne hxy)
  have hle := fixed_fibre_le u he hs hk w hf hx' hy' hxy (h1.trans h2.symm) ho
  rw [slice_eq g.hr he u.hc hb w 0] at hle
  have hl := (hm.2 0).trans ((card_le_card (filter_subset ..)).trans card_image_le)
  exact ((small_coeff g hpt).not_ge (by
    rw [pow_two]; exact (Nat.mul_le_mul_left r hl).trans hle)).elim

end Independent.Case210
