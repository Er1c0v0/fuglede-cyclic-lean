module
public import Fuglede.MultiResidual
public import Fuglede.Case210Heavy

@[expose] public section
namespace Independent.Case210
open Finset FugledeCyclic Matrix Sizes
open scoped MatrixOrder ComplexOrder

variable {N p q a b r t h c : ℕ} [NeZero h] [NeZero r] [NeZero N]
variable {U : Finset (ZMod h)} {F G : ZMod r → Finset (ZMod h)}
variable {A B : Finset (ZMod N)}

theorem short_lines (g : Axes p q r t) (hh : h = (p*q)^2) (ha : Avoid F q)
    (hu : Whole (p^2*q) U) (hsize : U.card ≤ q*t)
    (hD : Defect (p*q*t*r) (fun s => kernel U (F s))) (i j : ZMod r) :
    kernel U (F i) = kernel U (F j) := by
  have : NeZero q := ⟨g.hq.ne_zero⟩
  have he : h = q*(p^2*q) := by rw [hh]; ring
  have hd : q ∣ h := ⟨_,he⟩
  have hsum (z) :
      (∑ l : ZMod q, kernel U (sectionAt q (F z) (l.val : ZMod h))) = kernel U (F z) := by
    simp only [kernel,sectionAt,red_cast hd,ZMod.natCast_zmod_val]
    exact sum_fiberwise _ (red q) _
  rw [← hsum i,← hsum j]
  apply sum_congr rfl
  intro l _
  let a := (l.val : ZMod h)
  let V := fun s => sectionAt q (F s) a
  let D := fun s => kernel U (V s)
  let m := p*q*t*r
  have hτ : 2 < Fintype.card (ZMod r) := by rw [ZMod.card]; exact g.hp.two_le.trans_lt g.hpr
  have hpos : ∀ s, (D s).PosSemidef := fun _ => kernel_pos _ _
  have hs : (∑ s, D s) ≤ (m : ℂ) • 1 := by
    apply le_trans _ hD.1
    apply sum_le_sum
    intro s _
    exact sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun z _ _ => (atom_psd _ z).nonneg)
  have hz (b d) : (m : ℂ) • D b - D b * D b = (m : ℂ) • D d - D d * D d :=
    line_defect he hu a _ (hD.2 b d)
  apply local_matrix hτ D m hpos hs _ hz i j
  intro b Z hZ
  by_contra hne'
  have hl := support_bound (fun x : U => x.val) (V b) m Z hne' hZ
  rw [Fintype.card_coe,mul_comm] at hl
  have hlt : q*t*p^2 < m := by
    rw [show q*t*p^2 = p*q*t*p by ring]
    exact Nat.mul_lt_mul_of_pos_left g.hpr (Nat.mul_pos (Nat.mul_pos g.hp.pos g.hq.pos) g.ht)
  exact hlt.not_ge (hl.trans (Nat.mul_le_mul hsize (avoid_section g hh ha b _)))

omit [NeZero h] in
theorem in_cols_pool (hd : r^2 ∣ N) {w x : ZMod N} (hx : x ∈ fiber B r w) :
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
theorem fixed_upper (u : Parameters h c r) (he : N = h*r^2)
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
    eq_char_of_red (dvd_of_eq ho) (hf _ (in_cols_pool hd hz) _ (in_cols_pool hd ha))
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

/-- Fixing the column family modulo a forces it to be short. If B is
not low at a, there is also a lower bound on the size of every row
layer, and a good direction b. -/
theorem fixed_bounds (g : Multi p q r t) (hh : h = (p*q)^2) (he : N = h*r^2)
    (hs : IsSpectralPair N A B) (hk : A.card = p*q*t*r) (hb : High r B)
    (ha : Low r A) (ht : t < p) (v : Axes a b r t) (hab : p*q = a*b)
    (w : ZMod N) (hf : FixedLow a (cols h B w (r := r)))
    (hm : Many (cols h B w (r := r)) (p*q*t))
    (hw : Witness A.card (fun x : fiber B (r^2) w => red h x.val) (rows h A (0 : ZMod r))) :
    (exclusive (cols h B w) (0 : ZMod r)).card ≤ b*t ∧
    (Avoid (cols h B w (r := r)) a ∨
      (Good h r b A B ∧ ∀ i : ZMod r, r^2 ≤ (rows h A i).card)) := by
  let u := g.params hh
  have hfac : h = a*(a*b^2) := by rw [hh,hab]; ring
  have hlt : h < a*A.card := by
    rw [hk,hfac]
    exact Nat.mul_lt_mul_of_pos_left (g.big hab v.hqr) v.hp.pos
  have hin := exact_inj he u.hc B w
  have hfm (x : fiber B (r^2) w) : red h x.val ∈ pool (cols h B w (r := r)) := by
    apply pool_mem.mpr
    exact ⟨0,mem_image_of_mem _ (by simpa only [slice,child_zero] using x.property)⟩
  have hna : ¬ Avoid (rows h A (r := r)) a := fun hav =>
    not_fixed_of_witness v.hp hfac hlt _ (fun x y h => Subtype.ext
      (hin x.property y.property h)) (fun x y => hf _ (hfm x) _ (hfm y)) _
      (hav.inj v.hp hfac 0) hw
  have hcard : (fiber B r w).card = r*(cols h B w (0 : ZMod r)).card := by
    unfold cols slice
    rw [card_image_of_injOn (exact_inj he u.hc B _)]
    exact slice_eq g.hr he u.hc hb w 0
  have hsm (hle : (fiber B r w).card ≤ b*t*r) :
      (exclusive (cols h B w) (0 : ZMod r)).card ≤ b*t := by
    rw [hcard,mul_comm (b*t)] at hle
    exact (card_le_card (filter_subset ..)).trans (Nat.le_of_mul_le_mul_left hle g.hr.pos)
  have hab' := hab.trans (mul_comm ..)
  have v' : Axes b a r t := ⟨v.hq,v.hp,g.hr,v.hpq.symm,v.hqr,v.hpr,g.ht⟩
  by_cases hbl : Low a B
  · have hal := low_exclusion g hh he hs.symm (hs.2.1.symm.trans hk) v' hab' hbl
    have had : a ∣ p*q := by rw [hab]; exact dvd_mul_right ..
    refine ⟨hsm ?_,Or.inl (cols_avoid g.toGap3 hh he hs w v.hp had hal)⟩
    by_contra! hbig
    have hsize : B.card = b*t*r*a := by rw [← hs.2.1,hk,hab]; ac_rfl
    have hc := ((Nat.coprime_primes v.hp v.hq).mpr v.hpq).mul_right
      ((Nat.coprime_primes v.hp g.hr).mpr v.hpr.ne)
    apply Sizes.no_heavy v.hp (show N = (b*r)^2*a^2 by rw [he,hh,hab]; ring)
      hc hsize (show fiber B r w ⊆ B from filter_subset ..) hbig _ hbl
    have hd : r^2 ∣ N := by rw [he]; exact dvd_mul_left ..
    have hdh : a ∣ h := by rw [hh,pow_two]; exact dvd_mul_of_dvd_left had _
    intro x hx y hy
    simpa only [red_red hdh] using hf _ (in_cols_pool hd hx) _ (in_cols_pool hd hy)
  have hbad : ¬Good h r a A B := by
    intro hgood
    apply hna
    intro i x hx y hy ho
    exact hbl (hgood i x hx y hy 1 (by decide) (ho.trans (pow_one _).symm))
  have hgood : Good h r b A B := by
    by_contra hn
    have h1 := bad_axis u he hs hk v.hp
      (show a^2 ∣ N by rw [he,hh,hab,mul_pow]; exact dvd_mul_of_dvd_left (dvd_mul_right ..) _)
      (by rw [hab]; exact dvd_mul_of_dvd_left (dvd_mul_right ..) _) hbad
    have h2 := bad_axis u he hs hk v.hq
      (show b^2 ∣ N by rw [he,hh,hab,mul_pow]; exact dvd_mul_of_dvd_left (dvd_mul_left ..) _)
      (by rw [hab]; exact dvd_mul_of_dvd_left (dvd_mul_left ..) _) hn
    have hdiv (z) : p*q ∣ (fiber B r z).card := by
      rw [hab]
      exact ((Nat.coprime_primes v.hp v.hq).mpr v.hpq).mul_dvd_of_dvd_of_dvd (h1 z).2 (h2 z).2
    exact not_both_div g hh he (ht.trans g.hpr) (hs.2.1.symm.trans hk) hb
      (fun z => (h1 z).1) (fun z => (dvd_mul_right ..).trans (hdiv z))
      (fun z => (dvd_mul_left ..).trans (hdiv z))
  unfold Avoid at hna
  push Not at hna
  obtain ⟨i,x,hx,y,hy,ho⟩ := hna
  obtain ⟨x,hx',rfl⟩ := mem_image.mp hx
  obtain ⟨y,hy',rfl⟩ := mem_image.mp hy
  obtain ⟨hx',h1⟩ := mem_filter.mp hx'
  obtain ⟨hy',h2⟩ := mem_filter.mp hy'
  have hxy : red (r^2) x ≠ red (r^2) y := by
    intro hxy
    have hne : x ≠ y := by
      rintro rfl
      rw [sub_self,addOrderOf_zero] at ho
      exact v.hp.ne_one ho.symm
    exact hbl (pure_lift g.toGap3 hh he hs v.hp (by rw [hab]; exact dvd_mul_right ..) ho
      (unphase_exact g.hr he u.hc hs hx' hy' hne hxy))
  have hle := fixed_upper u he hs hk w hf hx' hy' hxy (h1.trans h2.symm) ho
  refine ⟨hsm (hle.trans ?_), Or.inr ⟨hgood,?_⟩⟩
  · rw [hab,show a*b*t = b*t*a by ac_rfl]
    exact Nat.mul_le_mul_left _ v.hpr.le
  intro j
  unfold rows
  rw [card_image_of_injOn (low_inj g.hr he u.hc hs (low_unique u he hs hk ha) _),
    size_low g.hr he u.hc hk ha]
  rw [hcard] at hle
  rw [pow_two]
  exact (Nat.mul_le_mul_left _ ((hm.2 0).trans (card_le_card (filter_subset ..)))).trans hle

end Independent.Case210
