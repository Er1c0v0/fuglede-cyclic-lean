module
public import Fuglede.MultiHigh

@[expose] public section
namespace Independent.Sizes
open Matrix Finset FugledeCyclic
open scoped MatrixOrder ComplexOrder
variable {N h p q r t c d L K : ℕ} [NeZero N] [NeZero h] [NeZero r] {A B : Finset (ZMod N)}

theorem dual_witness (g : Parameters h c r) (he : N = h*r^2)
    (hs : IsSpectralPair N A B) (hk : A.card = c*r) (ha : Low r A)
    (a b : ZMod N)
    {E : Matrix (fiber A r a) (fiber A r a) ℂ} (hne : E ≠ 0)
    (heig : rectangle (fiber A r a) B r 2 h 2 b * E = (A.card : ℂ) • E) :
    Witness A.card (fun z : fiber B (r^2) b => red h z.val) (rows h A (0 : ZMod r)) := by
  have hc : r.Coprime h := g.hc
  have hl := low_unique g he hs hk ha
  have hin := low_inj g.hr he hc hs hl
  let V := fiber B (r^2) b
  let D := fun t : ZMod r => dualBlock h A B b t
  have hz := dual_relation g.hr he hc hs b
  have hle := (dual_total g.hr he hc hs b).le
  have hp (t) : (D t).PosSemidef := by
    unfold D
    rw [dual_atom g.hr he hc hs hl]
    exact Matrix.nonneg_iff_posSemidef.mp (sum_nonneg fun z _ => (atom_psd _ z).nonneg)
  have ht (t) : (D t).trace = (↑(V.card * (c)) : ℂ) := by
    unfold D
    rw [dual_atom g.hr he hc hs hl]
    have hcard : (rows h A t).card = c := by
      unfold rows
      rw [card_image_of_injOn (hin _),size_low g.hr he hc hk ha]
    simp [Matrix.trace,Matrix.sum_apply,atomGram,V,hcard]
  have hne' := dual_not_equal g.hr he hc hs a b hne heig
  obtain ⟨W,hW,hhW,_⟩ := top_witness (by rw [ZMod.card]; exact g.hr2)
    D B.card hp hle hz (fun i j => (ht i).trans (ht j).symm) hne' 0
  refine ⟨W,hW,?_⟩
  rw [← dual_atom g.hr he hc hs hl,hs.2.1]
  exact hhW

omit [NeZero h] [NeZero r] in
theorem no_heavy (hL : L.Prime) (hN : N = (K*r)^2*L^2) (hc : L.Coprime (K*r))
    (hk : A.card = d*r*L) {S : Finset (ZMod N)} (hS : S ⊆ A)
    (hbig : d*r < S.card) (hfix : ∀ x ∈ S, ∀ y ∈ S, red L x = red L y) :
    ¬Low L A := by
  intro hl
  obtain ⟨x,hx⟩ := card_pos.mp ((Nat.zero_le _).trans_lt hbig)
  have hh : S ⊆ fiber A L x := fun z hz => mem_filter.mpr ⟨hS hz,hfix z hz x hx⟩
  exact hbig.not_ge ((card_le_card hh).trans_eq (low_card hL hN (hc.pow_right 2) hk hl x))

theorem rows_not_fixed (g : Multi p q r t) (hh : h = (p*q)^2) (he : N = h*r^2)
    (hs : IsSpectralPair N A B) (hk : A.card = p*q*t*r) (ha : Low r A)
    (a w : ZMod N) (hL : L.Prime) (hK : K.Prime) (hkL : p*q = L*K)
    (hKL : K ≠ L) (hKr : K*t < r) (hLr : L < r)
    (hw : Witness A.card (fun x : fiber A r a => red h x.val) (cols h B w (0 : ZMod r))) :
    ¬FixedLow L (rows h A (r := r)) := by
  intro hf
  have hd : L ∣ p*q := by rw [hkL]; exact dvd_mul_right ..
  have hdh : L ∣ h := hd.trans (by rw [hh,pow_two]; exact dvd_mul_right ..)
  have hdr : r ∣ N := (dvd_pow_self r (by decide : 2 ≠ 0)).trans
    (show r^2 ∣ N by rw [he]; exact dvd_mul_left ..)
  have hc := ((Nat.coprime_primes hL hK).mpr hKL.symm).mul_right
    ((Nat.coprime_primes hL g.hr).mpr hLr.ne)
  have hN : N = (K*r)^2*L^2 := by rw [he,hh,hkL]; ring
  have hsize : A.card = K*t*r*L := by rw [hk,hkL]; ac_rfl
  have low (x) (hx : x ∈ A) (y) (hy : y ∈ A) :=
    hf _ (in_rows hdr hx) _ (in_rows hdr hy)
  have hn : ¬ Low L A := by
    apply no_heavy hL hN hc hsize (Subset.refl A)
    · rw [hsize]; simpa only [mul_one] using Nat.mul_lt_mul_of_pos_left hL.one_lt (Nat.mul_pos (Nat.mul_pos hK.pos g.ht) g.hr.pos)
    · intro x hx y hy; simpa only [red_red hdh] using low _ hx _ hy
  have hcho : r.Coprime h := (g.params hh).hc
  have hin := low_inj g.hr he hcho hs (low_unique (g.params hh) he hs hk ha) a
  have hfac : h = L*(K*(p*q)) := by rw [hh,hkL]; ring
  have hlt : h < L*A.card := by
    rw [hk,show h = L*(L*K^2) by rw [hh,hkL]; ring]
    exact Nat.mul_lt_mul_of_pos_left (g.big hkL ((Nat.le_mul_of_pos_right K g.ht).trans_lt hKr)) hL.pos
  exact not_fixed_of_witness hL hfac hlt _ (fun x y h => Subtype.ext
    (hin x.property y.property h))
    (fun x y => low _ (mem_filter.mp x.property).1 _ (mem_filter.mp y.property).1) _
    ((cols_avoid g.toGap3 hh he hs w hL hd hn).inj hL hfac 0) hw

theorem cols_not_fixed (g : Multi p q r t) (hh : h = (p*q)^2) (he : N = h*r^2)
    (hs : IsSpectralPair N A B) (hk : A.card = p*q*t*r) (ha : Low r A) (hb : High r B)
    (w : ZMod N) (hL : L.Prime) (hK : K.Prime) (hkL : p*q = L*K)
    (hKL : K ≠ L) (hKr : K*t < r) (hLr : L < r)
    (hm : Many (cols h B w (r := r)) (p*q*t))
    (hw : Witness A.card (fun x : fiber B (r^2) w => red h x.val) (rows h A (0 : ZMod r))) :
    ¬FixedLow L (cols h B w (r := r)) := by
  intro hf
  have hd : L ∣ p*q := by rw [hkL]; exact dvd_mul_right ..
  have hdh : L ∣ h := hd.trans (by rw [hh,pow_two]; exact dvd_mul_right ..)
  have hdr : r^1*r ∣ N := by rw [← pow_succ,he]; exact dvd_mul_left ..
  have hc := ((Nat.coprime_primes hL hK).mpr hKL.symm).mul_right
    ((Nat.coprime_primes hL g.hr).mpr hLr.ne)
  have hN : N = (K*r)^2*L^2 := by rw [he,hh,hkL]; ring
  have hsize : B.card = K*t*r*L := by rw [← hs.2.1,hk,hkL]; ac_rfl
  have hcho : r.Coprime h := (g.params hh).hc
  have hin := exact_inj he hcho B w
  have him (x) (hx : x ∈ fiber B r w) : red h x ∈ pool (cols h B w (r := r)) := by
    have hu := fiber_children (A := B) hdr (pow_pos g.hr.pos 1) w
      (fun z => if z = x then 1 else 0)
    rw [pow_one] at hu
    by_contra hh'
    have ht (i : ZMod r) : x ∉ fiber B (r*r) (child r w i) := by
      intro hh''
      apply hh'
      apply pool_mem.mpr
      refine ⟨i,mem_image_of_mem _ ?_⟩
      simpa only [slice,pow_two] using hh''
    simp only [sum_ite_eq',ht,hx,↓reduceIte,sum_const_zero] at hu
    exact zero_ne_one hu
  have hn : ¬ Low L B := by
    apply no_heavy hL hN hc hsize (show fiber B r w ⊆ B from filter_subset ..)
    · rw [slice_eq g.hr he hcho hb w 0,mul_comm r]
      have hl := (hm.2 0).trans ((card_le_card (filter_subset ..)).trans card_image_le)
      exact Nat.mul_lt_mul_of_pos_right (hKr.trans_le hl) g.hr.pos
    · intro x hx y hy; simpa only [red_red hdh] using hf _ (him x hx) _ (him y hy)
  have hfac : h = L*(K*(p*q)) := by rw [hh,hkL]; ring
  have hlt : h < L*A.card := by
    rw [hk,show h = L*(L*K^2) by rw [hh,hkL]; ring]
    exact Nat.mul_lt_mul_of_pos_left (g.big hkL ((Nat.le_mul_of_pos_right K g.ht).trans_lt hKr)) hL.pos
  have hlt' : p*q*t < L*r := by rw [hkL,mul_assoc]; exact Nat.mul_lt_mul_of_pos_left hKr hL.pos
  have hfm (x : fiber B (r^2) w) : red h x.val ∈ pool (cols h B w (r := r)) := by
    apply pool_mem.mpr
    exact ⟨0,mem_image_of_mem _ (by simpa only [slice,child_zero] using x.property)⟩
  exact not_fixed_of_witness hL hfac hlt _ (fun x y h => Subtype.ext
    (hin x.property y.property h)) (fun x y => hf _ (hfm x) _ (hfm y)) _
    ((rows_avoid g.toGap3 (g.params hh) hh he hs hk ha hL hd (dvd_mul_of_dvd_left hd _) hlt' hn).inj hL hfac 0) hw

end Independent.Sizes
