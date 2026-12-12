module
public import Fuglede.MultiResidual
public import Fuglede.Case210Counts

/-! The double-high case with every low digit occupied is impossible. -/
@[expose] public section
namespace Independent.Case210
open Finset FugledeCyclic Sizes Matrix
open scoped MatrixOrder ComplexOrder
variable {N h p q r a b t c : ℕ} [NeZero N] [NeZero h] [NeZero r]
variable {A B : Finset (ZMod N)}

theorem dual_changes (u : Parameters h c r) (he : N = h*r^2)
    (hs : IsSpectralPair N A B) (ha : ¬Low r A) (hb : ¬Low r B)
    (w : ZMod N) (hw : (fiber B (r^2) w).Nonempty) :
    ¬ ∀ i j : ZMod r, dualBlock h A B w i = dualBlock h A B w j := by
  intro hall
  have hd : r ∣ N := (dvd_pow_self r (by decide : 2 ≠ 0)).trans
    (show r^2 ∣ N by rw [he]; exact dvd_mul_left ..)
  obtain ⟨x,hx⟩ := hw
  let z : fiber B (r^2) w := ⟨x,hx⟩
  have ht (i : ZMod r) : dualBlock h A B w i z z = ((lowSet A i).card : ℂ) := by
    rw [dual_atom u.hr he u.hc hs hb,Matrix.sum_apply,lowSet_eq hd]
    simp [atomGram,rows,card_image_of_injOn (low_inj u.hr he u.hc hs hb _)]
  apply ha
  apply uniform_of_counts u he
  intro i j
  have hh := congrFun (congrFun (hall i j) z) z
  rwa [ht,ht,Nat.cast_inj] at hh

theorem witness_nonuniform (u : Parameters h c r) (he : N = h*r^2)
    (hs : IsSpectralPair N A B) (ha : ¬Low r A) (hb : ¬Low r B)
    (w : ZMod N) (hw : (fiber B (r^2) w).Nonempty) :
    ∃ x, Witness A.card (fun z : fiber A r x => red h z.val) (cols h B w (0 : ZMod r)) := by
  by_contra! hnot
  let D := fun i : ZMod r => dualBlock h A B w i
  have hp (i) : (D i).PosSemidef := by
    unfold D
    rw [dual_atom u.hr he u.hc hs hb]
    exact Matrix.nonneg_iff_posSemidef.mp (sum_nonneg fun z _ => (atom_psd _ z).nonneg)
  apply dual_changes u he hs ha hb w hw
  apply local_matrix (by rw [ZMod.card]; exact u.hr2) D B.card hp
    (dual_total u.hr he u.hc hs w).le _ (dual_relation u.hr he u.hc hs w)
  intro i E hE
  by_contra hn
  exact hnot _ (transfer_top u he hs w i hn hE)

theorem high_conflict (g : Multi p q r t) (hh : h = (p*q)^2) (he : N = h*r^2)
    (ht : t < r) (hs : IsSpectralPair N A B) (hk : A.card = p*q*t*r)
    (ha : High r A) (hb : High r B) (hla : ¬Low r A) (hlb : ¬Low r B)
    (hfa : AtEvery r A) (hfb : AtEvery r B)
    (v : Axes a b r t) (hab : p*q = a*b) (hn : ¬AllDiv r a A) : False := by
  have u := g.params hh
  obtain ⟨w,hw⟩ := small_fibre u he (hs.2.1.symm.trans hk)
  have h0 := card_pos.mpr (hfb w)
  have hcard (i : ZMod r) : (fiber B r w).card = r*(cols h B w i).card := by
    unfold cols slice
    rw [card_image_of_injOn (exact_inj he u.hc B _)]
    exact slice_eq g.hr he u.hc hb w i
  have hne (i : ZMod r) : (slice r B w i).Nonempty := by
    rw [slice_eq g.hr he u.hc hb w i] at h0
    exact card_pos.mp (Nat.pos_of_mul_pos_left h0)
  have hne' : (fiber B (r^2) w).Nonempty := by simpa only [slice,child_zero] using hne 0
  obtain ⟨x,hx⟩ := witness_nonuniform u he hs hla hlb w hne'
  have hX := (large_hit_or_fixed g.toGap3 hh
    (high_large_rows g hh he hs hk ha hb hlb hfa hfb)).resolve_right
      (not_or.mpr ⟨rows_moving g hh he hs hk hlb
        (axes_of g g.hp g.hq g.hpq.ne g.hpr g.hqr) rfl x w hx,
        rows_moving g hh he hs hk hlb
        (axes_of g g.hq g.hp g.hpq.ne' g.hqr g.hpr) (mul_comm ..) x w hx⟩)
  have hgood := opposite_good g hh he ht hs hk hb hfb v hab hn
  have hthin := (thin_axis g hh he hs hk v hab hgood w).1
  have sep := avoid_cross u he v.hp (show h = a^2*b^2 by rw [hh,hab,mul_pow])
    (show a ∣ p*q*t by rw [hab]; exact dvd_mul_of_dvd_left (dvd_mul_right ..) _)
    hs hk hn hla w
  have v' : Axes b a r t := ⟨v.hq,v.hp,g.hr,v.hpq.symm,v.hqr,v.hpr,g.ht⟩
  have hh' : h = (b*a)^2 := by rw [hh,hab,mul_comm a b]
  obtain ⟨i,hi⟩ := sep.whole v' hh' (cross_families g.hr he u.hc hs hlb w).1 hX
  let V := fiber B (r^2) (child r w i)
  let W := cols h B w i
  let X := rows h A (r := r)
  let f := fun z : V => red h z.val
  have hin : Function.Injective f := fun z y e => Subtype.ext
    (exact_inj he u.hc B _ z.property y.property e)
  let e := fun z : V => (⟨f z,mem_image_of_mem _ z.property⟩ : W)
  have heq : Function.Bijective e := by
    refine ⟨fun x y h => hin (congrArg Subtype.val h),?_⟩
    intro z
    obtain ⟨x,hx,hx'⟩ := mem_image.mp z.property
    exact ⟨⟨x,hx⟩,Subtype.ext hx'⟩
  let equiv := Equiv.ofBijective e heq
  let D := fun s : ZMod r => dualBlock h A B (child r w i) s
  have hD : Defect (a*b*t*r) D := by
    rw [← hab,← hk,hs.2.1]
    exact ⟨(dual_total u.hr he u.hc hs _).le,dual_relation u.hr he u.hc hs _⟩
  have entry (s) (x y : V) : D s x y = kernel W (X s) (equiv x) (equiv y) := by
    unfold D
    rw [dual_atom u.hr he u.hc hs hlb,Matrix.sum_apply,kernel_entry]
    rfl
  have hD' : Defect (a*b*t*r) (fun s => kernel W (X s)) := by
    have hrest := hD.restrict equiv.symm equiv.symm.injective (by
      intro s t x y hn
      simp [equiv.symm.surjective.range_eq] at hn)
    have heq' (s) : (D s).submatrix equiv.symm equiv.symm = kernel W (X s) := by
      ext x y
      rw [Matrix.submatrix_apply,entry,Equiv.apply_symm_apply,Equiv.apply_symm_apply]
    simpa only [heq'] using hrest
  have hsmall : W.card < a*b := by
    apply Nat.lt_of_mul_lt_mul_left (a := r)
    rw [← hab,mul_comm r (p*q)]
    exact (show r*W.card ≤ p*q*t by rw [show r*W.card = _ from (hcard i).symm]; exact hw).trans_lt
      (Nat.mul_lt_mul_of_pos_left ht (Nat.mul_pos g.hp.pos g.hq.pos))
  have hpos : W.Nonempty := (hne i).image _
  rw [mul_comm (b^2) a] at hi
  have heq' := local_lines v (hh.trans (by rw [hab])) hthin hi hpos
    (hsmall.trans (Nat.mul_lt_mul_of_pos_left v.hqr v.hp.pos)) (Or.inl hsmall) hD'
  apply dual_changes u he hs hla hlb (child r w i) (hne i)
  intro s z
  ext x y
  change D s x y = D z x y
  rw [entry,entry,heq' s z]

end Independent.Case210
