module
public import Fuglede.Rectangles

/-! Eliminate the unequal-Gram alternative under the density conditions. -/
@[expose] public section
namespace Independent
open Finset FugledeCyclic Matrix
open scoped MatrixOrder ComplexOrder

variable {N p q r h : ℕ} [NeZero N] [NeZero h] [NeZero r] {A B : Finset (ZMod N)}

theorem match_dense (g : Range3 p q r) (hh : h = (p*q)^2) (he : N = h*r^2)
    (hs : IsSpectralPair N A B) (hk : A.card = p*q*r) (ha : Low r A) (hb : High r B)
    (a w : ZMod N) :
    ∀ s t : ZMod r, compress h A B a w s = compress h A B a w t := by
  let X := rows h A (r := r)
  let Y := cols h B w (r := r)
  let U := fiber A r a
  let D := fun z : ZMod r => compress h A B a w z
  let f := fun x : U => red h x.val
  have hc : r.Coprime h := hh.symm ▸ g.cop.pow_right 2
  have hlow := not_both_low g.gap (he.trans (by rw [hh])) hk hs ha
  have hin := low_inj g.hr he hc hs hlow
  have hx (i : ZMod r) : (X i).card = p*q := by
    unfold X rows
    rw [card_image_of_injOn (hin _),low_card g.hr he hc hk ha]
  have hy (i : ZMod r) : (Y i).card ≤ p*q := by
    unfold Y cols slice
    rw [card_image_of_injOn (exact_inj he hc B _)]
    apply Nat.le_of_mul_le_mul_left _ g.hr.pos
    rw [← slice_eq g.hr he hc hb w i, mul_comm r (p*q),← hk,hs.2.1]
    exact card_le_card (filter_subset ..)
  have hsize : Fintype.card U = p*q := by
    rw [Fintype.card_coe]; exact low_card g.hr he hc hk ha a
  have ht (z z' : ZMod r) : (D z).trace = (D z').trace := by
    have hh' := Nat.eq_of_mul_eq_mul_left g.hr.pos ((slice_eq g.hr he hc hb w z).symm.trans
      (slice_eq g.hr he hc hb w z'))
    unfold D compress
    rw [slice_trace,slice_trace,hh']
  have hle := compress_le g.hr he hc hs a w
  by_contra hm
  have huniq (i : ZMod r) : r ≤ (exclusive Y i).card := by
    apply exclusive_bound Y f (by rw [ZMod.card]; exact g.hq.two_le.trans_lt g.hqr)
      (by rw [hsize]; exact Nat.mul_pos g.hp.pos g.hq.pos) D A.card
      (by rw [hsize,hk,mul_comm r (p*q)]) (compress_sum he hc A B a w)
      hle (compress_difference g.hr he hc hs a w) ht hm
  have hex : ∃ s t : ZMod r, ∃ x y : U, D s x y ≠ D t x y := by
    by_contra! hh'
    exact hm (fun s t => Matrix.ext (hh' s t))
  obtain ⟨s,t,x,y,hxy⟩ := hex
  have hdiff : coeff (Y s) (f x - f y) ≠ coeff (Y t) (f x - f y) := by
    unfold D at hxy
    rw [compress_entry he hc,compress_entry he hc] at hxy
    exact hxy
  obtain ⟨hcross,hcross'⟩ := cross_families g.hr he hc hs hlow w
  have hd : r ∣ N := (dvd_pow_self r (by decide : 2 ≠ 0)).trans
    (show r^2 ∣ N by rw [he]; exact dvd_mul_left ..)
  have hmem (z : U) : f z ∈ X (red r a) := by
    apply mem_image.mpr
    refine ⟨z.val,?_,rfl⟩
    simpa only [U,fiber,red_cast hd,ZMod.natCast_zmod_val] using z.property
  obtain ⟨u,v,l,hu,hv⟩ := crossed_boxes g hh X Y hx hy huniq hcross hcross'
    (red r a) s t (hmem x) (hmem y) hdiff
  have hdi : D l ≤ (A.card : ℂ) • (1 : Matrix U U ℂ) :=
    (single_le_sum (f := D) (fun z _ => (compress_pos he hc A B a w z).nonneg)
      (mem_univ l)).trans hle
  apply no_box_matrix hh hsize f u v (fun z => hu ▸ hmem z) (D l) _ hdi
    (by rw [hk,pow_two]; exact Nat.mul_lt_mul_of_pos_left g.hrn (Nat.mul_pos g.hp.pos g.hq.pos))
  intro x y
  rw [← hv]
  exact compress_entry he hc A B a w l x y

end Independent
