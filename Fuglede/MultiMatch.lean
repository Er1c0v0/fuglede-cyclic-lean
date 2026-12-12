module
public import Fuglede.MultiLines

/-! Elimination for three odd primes. Both orders of the two smaller primes
are used, while the original row and column roles remain unchanged. -/
@[expose] public section
namespace Independent.Sizes
open Finset FugledeCyclic Matrix
open scoped MatrixOrder ComplexOrder

variable {N p q r b h : ℕ} [NeZero h] [NeZero r] [NeZero N]
variable {X Y : ZMod r → Finset (ZMod h)} {A B : Finset (ZMod N)}

theorem opposite_lines (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hp2 : 2 < p) (hq2 : 2 < q) (hpos : 0 < b) (hpr : p*b < r) (hqr : q*b < r)
    (hh : h = (p*q)^2)
    (hx : Many X (p*q*b)) (hy : Many Y (p*q*b))
    (hc : CrossEq X Y) (hd : CrossEq Y X) (hf : Hit X h) (hg : Hit Y h)
    (h1 : Avoid X q) (h2 : Avoid Y p) (i : ZMod r)
    (hD : Defect (p*q*b*r) (fun t => kernel (exclusive X i) (Y t))) :
    ∀ s t, kernel (exclusive X i) (Y s) = kernel (exclusive X i) (Y t) := by
  have hs : h = p*(p*q^2) := by rw [hh]; ring
  have ht : h = q*(q*p^2) := by rw [hh]; ring
  have hx' := period_exclusive hr (whole_from_cube hp hq hq2 hh hs ht hd hg h1) i
  have hy' := whole_from_cube hq hp hp2 (hh.trans (by rw [mul_comm])) ht hs hc hf h2
  have hne := card_pos.mp (hr.pos.trans_le (hx.2 i))
  have hsize : (exclusive X i).card ≤ p*q*b := (card_le_card (filter_subset ..)).trans (hx.1 i)
  exact lines_eliminate hp hq hr hpos hpr hqr hs ht (dvd_mul_of_dvd_right
    (dvd_pow_self p (by decide : 2 ≠ 0)) _) hx' hne hsize hy.1 hy' hD

theorem odd_kernel (g : Multi p q r b) (hp2 : 2 < p) (hw : q*b < r) (hh : h = (p*q)^2)
    (hx : Many X (p*q*b)) (hy : Many Y (p*q*b))
    (hc : CrossEq X Y) (hd : CrossEq Y X) (hf : Hit X h) (hg : Hit Y h)
    (h1 : Avoid X p ∨ Avoid Y p) (h2 : Avoid X q ∨ Avoid Y q)
    (i : ZMod r) (hD : Defect (p*q*b*r) (fun t => kernel (exclusive X i) (Y t))) :
    ∀ s t, kernel (exclusive X i) (Y s) = kernel (exclusive X i) (Y t) := by
  have hs : h = p*(p*q^2) := by rw [hh]; ring
  have ht : h = q*(q*p^2) := by rw [hh]; ring
  have hq2 := hp2.trans g.hpq
  rcases h2 with ha|hb
  · have hx' := period_exclusive g.hr (whole_from_cube g.hp g.hq hq2 hh hs ht hd hg ha) i
    have hn := card_pos.mp (g.hr.pos.trans_le (hx.2 i))
    have hy' := h1.resolve_left (fun h => whole_ne_avoid g.hp hs h hn hx')
    exact opposite_lines g.hp g.hq g.hr hp2 hq2 g.ht (g.smaller hw) hw hh hx hy hc hd hf hg ha hy' i hD
  · have hy' := period_exclusive g.hr (whole_from_cube g.hp g.hq hq2 hh hs ht hc hf hb) i
    have hn := card_pos.mp (g.hr.pos.trans_le (hy.2 i))
    have hx' := h1.resolve_right (fun h => whole_ne_avoid g.hp hs h hn hy')
    rw [mul_comm p q] at hx hy hD hh
    exact opposite_lines g.hq g.hp g.hr hq2 hp2 g.ht hw (g.smaller hw) hh hx hy hc hd hf hg hx' hb i hD

theorem match_odd (g : Multi p q r b) (hp2 : 2 < p) (hw : q*b < r) (hh : h = (p*q)^2) (he : N = h*r^2)
    (hs : IsSpectralPair N A B) (hk : A.card = p*q*b*r) (ha : Low r A) (hb : High r B)
    (a w : ZMod N) :
    ∀ s t : ZMod r, compress h A B a w s = compress h A B a w t := by
  by_contra hm
  let X := rows h A (r := r)
  let Y := cols h B w (r := r)
  let U := fiber A r a
  let D := fun z : ZMod r => compress h A B a w z
  let f := fun x : U => red h x.val
  let i := red r a
  let u := g.params hh
  have hc := u.hc
  have hbl := low_unique u he hs hk ha
  obtain ⟨hx,hy,hwit⟩ := reciprocal u he hs hk ha hb a w hm
  obtain ⟨h1,h2⟩ := cross_families g.hr he hc hs hbl w
  obtain ⟨E,hE,heig,_⟩ := hwit 0
  have hwX : Witness A.card f (Y 0) := by
    refine ⟨E,hE,?_⟩
    rw [compress_sum he hc] at heig
    exact heig
  unfold compress at heig
  rw [child_zero] at heig
  have hwY := dual_witness u he hs hk ha a w hE heig
  have hnXp := rows_not_fixed g hh he hs hk ha a w g.hp g.hq rfl g.hpq.ne' hw g.hpr hwX
  have hnXq := rows_not_fixed g hh he hs hk ha a w g.hq g.hp (mul_comm ..) g.hpq.ne (g.smaller hw) g.hqr hwX
  have hnYp := cols_not_fixed g hh he hs hk ha hb w g.hp g.hq rfl g.hpq.ne' hw g.hpr hy hwY
  have hnYq := cols_not_fixed g hh he hs hk ha hb w g.hq g.hp (mul_comm ..) g.hpq.ne (g.smaller hw) g.hqr hy hwY
  have hX := (hit_or_fixed g.toGap3 hh hx).resolve_right (not_or.mpr ⟨hnXp,hnXq⟩)
  have hY := (hit_or_fixed g.toGap3 hh hy).resolve_right (not_or.mpr ⟨hnYp,hnYq⟩)
  have hAp := avoid_pair g.toGap3 u hh he hs hk ha w g.hp g.hq rfl g.hpq.ne' g.hpr
    (mul_assoc p q b) (g.factor rfl g.hp g.hq g.hpq.ne) hw
  have hAq := avoid_pair g.toGap3 u hh he hs hk ha w g.hq g.hp (mul_comm ..) g.hpq.ne g.hqr
    (by rw [mul_comm p q,mul_assoc]) (g.factor (mul_comm p q) g.hq g.hp g.hpq.ne') (g.smaller hw)
  have hd : r ∣ N := (dvd_pow_self r (by decide : 2 ≠ 0)).trans
    (show r^2 ∣ N by rw [he]; exact dvd_mul_left ..)
  have hin := low_inj g.hr he hc hs hbl a
  have hfi : Function.Injective f := fun x y h => Subtype.ext (hin x.property y.property h)
  have heq : X i = U.image (red h) := by
    simp only [X,rows,i,U,fiber,red_cast hd,ZMod.natCast_zmod_val]
  have hmem (x : U) : f x ∈ X i := heq.symm ▸ mem_image_of_mem _ x.property
  have hsur (z) (hz : z ∈ X i) : ∃ u, f u = z := by
    rw [heq] at hz
    obtain ⟨x,hx',rfl⟩ := mem_image.mp hz
    exact ⟨⟨x,hx'⟩,rfl⟩
  have hD : Defect (p*q*b*r) D := by
    rw [← hk]
    exact ⟨compress_le g.hr he hc hs a w,compress_difference g.hr he hc hs a w⟩
  obtain ⟨hd',hm'⟩ := exclusive_kernel h1 hfi hmem hsur (compress_entry he hc A B a w) hD hm
  exact hm' (odd_kernel g hp2 hw hh hx hy h1 h2 hX hY hAp hAq i hd')

end Independent.Sizes
