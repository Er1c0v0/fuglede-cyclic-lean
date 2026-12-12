module
public import Fuglede.Cosets

@[expose] public section
namespace Independent
open Finset FugledeCyclic Matrix
open scoped MatrixOrder ComplexOrder

variable {N p q r h : ℕ} [NeZero N] [NeZero h] [NeZero r] {A B : Finset (ZMod N)}
abbrev cols (h : ℕ) (B : Finset (ZMod N)) (w : ZMod N) (t : ZMod r) :=
  (slice r B w t).image (red h)
abbrev rows (h : ℕ) (A : Finset (ZMod N)) (i : ZMod r) :=
  (fiber A r (i.val : ZMod N)).image (red h)
noncomputable abbrev compress (h : ℕ) (A B : Finset (ZMod N)) (a w : ZMod N) (t : ZMod r) :=
  rectangle (fiber A r a) B r 2 h 2 (child r w t)

omit [NeZero h] in
theorem slice_digits (hd : r^2 ∣ N) {w x y : ZMod N} {t s : ZMod r}
    (hx : x ∈ slice r B w t) (hy : y ∈ slice r B w s) (ht : t ≠ s) :
    red r x = red r y ∧ red (r^2) x ≠ red (r^2) y := by
  have hr : r ∣ r^2 := dvd_pow_self _ (by decide)
  have ha := (mem_filter.mp hx).2
  have hb := (mem_filter.mp hy).2
  constructor
  · have hu := (red_eq_iff ..).mpr (((red_eq_iff ..).mp ha).of_dvd hr)
    have hv := (red_eq_iff ..).mpr (((red_eq_iff ..).mp hb).of_dvd hr)
    rw [hu,hv,child_red (hr.trans hd),child_red (hr.trans hd)]
  intro hh
  have hxy := ha.symm.trans (hh.trans hb)
  simp only [child,red_eq hd,map_add,map_natCast,add_right_inj] at hxy
  rw [ZMod.natCast_eq_natCast_iff,pow_two] at hxy
  have hv := (Nat.ModEq.mul_left_cancel_iff' (NeZero.ne r)).mp hxy
  exact ht (by simpa only [ZMod.natCast_zmod_val] using (ZMod.natCast_eq_natCast_iff ..).mpr hv)

theorem cross_families (hr : r.Prime) (he : N = h*r^2) (hc : r.Coprime h)
    (hs : IsSpectralPair N A B) (hb : ¬Low r B) (w : ZMod N) :
    CrossEq (rows h A (r := r)) (cols h B w) ∧ CrossEq (cols h B w) (rows h A (r := r)) := by
  have hd : r^2 ∣ N := by rw [he]; exact dvd_mul_left ..
  have hd' : r ∣ N := (dvd_pow_self r (by decide : 2 ≠ 0)).trans hd
  constructor
  · intro i l hil x hx y hy s t
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    obtain ⟨b,hb',rfl⟩ := mem_image.mp hy
    obtain ⟨ha,hax⟩ := mem_filter.mp ha
    obtain ⟨hb',hby⟩ := mem_filter.mp hb'
    simp only [red_cast hd',ZMod.natCast_zmod_val] at hax hby
    exact cross_low hr he hc hs ha hb' (by rw [hax,hby]; exact hil) w s t
  · intro i l hil x hx y hy s t
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    obtain ⟨b,hb',rfl⟩ := mem_image.mp hy
    obtain ⟨hlo,hhi⟩ := slice_digits hd ha hb' hil
    have hin := low_inj hr he hc hs hb
    unfold rows coeff
    rw [sum_image (hin _),sum_image (hin _)]
    exact cross_same_low hr he hc hs.symm (mem_filter.mp ha).1 (mem_filter.mp hb').1 hhi hlo _ _

omit [NeZero r] in
theorem compress_entry (he : N = h*r^2) (hc : r.Coprime h)
    (A B : Finset (ZMod N)) (a w : ZMod N) (t : ZMod r) (x y : fiber A r a) :
    compress h A B a w t x y =
      coeff (cols h B w t) (red h x.val - red h y.val) :=
  piece_coeff he B _ x.val y.val (exact_inj he hc B _) (top_zero he _)

omit [NeZero r] in
theorem compress_sum (he : N = h*r^2) (hc : r.Coprime h)
    (A B : Finset (ZMod N)) (a w : ZMod N) (t : ZMod r) :
    compress h A B a w t =
      ∑ z ∈ cols h B w t, atomGram (fun x : fiber A r a => red h x.val) z := by
  ext x y
  rw [compress_entry he hc,Matrix.sum_apply]
  rfl

omit [NeZero r] in
theorem compress_pos (he : N = h*r^2) (hc : r.Coprime h)
    (A B : Finset (ZMod N)) (a w : ZMod N) (t : ZMod r) :
    (compress h A B a w t).PosSemidef := by
  rw [compress_sum he hc]
  exact Matrix.nonneg_iff_posSemidef.mp (sum_nonneg fun z _ => (atom_psd _ z).nonneg)

theorem compress_le (hr : r.Prime) (he : N = h*r^2) (hc : r.Coprime h)
    (hs : IsSpectralPair N A B) (a w : ZMod N) :
    (∑ t : ZMod r, compress h A B a w t) ≤ (A.card : ℂ) • 1 := by
  have hpos : (∑ t : ZMod r, compress h A B a w t).PosSemidef :=
    Matrix.nonneg_iff_posSemidef.mp (sum_nonneg fun z _ => (compress_pos he hc A B a w z).nonneg)
  apply projection_le hpos (card_pos.mpr hs.1).ne'
  have hh := rectangle_sum (A := A) (B := B) hr he (by decide : 1 < 2) a w
  have hh' := rectangle_sq hr he hc (by decide) (by decide : 1 ≤ 2) hs a w
  dsimp only at hh hh'
  rw [show r^(2-1) = r from pow_one r] at hh
  rw [show r^(2-1) = r from pow_one r] at hh'
  change (∑ t : ZMod r, compress h A B a w t) = _ at hh
  rw [hh]
  exact hh'

omit [NeZero h] in
theorem compress_difference (hr : r.Prime) (he : N = h*r^2) (hc : r.Coprime h)
    (hs : IsSpectralPair N A B) (a w : ZMod N) (s t : ZMod r) :
    let D := fun z : ZMod r => compress h A B a w z
    (A.card : ℂ) • D s - D s * D s = (A.card : ℂ) • D t - D t * D t := by
  intro D
  have hh (i : ZMod r) : (A.card : ℂ) • D i - D i * D i =
      (A.card : ℂ) • D 0 - D 0 * D 0 := by
    have hi := rectangle_difference hr he hc (by decide : 1 < 2) hs a w i
    dsimp only at hi
    rw [show r^(2-1) = r from pow_one r] at hi
    simpa only [D,compress,child_zero] using! hi
  exact (hh s).trans (hh t).symm

omit [NeZero h] in
theorem slice_eq (hr : r.Prime) (he : N = h*r^2) (hc : r.Coprime h)
    (hb : High r B) (w : ZMod N) (t : ZMod r) :
    (fiber B r w).card = r * (slice r B w t).card := by
  have hd : r ∣ N := (dvd_pow_self r (by decide : 2 ≠ 0)).trans
    (show r^2 ∣ N by rw [he]; exact dvd_mul_left ..)
  have hh := balanced_card (j := 1) hr he hc hb (child r w t)
  rw [pow_one] at hh
  have heq : fiber B r (child r w t) = fiber B r w := by simp only [fiber,child_red hd]
  rwa [heq] at hh

end Independent
