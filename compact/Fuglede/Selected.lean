module
public import Fuglede.Prime
public import Fuglede.TwoSquares

/-! Selection on a union of complete lines. Used only for the
periodic case of the cofactor exclusion. -/
@[expose] public section
namespace Independent
open Finset FugledeCyclic
open scoped Matrix MatrixOrder ComplexOrder

variable {N r h b : ℕ} [NeZero N] [NeZero h] [NeZero r] {A B : Finset (ZMod N)}
omit [NeZero r] in
theorem cross_same_low (hr : r.Prime) (he : N = h*r^2) (hc : r.Coprime h)
    (hs : IsSpectralPair N A B)
    {x y : ZMod N} (hx : x ∈ A) (hy : y ∈ A) (hne : red (r^2) x ≠ red (r^2) y)
    (hlow : red r x = red r y) (w v : ZMod N) :
    ∑ z ∈ fiber B r w, charPair h (red h z) (red h x - red h y) =
    ∑ z ∈ fiber B r v, charPair h (red h z) (red h x - red h y) := by
  have hne' : x ≠ y := fun e => hne (congrArg _ e)
  have hd : r ∣ N := (dvd_pow_self r (by decide : 2 ≠ 0)).trans
    (show r^2 ∣ N by rw [he]; exact dvd_mul_left ..)
  have hm : h • (x-y) ≠ 0 := by
    have hh := mt (block_iff hr he (by decide : 0 ≤ 2) x y).mp hne
    simpa using hh
  have hn : r • (h • (x-y)) = 0 := by
    have hh := block_iff hr he (by decide : 1 ≤ 2) x y
    simpa only [pow_one,show 2-1=1 by rfl] using hh.mpr (by change red (r^1) x = red (r^1) y; rwa [pow_one])
  have hmo : addOrderOf (h • (x-y)) = r*1 := by
    rw [mul_one]
    exact ((Nat.dvd_prime hr).mp (addOrderOf_dvd_iff_nsmul_eq_zero.mpr hn)).resolve_left
      (fun ho => hm (by simpa using addOrderOf_dvd_iff_nsmul_eq_zero.mp (dvd_of_eq ho)))
  have hh := weighted_child hr he hc (by decide) (hs.symm.2.2 x hx y hy hne') hmo
    (show red 1 w = red 1 v from Subsingleton.elim _ _)
  simpa only [mul_one,charPair_red (he.trans (mul_comm ..)),
    red_sub (show h ∣ N from ⟨_,he⟩)] using hh

end Independent
namespace Independent
open Finset FugledeCyclic Matrix
open scoped MatrixOrder ComplexOrder

variable {N p q r h : ℕ} [NeZero N] [NeZero h] [NeZero r] {A B : Finset (ZMod N)}
abbrev cols (h : ℕ) (B : Finset (ZMod N)) (w : ZMod N) (t : ZMod r) :=
  (slice r B w t).image (red h)
noncomputable abbrev compress (h : ℕ) (A B : Finset (ZMod N)) (a w : ZMod N) (t : ZMod r) :=
  rectangle (fiber A r a) B r 2 h 2 (child r w t)
omit [NeZero r] in
theorem compress_entry (he : N = h*r^2) (hc : r.Coprime h)
    (A B : Finset (ZMod N)) (a w : ZMod N) (t : ZMod r) (x y : fiber A r a) :
    compress h A B a w t x y =
      coeff (cols h B w t) (red h x.val - red h y.val) :=
  piece_coeff he B _ x.val y.val (exact_inj he hc B _) (top_zero he _)

end Independent
namespace Independent
open Finset FugledeCyclic

variable {N p q r h : ℕ} [NeZero N] [NeZero h] [NeZero r]
variable {A B : Finset (ZMod N)}

omit [NeZero h] in
theorem slice_phase (he : N = h*r^2) (B : Finset (ZMod N)) (w z : ZMod N)
    (hz : r • (h • z) = 0) (t : ZMod r) :
    ∑ b ∈ slice r B w t, charPair N b ((r^2+h) • z) =
      charPair N w (h • z) * piece B r 2 h 2 (child r w t) z := by
  have hd : r ∣ r^2 := dvd_pow_self _ (by decide)
  have hr : r ∣ N := hd.trans (by rw [he]; exact dvd_mul_left ..)
  rw [piece,ite_eq_left (top_zero he z),mul_sum]
  refine sum_congr rfl fun b hb => ?_
  have hh := (red_eq_iff ..).mpr (((red_eq_iff ..).mp (mem_filter.mp hb).2).of_dvd hd)
  rw [child_red hr] at hh
  rw [add_smul,charPair_add,eq_char_of_red (addOrderOf_dvd_iff_nsmul_eq_zero.mpr hz) hh,
    mul_comm]

end Independent
namespace Independent.Sizes
open Finset FugledeCyclic
variable {N h c r : ℕ} [NeZero N] [NeZero h] [NeZero r] {A B : Finset (ZMod N)}

structure Parameters (h c r : ℕ) : Prop where
  hr : r.Prime
  hr2 : 2 < r
  hc : r.Coprime h
  hrc : r.Coprime c
  cp : 0 < c

omit [NeZero h] [NeZero r] in
theorem size_low (hr : r.Prime) (he : N = h*r^2) (hc : r.Coprime h)
    (hk : A.card = c*r) (hl : Low r A) (w) : (fiber A r w).card = c := by
  simpa only [mul_one] using low_card hr he hc (p := c) (q := 1) (by simpa using hk) hl w

omit [NeZero h] [NeZero r] in
theorem low_unique (g : Parameters h c r) (he : N = h*r^2)
    (hs : IsSpectralPair N A B) (hk : A.card = c*r) (hl : Low r A) : ¬Low r B := by
  intro hb
  have hdiv := cut_dvd g.hr he g.hc (by decide) (j := 1) (by decide) hs 0 0
  change B.card ∣ (fiber B (r^1) 0).card * (fiber A (r^1) 0).card at hdiv
  rw [pow_one, size_low g.hr he g.hc (hs.2.1.symm.trans hk) hb,
    size_low g.hr he g.hc hk hl,← hs.2.1,hk] at hdiv
  exact g.hr.coprime_iff_not_dvd.mp g.hrc (Nat.dvd_of_mul_dvd_mul_left g.cp hdiv)

omit [NeZero h] in
theorem orth_layer_of_match (g : Parameters h c r) (he : N = h*r^2)
    (hs : IsSpectralPair N A B)
    (hmch : ∀ (a w : ZMod N) (s t : ZMod r), compress h A B a w s = compress h A B a w t)
    (a : ZMod N) (f : ZMod (r^1) → ZMod r)
    {x y : ZMod N} (hx : x ∈ fiber A r a) (hy : y ∈ fiber A r a) (hne : x ≠ y) :
    ∑ b ∈ layer B r 1 f, charPair N b (x-y) = 0 := by
  have hc : r.Coprime h := g.hc
  let c := r^2+h
  have hu : c.Coprime N := by
    simpa only [c,mul_one] using unit_twist g.hr he hc (by decide) (l := 1) g.hr.not_dvd_one
  have hd : r^2 ∣ N := by rw [he]; exact dvd_mul_left ..
  let z := x-y
  have hz : r • (h • z) = 0 := by
    have heq := (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
    have ht := (block_iff g.hr he (by decide : 1 ≤ 2) x y).mpr
      (by change red (r^1) x = red (r^1) y; rwa [pow_one])
    rwa [pow_one] at ht
  let w := fun b => charPair N b (c • z)
  have hw (u : ZMod (r^1) → ZMod r) :
      ∑ b ∈ layer B r 1 u, w b = ∑ b ∈ layer B r 1 f, w b := by
    rw [← layer_sum (j := 1) hd u,← layer_sum (j := 1) hd f]
    apply sum_congr rfl
    intro i _
    let v : ZMod N := i.val
    have hm := hmch a v (u i) (f i)
    have hp := congrFun (congrFun hm ⟨x,hx⟩) ⟨y,hy⟩
    change piece B r 2 h 2 (child r v (u i)) z = piece B r 2 h 2 (child r v (f i)) z at hp
    have eq := (slice_phase he B v z hz (u i)).trans ((congrArg
      (charPair N v (h • z) * ·) hp).trans (slice_phase he B v z hz (f i)).symm)
    simpa only [chosen,pow_one,slice,w,c,v] using eq
  have hs0 : ∑ b ∈ B, w b = 0 :=
    vanish_unit B z hu (hs.symm.2.2 _ (mem_filter.mp hx).1 _ (mem_filter.mp hy).1 hne)
  have ht := (layers_sum B f w).trans hs0
  simp only [hw,sum_const,card_univ,ZMod.card,nsmul_eq_mul] at ht
  have hf : ∑ b ∈ layer B r 1 f, charPair N b (c • z) = 0 :=
    (mul_eq_zero.mp ht).resolve_left (Nat.cast_ne_zero.mpr g.hr.ne_zero)
  rw [charSum_zero_iff,addOrderOf_nsmul,(hu.symm.of_dvd_left (order_dvd_N z)).gcd_eq_one,
    Nat.div_one,← charSum_zero_iff] at hf
  exact hf

theorem layer_project_of_match (g : Parameters h c r) (he : N = h*r^2)
    (hs : IsSpectralPair N A B) (hk : A.card = c*r) (ha : Low r A) (hb : High r B)
    (hmch : ∀ (a w : ZMod N) (s t : ZMod r), compress h A B a w s = compress h A B a w t)
    (a : ZMod N) (f : ZMod (r^1) → ZMod r) :
    Projects h (fiber A r a) (layer B r 1 f) ∧
    ((fiber A r a).image (red h)).card = c ∧ ((layer B r 1 f).image (red h)).card = c := by
  have hc : r.Coprime h := g.hc
  have hx := size_low g.hr he hc hk ha a
  have hy := layer_card (j := 1) g.hr he hc hb f
  rw [← hs.2.1,hk,mul_comm (c)] at hy
  have hy' := Nat.eq_of_mul_eq_mul_left g.hr.pos hy
  have hs' : IsSpectralPair N (fiber A r a) (layer B r 1 f) := by
    apply IsSpectralPair.symm
    refine ⟨card_pos.mp (by rw [hy']; exact g.cp),
      hy'.trans hx.symm,?_⟩
    intro x hx y hy hne
    exact orth_layer_of_match g he hs hmch a f hx hy hne
  have hproj := project_prime_power g.hr (g.hr2) he hc (by decide)
    hs' (by rw [hx]; exact g.hr.coprime_iff_not_dvd.mp g.hrc)
  rw [card_image_of_injOn hproj.1,card_image_of_injOn hproj.2.1]
  exact ⟨hproj,hx,hy'⟩

end Independent.Sizes
