module
public import Fuglede.Matched

@[expose] public section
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

omit [NeZero h] in
theorem orth_layer_of_match (g : Gap3 p q r) (hh : h = (p*q)^2) (he : N = h*r^2)
    (hs : IsSpectralPair N A B) 
    (hmch : ∀ (a w : ZMod N) (s t : ZMod r), compress h A B a w s = compress h A B a w t)
    (a : ZMod N) (f : ZMod (r^1) → ZMod r)
    {x y : ZMod N} (hx : x ∈ fiber A r a) (hy : y ∈ fiber A r a) (hne : x ≠ y) :
    ∑ b ∈ layer B r 1 f, charPair N b (x-y) = 0 := by
  have hc : r.Coprime h := hh.symm ▸ g.cop.pow_right 2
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

theorem layer_project_of_match (g : Gap3 p q r) (hh : h = (p*q)^2) (he : N = h*r^2)
    (hs : IsSpectralPair N A B) (hk : A.card = p*q*r) (ha : Low r A) (hb : High r B)
    (hmch : ∀ (a w : ZMod N) (s t : ZMod r), compress h A B a w s = compress h A B a w t)
    (a : ZMod N) (f : ZMod (r^1) → ZMod r) :
    Projects h (fiber A r a) (layer B r 1 f) ∧
    ((fiber A r a).image (red h)).card = p*q ∧ ((layer B r 1 f).image (red h)).card = p*q := by
  have hc : r.Coprime h := hh.symm ▸ g.cop.pow_right 2
  have hx := low_card g.hr he hc hk ha a
  have hy := layer_card (j := 1) g.hr he hc hb f
  rw [← hs.2.1,hk,mul_comm (p*q)] at hy
  have hy' := Nat.eq_of_mul_eq_mul_left g.hr.pos hy
  have hs' : IsSpectralPair N (fiber A r a) (layer B r 1 f) := by
    apply IsSpectralPair.symm
    refine ⟨card_pos.mp (by rw [hy']; exact Nat.mul_pos g.hp.pos g.hq.pos),
      hy'.trans hx.symm,?_⟩
    intro x hx y hy hne
    exact orth_layer_of_match g hh he hs hmch a f hx hy hne
  have hproj := project_prime_power g.hr (g.hq.two_le.trans_lt g.hqr) he hc (by decide)
    hs' (by rw [hx]; exact g.hr.coprime_iff_not_dvd.mp g.cop)
  rw [card_image_of_injOn hproj.1,card_image_of_injOn hproj.2.1]
  exact ⟨hproj,hx,hy'⟩

theorem orth_layer_dense (g : Range3 p q r) (hh : h = (p*q)^2) (he : N = h*r^2)
    (hs : IsSpectralPair N A B) (hk : A.card = p*q*r) (ha : Low r A) (hb : High r B)
    (a : ZMod N) (f : ZMod (r^1) → ZMod r)
    {x y : ZMod N} (hx : x ∈ fiber A r a) (hy : y ∈ fiber A r a) (hne : x ≠ y) :
    ∑ b ∈ layer B r 1 f, charPair N b (x-y) = 0 :=
  orth_layer_of_match g.gap hh he hs (match_dense g hh he hs hk ha hb) a f hx hy hne

theorem layer_project_dense (g : Range3 p q r) (hh : h = (p*q)^2) (he : N = h*r^2)
    (hs : IsSpectralPair N A B) (hk : A.card = p*q*r) (ha : Low r A) (hb : High r B)
    (a : ZMod N) (f : ZMod (r^1) → ZMod r) :
    Projects h (fiber A r a) (layer B r 1 f) ∧
    ((fiber A r a).image (red h)).card = p*q ∧ ((layer B r 1 f).image (red h)).card = p*q :=
  layer_project_of_match g.gap hh he hs hk ha hb (match_dense g hh he hs hk ha hb) a f

end Independent
