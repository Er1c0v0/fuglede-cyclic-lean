module
public import Fuglede.MultiResidual
public import Fuglede.Case210Disjoint

@[expose] public section
namespace Independent.Case210
open Finset FugledeCyclic Sizes
variable {N h p q r a b t c : ℕ} [NeZero N] [NeZero h] [NeZero r]
variable {A B : Finset (ZMod N)}

def AtEvery (r : ℕ) (B : Finset (ZMod N)) := ∀ w, (fiber B r w).Nonempty

def AllDiv (r q : ℕ) (A : Finset (ZMod N)) := ∀ w, q ∣ (fiber A r w).card

theorem avoid_cross (u : Parameters h c r) (he : N = h*r^2) (hp : p.Prime)
    (hh : h = p^2*q^2) (hd : p ∣ c) (hs : IsSpectralPair N A B)
    (hk : A.card = c*r) (hn : ¬AllDiv r p A) (hl : ¬Low r A) (w : ZMod N) :
    Separate q (cols h B w (r := r)) := by
  have hrd : r^2 ∣ N := by rw [he]; exact dvd_mul_left ..
  have hdr : r ∣ N := (dvd_pow_self r (by decide : 2 ≠ 0)).trans hrd
  intro i j x hx y hy hxy
  by_contra hij
  obtain ⟨x,hxi,rfl⟩ := mem_image.mp hx
  obtain ⟨y,hyj,rfl⟩ := mem_image.mp hy
  obtain ⟨hlo,hhi⟩ := slice_digits hrd hxi hyj hij
  have hx' := (mem_filter.mp hxi).1
  have hy' := (mem_filter.mp hyj).1
  have hin := low_inj u.hr he u.hc hs.symm hl x
  have hne : red h x ≠ red h y := fun h => hhi (congrArg _
    (hin (mem_filter.mpr ⟨hx',rfl⟩) (mem_filter.mpr ⟨hy',hlo.symm⟩) h))
  obtain ⟨k,hk',ho⟩ := diff_order hp hh hne ((red_eq_iff ..).mp hxy)
  have ho' : addOrderOf (r^2 • (x-y)) = p^(k-1+1) := by
    rw [scaled_order (he.trans (mul_comm ..)),red_sub (show h ∣ N from ⟨_,he⟩),
      ho,Nat.sub_add_cancel (mem_Icc.mp hk').1]
  have hcon (z v : ZMod N) : (fiber A r z).card ≡ (fiber A r v).card [MOD p] := by
    apply prime_mod hp ho'
    simp only [coeff,charPair_red (he.trans (mul_comm ..)),red_sub (show h ∣ N from ⟨_,he⟩)]
    exact cross_same_low u.hr he u.hc hs.symm hx' hy' hhi hlo z v
  let f := fun i : ZMod r => (lowSet A i).card
  have hsum : ∑ i, f i = c*r :=
    (card_eq_sum_card_fiberwise (f := red r) (t := univ)
      (by intro i _; simp) (s := A)).symm.trans hk
  apply hn
  intro z
  have h1 : (↑(∑ i, f i) : ZMod p) = ↑(r*(fiber A r z).card) := by
    have hh' (t : ZMod r) : (↑(f t) : ZMod p) = ↑(fiber A r z).card := by
      unfold f
      rw [ZMod.natCast_eq_natCast_iff,lowSet_eq hdr]
      exact hcon _ _
    rw [Nat.cast_sum]
    simp only [hh',sum_const,card_univ,ZMod.card,nsmul_eq_mul,Nat.cast_mul]
  apply (u.hrc.of_dvd_right hd).symm.dvd_of_dvd_mul_left (m := r)
  rw [← ZMod.natCast_eq_zero_iff,← h1,hsum,ZMod.natCast_eq_zero_iff]
  exact dvd_mul_of_dvd_left hd _

omit [NeZero h] in
theorem not_both_div (g : Multi p q r t) (hh : h = (p*q)^2) (he : N = h*r^2)
    (ht : t < r) (hk : A.card = p*q*t*r) (ha : High r A) (hf : AtEvery r A)
    (hp : AllDiv r p A) (hq : AllDiv r q A) : False := by
  have hd : r ∣ N := (dvd_pow_self r (by decide : 2 ≠ 0)).trans
    (show r^2 ∣ N by rw [he]; exact dvd_mul_left ..)
  have hle (i : ZMod r) : p*q*r ≤ (lowSet A i).card := by
    let w : ZMod N := i.val
    rw [lowSet_eq hd]
    exact Nat.le_of_dvd (card_pos.mpr (hf w))
      (g.toGap3.cop.symm.mul_dvd_of_dvd_of_dvd
        (((Nat.coprime_primes g.hp g.hq).mpr g.hpq.ne).mul_dvd_of_dvd_of_dvd (hp w) (hq w))
        ⟨_,slice_eq g.hr he (g.params hh).hc ha w 0⟩)
  have hsum : ∑ i : ZMod r, (lowSet A i).card = p*q*t*r :=
    (card_eq_sum_card_fiberwise (f := red r) (t := univ)
      (by intro i _; simp) (s := A)).symm.trans hk
  have hle' := sum_le_sum (s := univ) (fun i _ => hle i)
  rw [hsum,sum_const,card_univ,ZMod.card,smul_eq_mul,mul_comm r] at hle'
  exact (Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left ht
    (Nat.mul_pos g.hp.pos g.hq.pos)) g.hr.pos).not_ge hle'

theorem opposite_good (g : Multi p q r t) (hh : h = (p*q)^2) (he : N = h*r^2)
    (ht : t < r) (hs : IsSpectralPair N A B) (hk : A.card = p*q*t*r)
    (hb : High r B) (hf : AtEvery r B) (v : Axes a b r t) (hab : p*q = a*b)
    (hn : ¬AllDiv r a A) : Good h r b A B := by
  have u := g.params hh
  have ha : AllDiv r a B := by
    intro w
    unfold AllDiv at hn
    push Not at hn
    obtain ⟨z,hz⟩ := hn
    have hdiv := cut_dvd u.hr he u.hc (by decide) (j := 1) (by decide) hs z w
    change B.card ∣ (fiber B (r^1) w).card * (fiber A (r^1) z).card at hdiv
    rw [← hs.2.1,hk,pow_one,hab] at hdiv
    exact (v.hp.dvd_mul.mp ((dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_right a b) t) r).trans hdiv)).resolve_right hz
  by_contra hn'
  have hd : b^2 ∣ N := by rw [he,hh,hab,mul_pow]; exact dvd_mul_of_dvd_left (dvd_mul_left ..) _
  have hb' := bad_axis u he hs hk v.hq hd (by rw [hab]; exact dvd_mul_of_dvd_left (dvd_mul_left ..) _) hn'
  have hdiv (w) : p*q ∣ (fiber B r w).card := by
    rw [hab]
    exact ((Nat.coprime_primes v.hp v.hq).mpr v.hpq).mul_dvd_of_dvd_of_dvd (ha w) (hb' w).2
  exact not_both_div g hh he ht (hs.2.1.symm.trans hk) hb hf
    (fun w => (dvd_mul_right ..).trans (hdiv w))
    (fun w => (dvd_mul_left ..).trans (hdiv w))

omit [NeZero h] in
theorem small_fibre (_u : Parameters h c r) (he : N = h*r^2) (hk : B.card = c*r) :
    ∃ w, (fiber B r w).card ≤ c := by
  have hdr : r ∣ N := (dvd_pow_self r (by decide : 2 ≠ 0)).trans
    (show r^2 ∣ N by rw [he]; exact dvd_mul_left ..)
  by_contra! hn
  have hsum : ∑ i : ZMod r, (lowSet B i).card = c*r :=
    (card_eq_sum_card_fiberwise (f := red r) (t := univ)
      (by intro i _; simp) (s := B)).symm.trans hk
  have hlt : ∑ _ : ZMod r, c < ∑ i : ZMod r, (lowSet B i).card :=
    sum_lt_sum_of_nonempty univ_nonempty (fun i _ => by rw [lowSet_eq hdr]; exact hn _)
  rw [hsum,sum_const,card_univ,ZMod.card,smul_eq_mul,mul_comm r] at hlt
  exact (lt_irrefl _ hlt)

omit [NeZero h] in
theorem high_large_rows (g : Multi p q r t) (hh : h = (p*q)^2) (he : N = h*r^2)
    (hs : IsSpectralPair N A B) (hk : A.card = p*q*t*r)
    (ha : High r A) (hb : High r B) (hl : ¬Low r B)
    (hf : AtEvery r A) (hg : AtEvery r B) (i : ZMod r) :
    p*q < (rows h A i).card := by
  have u := g.params hh
  obtain ⟨w,hw⟩ := small_fibre u he (hs.2.1.symm.trans hk)
  let x : ZMod N := i.val
  obtain ⟨x',hx⟩ := hf x
  obtain ⟨y,hy⟩ := hg w
  have heq {S : Finset (ZMod N)} {z z' : ZMod N} (hz : z' ∈ fiber S r z) :
      fiber S r z' = fiber S r z := by simp only [fiber,(mem_filter.mp hz).2]
  have hle := Sizes.high_box_product u he hs hk ha hb x' (mem_filter.mp hx).1 y (mem_filter.mp hy).1
  rw [heq hx,heq hy] at hle
  have ha' := hle.trans (Nat.mul_le_mul_left _ hw)
  rw [show p*q*t*r*r = r^2*(p*q*t) by ring] at ha'
  unfold rows
  rw [card_image_of_injOn (low_inj g.hr he u.hc hs hl _)]
  exact (Nat.mul_lt_mul_of_lt_of_lt g.hpr g.hqr).trans_le
    (by rw [← pow_two]; exact Nat.le_of_mul_le_mul_right ha' u.cp)

end Independent.Case210
