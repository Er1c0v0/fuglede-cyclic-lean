module
public import Fuglede.NoLines

@[expose] public section
namespace Independent
open Matrix Finset FugledeCyclic
open scoped MatrixOrder ComplexOrder

variable {N h q r : ℕ} [NeZero N] [NeZero h] [NeZero r]
variable {A B : Finset (ZMod N)}

omit [NeZero r] in
theorem parity_char (g : BinaryRange q r) (hh : h = (2*q)^2)
    {x y z v : ZMod h} (hxy : red 2 x = red 2 y)
    (hzv : red 2 z = red 2 v) (hzq : red (q^2) z = red (q^2) v) :
    charPair h z (x-y) = charPair h v (x-y) := by
  have hd := (order_dvd_iff_modEq (x := x) (y := y)
    (Nat.mul_pos (by decide : 0 < 2) (pow_pos g.hq.pos 2))
    (show h = 2*q^2*2 by rw [hh]; ring)).mpr ((red_eq_iff ..).mp hxy)
  exact eq_char_of_red hd ((red_eq_iff ..).mpr
    ((Nat.modEq_and_modEq_iff_modEq_mul (g.odd.pow_right 2)).mp
      ⟨(red_eq_iff ..).mp hzv,(red_eq_iff ..).mp hzq⟩))

omit [NeZero h] in
theorem in_rows (hd : r ∣ N) {x : ZMod N} (hx : x ∈ A) :
    red h x ∈ pool (rows h A (r := r)) := by
  apply pool_mem.mpr
  refine ⟨red r x,mem_image.mpr ⟨x,?_,rfl⟩⟩
  simp only [fiber,red_cast hd,ZMod.natCast_zmod_val,mem_filter,hx,and_self]

theorem parity_inj (g : BinaryRange q r) (hh : h = (2*q)^2) (he : N = h*r^2)
    (hs : IsSpectralPair N A B) (w : ZMod N)
    (hx : OneParity (rows h A (r := r))) (hy : OneParity (cols h B w (r := r)))
    (i : ZMod r) : Set.InjOn (red (N := h) (q^2)) ↑(cols h B w i) := by
  intro z hz v hv hzq
  have hzv := hy z (pool_mem.mpr ⟨i,hz⟩) v (pool_mem.mpr ⟨i,hv⟩)
  obtain ⟨z,hz',rfl⟩ := mem_image.mp hz
  obtain ⟨v,hv',rfl⟩ := mem_image.mp hv
  by_contra hn
  have hne : z ≠ v := fun e => hn (congrArg _ e)
  have hc : r.Coprime h := hh.symm ▸ g.gap.cop.pow_right 2
  have hd : r ∣ N := (dvd_pow_self r (by decide : 2 ≠ 0)).trans
    (show r^2 ∣ N by rw [he]; exact dvd_mul_left ..)
  have ht := (block_iff g.hr he (by decide : 0 ≤ 2) z v).mpr
    ((mem_filter.mp hz').2.trans (mem_filter.mp hv').2.symm)
  rw [pow_zero,one_smul] at ht
  have hv0 := vanish_twist g.hr he hc (by decide) g.hr.not_dvd_one
    (hs.2.2 z (mem_filter.mp hz').1 v (mem_filter.mp hv').1 hne)
  rw [ht,smul_zero,add_zero] at hv0
  have hm : h ∣ N := ⟨_,he⟩
  simp only [charPair_red (he.trans (mul_comm ..)),red_sub hm] at hv0
  obtain ⟨x,hx'⟩ := hs.1
  have hconst (u) (hu : u ∈ A) :
      charPair h (red h u) (red h z - red h v) = charPair h (red h x) (red h z - red h v) := by
    have hpar := hx _ (in_rows hd hu) _ (in_rows hd hx')
    have hred := (red_eq_iff ..).mpr
      ((Nat.modEq_and_modEq_iff_modEq_mul (g.odd.pow_right 2)).mp
        ⟨(red_eq_iff ..).mp hzv,(red_eq_iff ..).mp hzq⟩)
    have ho := (order_dvd_iff_modEq (x := red h z) (y := red h v)
      (by decide : 0 < 2) (show h = 2*(2*q^2) by rw [hh]; ring)).mpr
      ((red_eq_iff ..).mp hred)
    exact eq_char_of_red ho hpar
  rw [sum_congr rfl hconst,sum_const,nsmul_eq_mul] at hv0
  exact (mul_ne_zero (Nat.cast_ne_zero.mpr (card_pos.mpr hs.1).ne') (char_ne _ _)) hv0

theorem no_parity (g : BinaryRange q r) (hh : h = (2*q)^2) (he : N = h*r^2)
    (hs : IsSpectralPair N A B) (hk : A.card = 2*q*r) (hl : Low r A)
    (a w : ZMod N) (hx : OneParity (rows h A (r := r))) (hy : OneParity (cols h B w (r := r)))
    (hw : ∀ t : ZMod r, ∃ E : Matrix (fiber A r a) (fiber A r a) ℂ,
      E ≠ 0 ∧ compress h A B a w t * E = (A.card : ℂ) • E ∧
      ∀ s : ZMod r, s ≠ t → compress h A B a w s * E = 0) : False := by
  have : NeZero (q^2) := ⟨pow_ne_zero _ g.hq.ne_zero⟩
  let Y := cols h B w (r := r)
  let F := fun t => (Y t).image (red (q^2))
  let U := fiber A r a
  let f := fun x : U => red h x.val
  have hc : r.Coprime h := hh.symm ▸ g.gap.cop.pow_right 2
  have hd : r ∣ N := (dvd_pow_self r (by decide : 2 ≠ 0)).trans
    (show r^2 ∣ N by rw [he]; exact dvd_mul_left ..)
  have hhi (t : ZMod r) : r ≤ (exclusive F t).card := by
    obtain ⟨E,hE,hE',hkill⟩ := hw t
    let S := (Y t).filter (fun z => red (q^2) z ∈ exclusive F t)
    have hsub : S.card ≤ (exclusive F t).card :=
      card_le_card_of_injOn (red (q^2)) (fun _ hz => (mem_filter.mp hz).2)
        ((parity_inj g hh he hs w hx hy t).mono (filter_subset ..))
    have hm : (∑ z ∈ S, atomGram f z) * E = (A.card : ℂ) • E := by
      rw [← hE',compress_sum he hc,Matrix.sum_mul,Matrix.sum_mul]
      apply sum_subset (filter_subset ..)
      intro z hz hn
      have hother : ∃ l, l ≠ t ∧ red (q^2) z ∈ F l := by
        by_contra! hu
        exact hn (mem_filter.mpr ⟨hz,mem_filter.mpr ⟨mem_image_of_mem _ hz,hu⟩⟩)
      obtain ⟨l,hl,hv⟩ := hother
      obtain ⟨v,hv',hvz⟩ := mem_image.mp hv
      have hEq : atomGram f z = atomGram f v := by
        ext i j
        have hp := hx _ (in_rows hd (mem_filter.mp i.property).1)
          _ (in_rows hd (mem_filter.mp j.property).1)
        exact parity_char g hh hp (hy z (pool_mem.mpr ⟨t,hz⟩) v
          (pool_mem.mpr ⟨l,hv'⟩)) hvz.symm
      have hle : atomGram f v ≤ compress h A B a w l := by
        rw [compress_sum he hc]
        exact single_le_sum (fun y _ => (atom_psd f y).nonneg) hv'
      rw [hEq]
      exact kill_smaller (atom_psd f v) hle (hkill l hl)
    have hle := support_bound f S A.card E hE hm
    rw [show Fintype.card U = 2*q by rw [Fintype.card_coe]; exact low_card g.hr he hc hk hl _,
      hk,mul_comm (2*q)] at hle
    exact (Nat.le_of_mul_le_mul_right hle (Nat.mul_pos (by decide) g.hq.pos)).trans hsub
  have hm : Many F (q^2) := ⟨fun t => by simpa only [ZMod.card] using card_le_univ (F t),hhi⟩
  have hc' := (pool_many hm).trans (card_le_univ (pool F))
  rw [ZMod.card] at hc'
  exact (Nat.pow_lt_pow_left g.hqr (by decide : 2 ≠ 0)).not_ge hc'

end Independent
