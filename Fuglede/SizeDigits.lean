module
public import Fuglede.SizeLow

/-! Complementary digits for r once an auxiliary prime controls the counts. -/
@[expose] public section
namespace Independent.Sizes
open Finset FugledeCyclic Matrix
open scoped MatrixOrder ComplexOrder

variable {N h c r q K : ℕ} [NeZero N] [NeZero h] [NeZero r] {A B : Finset (ZMod N)}

omit [NeZero N] [NeZero r] in
theorem impossible_projection (g : Parameters h c r) (ht : Common h (c*r))
    (hk : A.card = c*r) (hu : Projects h A B) : False := by
  obtain ⟨T,hT⟩ := ht.tiles ((card_image_of_injOn hu.1).trans hk) hu.2.2
  have hh := hT.card
  rw [card_image_of_injOn hu.1,hk] at hh
  exact g.hr.coprime_iff_not_dvd.mp g.hc (hh ▸ dvd_mul_of_dvd_left (dvd_mul_left ..) T.card)

omit [NeZero r] in
theorem high_if_free (g : Parameters h c r) (ht : Common h (c*r))
    (hsize : h < (r-1)*(c*r)) (he : N = h*r^2)
    (hs : IsSpectralPair N A B) (hk : A.card = c*r)
    (ha : ¬ Low r A) (hb : ¬Low r B) (hf : Free h r A B) : High r A := by
  by_contra hu
  apply impossible_projection (B := B) g ht hk
  exact project_of_gap g.hr he g.hc (by decide) hs
    (mult_one (hf.inj g.hr he g.hc hs hb))
    (mult_one (inj_of_empty g.hr he hs.symm (empty_levels ha hu))) (by rwa [one_mul,one_mul,hk])

theorem low_single (g : Parameters h c r) (ht : Common h (c*r))
    (hsize : h < (r-1)*(c*r)) (hcr : c < r^2) (he : N = h*r^2)
    (hs : IsSpectralPair N A B) (hk : A.card = c*r)
    (hq : q.Prime) (hh : h = q^2*K) (hcop : q.Coprime K) (hqr : q ≠ r)
    (hne : ¬q^2 ∣ c*r) (hlarge : q*K < c*r) (hKr : K < r) : Low r A ∨ Low r B := by
  have aux {A B : Finset (ZMod N)} (hs : IsSpectralPair N A B) (hk : A.card = c*r)
      (ha : ¬Low r A) (hb : ¬Low r B) (hf : Free h r A B) : False := by
    have hu := high_if_free g ht hsize he hs hk ha hb hf
    apply hb
    apply uniform_of_counts g he
    have hle (i : ZMod r) := (bound_low g he hs hk ha hf hq hh hcop hne i).trans_lt
      (Nat.mul_lt_mul_of_pos_left hKr hq.pos)
    intro i j
    exact Nat.ModEq.eq_of_lt_of_lt
      ((Nat.modEq_and_modEq_iff_modEq_mul ((Nat.coprime_primes hq g.hr).mpr hqr)).mp
        ⟨mod_q_low g he hs hk ha hb hf hq hh hcop hne hlarge i j,
          mod_r_low g he hs hk hu ha i j⟩) (hle i) (hle j)
  by_contra hh'
  obtain ⟨ha,hb⟩ := not_or.mp hh'
  rcases free_or_free g hcr hsize he hs hk ha hb with hf|hf
  · exact aux hs hk ha hb hf
  · exact aux hs.symm (hs.2.1.symm.trans hk) hb ha hf

theorem mod_r_slice (g : Parameters h c r) (he : N = h*r^2)
    (hs : IsSpectralPair N A B) (hk : A.card = c*r) (hl : Low r A)
    (w : ZMod N) (s t : ZMod r) :
    (slice r B w s).card ≡ (slice r B w t).card [MOD r] := by
  let D := fun z : ZMod r => compress h A B 0 w z
  have ht (z) : (D z).trace = (↑(c*(slice r B w z).card) : ℂ) := by
    unfold D compress
    rw [slice_trace,size_low g.hr he g.hc hk hl]
  have hh := defect_congr (by rw [ZMod.card]; exact g.hr2) D (card_pos.mpr hs.1).ne'
    (compress_pos he g.hc A B 0 w) (compress_le g.hr he g.hc hs 0 w)
    (compress_difference g.hr he g.hc hs 0 w) s t (ht s) (ht t)
  exact Nat.ModEq.cancel_left_of_coprime g.hrc.gcd_eq_one
    (hh.of_dvd (by rw [hk]; exact dvd_mul_left ..))

omit [NeZero r] in
theorem bound_slice (g : Parameters h c r) (he : N = h*r^2)
    (hs : IsSpectralPair N A B) (hk : A.card = c*r)
    (hq : q.Prime) (hh : h = q^2*K) (hcop : q.Coprime K)
    (hne : ¬q^2 ∣ c*r) (w : ZMod N) (t : ZMod r) : (slice r B w t).card ≤ q*K := by
  unfold slice
  apply cap hq he hh hcop hs.1 (by rwa [hk]) (exact_inj he g.hc B _)
  intro x hx y hy hxy _
  exact unphase_exact g.hr he g.hc hs.symm (mem_filter.mp hx).1 (mem_filter.mp hy).1 hxy
    ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)

theorem mod_q_slice (g : Parameters h c r) (he : N = h*r^2)
    (hs : IsSpectralPair N A B) (hk : A.card = c*r) (hl : Low r A)
    (hi : Set.InjOn (red (N := N) h) ↑A)
    (hq : q.Prime) (hh : h = q^2*K) (hp2 : K < r) (w : ZMod N) (s t : ZMod r) :
    (slice r B w s).card ≡ (slice r B w t).card [MOD q] := by

  have : NeZero K := ⟨right_ne_zero_of_mul (hh ▸ NeZero.ne h : q^2*K ≠ 0)⟩
  have hc := g.hc
  have hd : r ∣ N := (dvd_pow_self r (by decide : 2 ≠ 0)).trans
    (show r^2 ∣ N by rw [he]; exact dvd_mul_left ..)
  have hall (i : ZMod r) : ∃ z ∈ A, red r z = i := by
    have hh := size_low g.hr he hc hk hl (i.val : ZMod N)
    have hne : (fiber A r (i.val : ZMod N)).Nonempty := card_pos.mp
      (hh.symm ▸ g.cp)
    simpa only [fiber,red_cast hd,ZMod.natCast_zmod_val,filter_nonempty_iff] using hne
  choose z hz hzi using hall
  let f := fun i => red K (red h (z i))
  have hm : ¬ Function.Injective f := by
    intro hu
    have ht := Fintype.card_le_of_injective f hu
    rw [ZMod.card,ZMod.card] at ht
    exact hp2.not_ge ht
  unfold Function.Injective at hm
  push Not at hm
  obtain ⟨i,l,hf,hil⟩ := hm
  have heq : red r (z i) ≠ red r (z l) := by rw [hzi,hzi]; exact hil
  have hv : red h (z i) ≠ red h (z l) :=
    fun e => heq (congrArg _ (hi (hz i) (hz l) e))
  obtain ⟨k,hk',ho⟩ := diff_order hq
    hh hv
    ((red_eq_iff ..).mp (show red K (red h (z i)) =
      red K (red h (z l)) from hf))
  have h1 := (mem_Icc.mp hk').1
  rw [← Nat.sub_add_cancel h1] at ho
  have hw := prime_mod hq ho (cross_low g.hr he hc hs (hz i) (hz l) heq w s t)
  unfold slice at hw ⊢
  rwa [card_image_of_injOn (exact_inj he hc B _),
    card_image_of_injOn (exact_inj he hc B _)] at hw

theorem high_single (g : Parameters h c r) (he : N = h*r^2)
    (hs : IsSpectralPair N A B) (hk : A.card = c*r) (hl : Low r A)
    (hq : q.Prime) (hh : h = q^2*K) (hcop : q.Coprime K) (hqr : q ≠ r)
    (hne : ¬q^2 ∣ c*r) (hKr : K < r) : High r B := by
  by_contra hu
  have hi := inj_of_empty g.hr he hs (empty_levels (low_unique g he hs hk hl) hu)
  apply hu
  apply high_of_slices g.hr (by rw [he]; exact dvd_mul_left ..)
  intro w t
  have hle (i : ZMod r) := (bound_slice g he hs hk hq hh hcop hne w i).trans_lt
    (Nat.mul_lt_mul_of_pos_left hKr hq.pos)
  exact Nat.ModEq.eq_of_lt_of_lt
    ((Nat.modEq_and_modEq_iff_modEq_mul ((Nat.coprime_primes hq g.hr).mpr hqr)).mp
      ⟨mod_q_slice g he hs hk hl hi hq hh hKr w t 0,
        mod_r_slice g he hs hk hl w t 0⟩) (hle t) (hle 0)

end Independent.Sizes
