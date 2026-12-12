module
public import Fuglede.LargeFamily

/-! An identity of compressions forces both digit conditions. -/
@[expose] public section
namespace Independent.Sizes
open Finset FugledeCyclic Matrix
open scoped MatrixOrder ComplexOrder
variable {N p q r h c d : ℕ} [NeZero h] [NeZero r] [NeZero N] {A B : Finset (ZMod N)}

def Matched (h r : ℕ) (A B : Finset (ZMod N)) : Prop :=
  ∀ (a w : ZMod N) (s t : ZMod r), compress h A B a w s = compress h A B a w t

theorem match_cap (g : Parameters h c r) (he : N = h*r^2)
    (hs : IsSpectralPair N A B) (hk : A.card = c*r)
    (hm : Matched h r A B) (a : ZMod N) : (fiber A r a).card ≤ c := by
  by_contra! hlt
  obtain ⟨b,hb⟩ := hs.symm.1
  let U := fiber A r a
  let f := fun z : U => red h z.val
  let T := atomGram f (red h b)
  have hmem : red h b ∈ cols h B b (0 : ZMod r) := by
    apply mem_image_of_mem
    rw [slice,child_zero]
    exact mem_filter.mpr ⟨hb,rfl⟩
  have hT (t : ZMod r) : T ≤ compress h A B a b t := by
    rw [hm a b t 0,compress_sum he g.hc]
    exact single_le_sum (fun z _ => (atom_psd f z).nonneg) hmem
  have hle := (sum_le_sum (s := univ) (fun t _ => hT t)).trans (compress_le g.hr he g.hc hs a b)
  rw [sum_const,card_univ,ZMod.card,← Nat.cast_smul_eq_nsmul ℂ] at hle
  have hsize : A.card < r*U.card := by
    rw [hk,mul_comm c]
    exact Nat.mul_lt_mul_of_pos_left hlt g.hr.pos
  have ht : T = 0 := by
    apply strict_test _ _ hsize hle
    intro i j _
    have hv (z : U) : T i z * T z j = T i j := by
      simp only [T,atomGram,Matrix.of_apply,← charPair_add,sub_add_sub_cancel]
    rw [Matrix.smul_mul,Matrix.smul_apply,smul_eq_mul,Matrix.mul_apply]
    simp only [hv,sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul,Nat.cast_mul,mul_assoc]
  obtain ⟨z,hz⟩ := card_pos.mp (g.cp.trans hlt)
  have hh := congrFun (congrFun ht ⟨z,hz⟩) ⟨z,hz⟩
  simp [T,atomGram] at hh

theorem match_low (g : Parameters h c r) (he : N = h*r^2)
    (hs : IsSpectralPair N A B) (hk : A.card = c*r)
    (hm : Matched h r A B) : Low r A := by
  have hd := (dvd_pow_self r (by decide : 2 ≠ 0)).trans
    (show r^2 ∣ N by rw [he]; exact dvd_mul_left ..)
  have hle (i : ZMod r) : (lowSet A i).card ≤ c := by
    rw [lowSet_eq hd]
    exact match_cap g he hs hk hm _
  have h0 : ∑ i : ZMod r, (lowSet A i).card = c*r :=
    (card_eq_sum_card_fiberwise (f := red r) (t := univ) (by intro _ _; simp)).symm.trans hk
  have heq (i : ZMod r) : (lowSet A i).card = c := by
    apply (hle i).eq_of_not_lt
    intro h
    have hh : ∑ j : ZMod r, (lowSet A j).card < ∑ _ : ZMod r, c :=
      sum_lt_sum (fun j _ => hle j) ⟨i,mem_univ _,h⟩
    rw [h0,sum_const,card_univ,ZMod.card,smul_eq_mul,mul_comm c r] at hh
    exact lt_irrefl _ hh
  exact uniform_of_counts g he (fun i j => (heq i).trans (heq j).symm)

theorem match_high (g : Parameters h c r) (he : N = h*r^2)
    (hs : IsSpectralPair N A B) (hk : A.card = c*r)
    (hm : Matched h r A B) : High r B := by
  have hl := match_low g he hs hk hm
  apply high_of_slices g.hr (by rw [he]; exact dvd_mul_left ..)
  intro w t
  have hh := congrArg Matrix.trace (hm 0 w t 0)
  unfold compress at hh
  rw [slice_trace,slice_trace,size_low g.hr he g.hc hk hl] at hh
  apply Nat.eq_of_mul_eq_mul_left g.cp
  exact_mod_cast hh

theorem matched_tiles (g : Parameters h c r) (ht : Common h c) (he : N = h*r^2)
    (hs : IsSpectralPair N A B) (hk : A.card = c*r)
    (hm : Matched h r A B) : Tiles N A ∧ Tiles N B :=
  mixed_of_match g ht he hs hk (match_low g he hs hk hm) (match_high g he hs hk hm) hm

theorem single_low (g : Parameters h c r) (hh : h = (p*q)^2) (he : N = h*r^2)
    (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (hs : IsSpectralPair N A B) (hk : A.card = c*r)
    (hbig : h < p*A.card) (hsize : p*q < c)
    (hl : Low r A) (hnp : ¬Low p A) (hnq : ¬Low q A) :
    Tiles N A ∧ Tiles N B := by
  have hb := low_unique g he hs hk hl
  apply matched_tiles g (common_pair_square hp hq hpq hh) he hs hk
  apply match_avoiding g hh he hp hq hpq hs hb hbig _ hnp hnq
  intro i
  rw [rows,card_image_of_injOn (low_inj g.hr he g.hc hs hb _),size_low g.hr he g.hc hk hl]
  exact hsize

end Independent.Sizes
