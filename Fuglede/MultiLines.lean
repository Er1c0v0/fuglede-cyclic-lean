module
public import Fuglede.MultiFixed

/-! Congruences from the opposite line direction exclude an exceptional block. -/
@[expose] public section
namespace Independent.Sizes
open Finset FugledeCyclic Matrix
open scoped MatrixOrder ComplexOrder

variable {ι τ : Type} [Fintype ι] [DecidableEq ι] [Fintype τ]
variable {p q r h s d k b : ℕ} [NeZero h] [NeZero r]

variable {U : Finset (ZMod h)} {F : ZMod r → Finset (ZMod h)}

theorem section_equal (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hb : 0 < b) (hpr : p*b < r) (hqr : q*b < r) (he : h = p*s) (he' : h = q*d)
    (hd : p ∣ d) (hu : Whole s U) (hne : U.Nonempty) (hsize : U.card ≤ p*q*b)
    (hcol : ∀ t, (F t).card ≤ p*q*b) (hwhole : ∀ i j, Whole d (F i \ F j))
    (hD : Defect (p*q*b*r) (fun t => kernel U (F t))) (a : ZMod h) :
    ∀ i j, kernel U (sectionAt p (F i) a) = kernel U (sectionAt p (F j) a) := by
  let k := p*q*b*r
  let V := fun t => sectionAt p (F t) a
  let D := fun t => kernel U (V t)
  have hτ : 2 < Fintype.card (ZMod r) := by rw [ZMod.card]; exact hq.two_le.trans_lt ((Nat.le_mul_of_pos_right q hb).trans_lt hqr)
  have hk : k ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero hp.ne_zero hq.ne_zero) hb.ne') hr.ne_zero
  have hpos : ∀ i, (D i).PosSemidef := fun _ => kernel_pos _ _
  have hs : (∑ t, D t) ≤ (k : ℂ) • 1 := by
    apply le_trans _ hD.1
    apply sum_le_sum
    intro t _
    exact sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun z _ _ => (atom_psd _ z).nonneg)
  have hz (i j) : (k : ℂ) • D i - D i * D i = (k : ℂ) • D j - D j * D j :=
    line_defect he hu a _ (hD.2 i j)
  have hcop : r.Coprime U.card := by
    obtain ⟨l,hl⟩ := hu.dvd he
    have h1 : 0 < l := Nat.pos_of_mul_pos_left (hl ▸ card_pos.mpr hne : 0 < p*l)
    have h2 : l ≤ q*b := Nat.le_of_mul_le_mul_left (hl.ge.trans (by rw [←mul_assoc]; exact hsize)) hp.pos
    rw [hl]
    exact ((Nat.coprime_primes hr hp).mpr ((Nat.le_mul_of_pos_right p hb).trans_lt hpr).ne').mul_right
      (hr.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt h1 (h2.trans_lt hqr)))
  have hlt (i) : (V i).card < q*r :=
    ((card_le_card (filter_subset ..)).trans (hcol i)).trans_lt
      (by rw [mul_comm p q,mul_assoc]; exact Nat.mul_lt_mul_of_pos_left hpr hq.pos)
  have hsame (i j) : (V i).card = (V j).card := by
    have hh := defect_congr hτ D hk hpos hs hz i j
      (kernel_trace U (V i)) (kernel_trace U (V j))
    have hm := Nat.ModEq.cancel_left_of_coprime hcop.gcd_eq_one
      (hh.of_dvd (show r ∣ k from dvd_mul_left ..))
    have hq' : (V i).card ≡ (V j).card [MOD q] := class_congr he' hd hwhole i j a
    have hr' := (Nat.modEq_and_modEq_iff_modEq_mul
      ((Nat.coprime_primes hq hr).mpr ((Nat.le_mul_of_pos_right q hb).trans_lt hqr).ne)).mp ⟨hq',hm⟩
    rwa [Nat.ModEq,Nat.mod_eq_of_lt (hlt i),Nat.mod_eq_of_lt (hlt j)] at hr'
  have hbnd (i) : (V i).card ≤ q*b := by
    have ht := line_budget he hu a hne hD.1
    change p * ∑ j, (V j).card ≤ p*q*b*r at ht
    simp only [fun t => hsame t i, sum_const, card_univ, ZMod.card, smul_eq_mul] at ht
    rw [show p*q*b*r = p*(r*(q*b)) by ac_rfl] at ht
    exact Nat.le_of_mul_le_mul_left (Nat.le_of_mul_le_mul_left ht hp.pos) hr.pos
  apply local_matrix hτ D k hpos hs _ hz
  intro i Z hZ
  by_contra hne'
  have hl := support_bound (fun x : U => x.val) (V i) k Z hne' hZ
  rw [Fintype.card_coe,mul_comm] at hl
  exact ((Nat.mul_lt_mul_of_pos_left hqr (Nat.mul_pos (Nat.mul_pos hp.pos hq.pos) hb)).not_ge
    (hl.trans (Nat.mul_le_mul hsize (hbnd i))))

theorem lines_eliminate (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hb : 0 < b) (hpr : p*b < r) (hqr : q*b < r) (he : h = p*s) (he' : h = q*d)
    (hd : p ∣ d) (hu : Whole s U) (hne : U.Nonempty) (hsize : U.card ≤ p*q*b)
    (hcol : ∀ t, (F t).card ≤ p*q*b) (hwhole : ∀ i j, Whole d (F i \ F j))
    (hD : Defect (p*q*b*r) (fun t => kernel U (F t))) (i j : ZMod r) :
    kernel U (F i) = kernel U (F j) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have hd' : p ∣ h := ⟨_,he⟩
  have eq := section_equal hp hq hr hb hpr hqr he he' hd hu hne hsize hcol hwhole hD
  have hsum (z) :
      (∑ t : ZMod p, kernel U (sectionAt p (F z) (t.val : ZMod h))) = kernel U (F z) := by
    simp only [kernel,sectionAt,red_cast hd',ZMod.natCast_zmod_val]
    exact sum_fiberwise _ (red p) _
  rw [← hsum i, ← hsum j]
  exact sum_congr rfl fun t _ => eq _ i j

end Independent.Sizes
