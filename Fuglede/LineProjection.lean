module
public import Fuglede.LineTools

/-! The same line projection works for every column label. -/
@[expose] public section
namespace Independent
open Finset FugledeCyclic Matrix
open scoped MatrixOrder ComplexOrder
variable {h p s r m : ℕ} [NeZero h] [NeZero r]
variable {U V : Finset (ZMod h)}

theorem line_sandwich (he : h = p*s) (hu : Whole s U) (V : Finset (ZMod h)) (a : ZMod h) :
    lineOp s U a * kernel U V * lineOp s U a =
      ((p : ℂ)*p) • kernel U (sectionAt p V a) := by
  have hc : kernel U V * lineOp s U a = lineOp s U a * kernel U V :=
    (line_right he hu V a).trans (line_left he hu V a).symm
  rw [Matrix.mul_assoc,hc,← Matrix.mul_assoc,line_square he hu,
    Matrix.smul_mul,line_left he hu V a,smul_smul]

theorem line_quadratic (he : h = p*s) (hu : Whole s U) (V : Finset (ZMod h))
    (a : ZMod h) (c : ℂ) :
    let P := lineOp s U a
    let D := kernel U V
    let H := kernel U (sectionAt p V a)
    P * (c • D - D*D) * P = ((p : ℂ)*p) • (c • H - H*H) := by
  intro P D H
  have hh : P*(D*D)*P = ((p : ℂ)*p) • (H*H) := by
    rw [← Matrix.mul_assoc,Matrix.mul_assoc (P*D),show P * D = (p : ℂ) • H from
      line_left he hu V a,show D * P = (p : ℂ) • H from line_right he hu V a,
      Matrix.smul_mul,Matrix.mul_smul,smul_smul]
  rw [Matrix.mul_sub,Matrix.sub_mul,hh,Matrix.mul_smul,Matrix.smul_mul,
    show P * D * P = ((p : ℂ)*p) • H from line_sandwich he hu V a,smul_sub,
    smul_comm c]

variable {F : ZMod r → Finset (ZMod h)}

theorem line_budget (he : h = p*s) (hu : Whole s U) (a : ZMod h)
    (hne : U.Nonempty)
    (hs : (∑ t, kernel U (F t)) ≤ (m : ℂ) • 1) :
    p*(∑ t, (sectionAt p (F t) a).card) ≤ m := by
  obtain ⟨x,hx⟩ := hne
  let i : U := ⟨x,hx⟩
  have hh := psd_le_congr hs (lineOp s U a)
  rw [line_hermitian,Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_smul,
    Matrix.mul_one,Matrix.smul_mul,line_square he hu] at hh
  have hi := (Matrix.le_iff.mp hh).diag_nonneg (i := i)
  simp only [Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,Matrix.sum_apply,
    line_sandwich he hu,kernel_diag] at hi
  have heq : lineOp s U a i i = 1 := by simp [lineOp]
  rw [heq,mul_one,← mul_sum,← Nat.cast_sum,sub_nonneg] at hi
  have ht : p*p*(∑ t, (sectionAt p (F t) a).card) ≤ m*p := by
    exact_mod_cast hi
  rw [mul_assoc,mul_comm m] at ht
  exact Nat.le_of_mul_le_mul_left ht (Nat.pos_of_mul_pos_right (he ▸ NeZero.pos h : 0 < p*s))

theorem line_defect (he : h = p*s) (hu : Whole s U) (a : ZMod h) (c : ℂ)
    {V W : Finset (ZMod h)}
    (hz : c • kernel U V - kernel U V * kernel U V =
      c • kernel U W - kernel U W * kernel U W) :
    let D := kernel U (sectionAt p V a)
    let E := kernel U (sectionAt p W a)
    c • D - D*D = c • E - E*E := by
  have hp : p ≠ 0 := left_ne_zero_of_mul (he ▸ NeZero.ne h : p*s ≠ 0)
  have hh := (line_quadratic he hu V a c).symm.trans
    ((congrArg (fun M => lineOp s U a * M * lineOp s U a) hz).trans
      (line_quadratic he hu W a c))
  exact smul_right_injective _ (mul_ne_zero (Nat.cast_ne_zero.mpr hp : (p : ℂ) ≠ 0)
    (Nat.cast_ne_zero.mpr hp)) hh

omit [NeZero r] in
theorem class_congr {q : ℕ} (he : h = q*s) (hd : p ∣ s)
    (hp : ∀ i j, Whole s (F i \ F j)) (i j : ZMod r) (a : ZMod h) :
    (sectionAt p (F i) a).card ≡ (sectionAt p (F j) a).card [MOD q] := by
  have hdiv (i j) : q ∣ (sectionAt p (F i) a \ sectionAt p (F j) a).card := by
    have hh : sectionAt p (F i) a \ sectionAt p (F j) a =
        (F i \ F j).filter (fun z => red p z = red p a) := by
      ext z
      simp only [sectionAt,mem_sdiff,mem_filter]
      tauto
    rw [hh]
    exact ((hp i j).restrict hd _).dvd he
  have h1 := Nat.modEq_zero_iff_dvd.mpr (hdiv i j)
  have h2 := Nat.modEq_zero_iff_dvd.mpr (hdiv j i)
  have hh := (h1.trans h2.symm).add_right (sectionAt p (F i) a ∩ sectionAt p (F j) a).card
  rw [card_sdiff_add_card_inter,inter_comm,card_sdiff_add_card_inter] at hh
  exact hh

end Independent
