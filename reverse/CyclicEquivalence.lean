import Fuglede.MultiResidual
import Fuglede.Case210Complete
import CyclicReverse

namespace Independent.Reverse
open Finset FugledeCyclic
open scoped Matrix
variable {N p q r : ℕ} [NeZero N] {A B : Finset (ZMod N)}

theorem gram_normalized (h : IsSpectralPair N A B) : (normalized A B)ᴴ * normalized A B = 1 := by
  let c := (Real.sqrt (A.card : ℝ) : ℂ)
  have hsq : star c * c = (A.card : ℂ) := by
    unfold c
    rw [Complex.star_def,Complex.conj_ofReal,← Complex.ofReal_mul,Real.mul_self_sqrt
      (Nat.cast_nonneg _),Complex.ofReal_natCast]
  have hm : fourierMatrix A B = c • normalized A B := by
    have hpos : (0 : ℝ) < A.card := Nat.cast_pos.mpr (card_pos.mpr h.1)
    have hc : c ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hpos).ne'
    ext i j
    simp only [fourierMatrix,Matrix.smul_apply,normalized,Matrix.of_apply,character_formula,
      smul_eq_mul]
    exact (mul_div_cancel₀ _ hc).symm
  have hh := h.gram
  rw [hm,Matrix.conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,hsq] at hh
  exact smul_right_injective _ (Nat.cast_ne_zero.mpr (card_pos.mpr h.1).ne' : (A.card : ℂ) ≠ 0) hh

theorem tile_to_unitary (A T : Finset (ZMod N))
    (h : Function.Bijective (fun z : A × T => z.1.val + z.2.val)) :
    ∃ B : Finset (ZMod N), A.Nonempty ∧ A.card = B.card ∧
      (let U : Matrix A B ℂ := Matrix.of fun x y =>
        Complex.exp (2 * Real.pi * Complex.I *
          ((x.val.val : ℂ) * (y.val.val : ℂ)) / (N : ℂ)) / (Real.sqrt (A.card : ℝ) : ℂ)
       Uᴴ * U = 1) := by
  obtain ⟨B,ha,hb,ho⟩ := cyclic_orthogonal A T h
  exact ⟨B,ha,hb,gram_normalized (A := A) (B := B) ⟨ha,hb,ho⟩⟩

theorem three_square_iff (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p < q) (hqr : q < r) (he : N = (p*q*r)^2) :
    IsSpectral N A ↔ Tiles N A := by
  refine ⟨?_,tile_to_spectral⟩
  rintro ⟨B,h⟩
  exact Case210.structural_all hp hq hr hpq hqr he h

theorem three_square_holds (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p < q) (hqr : q < r) (he : N = (p*q*r)^2) : FugledeHolds N :=
  fun _ _ => three_square_iff hp hq hr hpq hqr he

theorem literal_equivalence (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p < q) (hqr : q < r) (he : N = (p*q*r)^2) (A : Finset (ZMod N)) :
    (∃ B : Finset (ZMod N), A.Nonempty ∧ A.card = B.card ∧
      (let U : Matrix A B ℂ := Matrix.of fun x y =>
        Complex.exp (2 * Real.pi * Complex.I *
          ((x.val.val : ℂ) * (y.val.val : ℂ)) / (N : ℂ)) / (Real.sqrt (A.card : ℝ) : ℂ)
       Uᴴ * U = 1)) ↔
    ∃ T : Finset (ZMod N), Function.Bijective (fun z : A × T => z.1.val + z.2.val) := by
  constructor
  · rintro ⟨B,ha,hb,hu⟩
    exact Case210.structural_unitary hp hq hr hpq hqr he A B ha hb hu
  · rintro ⟨T,hT⟩
    exact tile_to_unitary A T hT

end Independent.Reverse
