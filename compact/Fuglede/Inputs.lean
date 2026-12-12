module
public import Fuglede.Baseline

@[expose] public section
namespace Independent
open Finset Matrix FugledeCyclic
open scoped Matrix
variable {N p q r : ℕ} [NeZero N] {A B : Finset (ZMod N)}
theorem character_formula (x y : ZMod N) :
    charPair N x y =
      Complex.exp (2 * Real.pi * Complex.I * ((x.val : ℂ) * (y.val : ℂ)) / (N : ℂ)) := by
  have hh := ZMod.toCircle_natCast (N := N) (x.val*y.val)
  rw [Nat.cast_mul,ZMod.natCast_zmod_val,ZMod.natCast_zmod_val,Nat.cast_mul] at hh
  rw [charPair_std,ZMod.stdAddChar_apply]
  exact hh

/-- The normalized complex Fourier matrix on the two subtype index sets. -/
noncomputable def normalized (A B : Finset (ZMod N)) : Matrix A B ℂ :=
  Matrix.of fun x y =>
    Complex.exp (2 * Real.pi * Complex.I *
      ((x.val.val : ℂ) * (y.val.val : ℂ)) / (N : ℂ)) / (Real.sqrt (A.card : ℝ) : ℂ)

theorem normalized_pair (ha : A.Nonempty) (he : A.card = B.card)
    (hu : (normalized A B)ᴴ * normalized A B = 1) : IsSpectralPair N A B := by
  let c := (Real.sqrt (A.card : ℝ) : ℂ)
  have hc : c ≠ 0 := by
    have hp : (0 : ℝ) < A.card := Nat.cast_pos.mpr (card_pos.mpr ha)
    exact Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hp).ne'
  have hmat : fourierMatrix A B = c • normalized A B := by
    ext i j
    simp only [fourierMatrix,Matrix.smul_apply,normalized,Matrix.of_apply,character_formula,
      smul_eq_mul]
    exact (mul_div_cancel₀ _ hc).symm
  refine ⟨ha,he,?_⟩
  intro u hu' v hv hne
  have hvu : (⟨v,hv⟩ : B) ≠ ⟨u,hu'⟩ := fun e => hne (congrArg Subtype.val e.symm)
  rw [← colGram A B ⟨v,hv⟩ ⟨u,hu'⟩,hmat,Matrix.conjTranspose_smul,Matrix.smul_mul,
    Matrix.mul_smul,hu,Matrix.smul_apply,Matrix.smul_apply,Matrix.one_apply,ite_eq_right hvu,
    smul_zero,smul_zero]

end Independent

namespace Independent
open Finset FugledeCyclic
open scoped Matrix MatrixOrder ComplexOrder

variable {N r h b : ℕ} [NeZero N] [NeZero h] [NeZero r] {A B : Finset (ZMod N)}
omit [NeZero r] in
theorem proj_one_side (hs : IsSpectralPair N A B) (ho : OrthRed h B A) : Projects h A B := by
  let W := restrictedFourier (fun x : A => red h x.val) (fun y : B => red h y.val)
  have hrow (x y : A) : (W * Wᴴ) x y =
      ∑ z ∈ B, charPair h (red h z) (red h x.val - red h y.val) := by
    rw [Matrix.mul_apply,← sum_coe_sort B]
    refine sum_congr rfl fun z _ => ?_
    rw [charPair_sub, charPair_comm (red h z.val) (red h x.val),
      charPair_comm (red h z.val) (red h y.val)]
    rfl
  have hh : W * Wᴴ = (B.card : ℂ) • (1 : Matrix A A ℂ) := by
    ext x y
    rw [hrow,Matrix.smul_apply,Matrix.one_apply]
    by_cases he : x = y
    · subst y; simp
    · rw [ho _ x.property _ y.property (fun h => he (Subtype.ext h))]
      simp [he]
  have hc := (gram_comm W (by simpa using hs.2.1)
    (Nat.cast_ne_zero.mpr (card_pos.mpr hs.symm.1).ne')).mpr hh
  refine Projects.of_orth hs ?_ ho
  intro x hx y hy hne
  have hne' : (⟨y,hy⟩ : B) ≠ ⟨x,hx⟩ := fun e => hne (congrArg Subtype.val e.symm)
  have he : (Wᴴ * W) ⟨y,hy⟩ ⟨x,hx⟩ =
      ∑ z ∈ A, charPair h (red h z) (red h x - red h y) := by
    rw [Matrix.mul_apply,← sum_coe_sort A]
    refine sum_congr rfl fun z _ => ?_
    rw [charPair_sub,mul_comm]; rfl
  rw [← he,hc,Matrix.smul_apply,Matrix.one_apply,ite_eq_right hne',smul_zero]

end Independent
