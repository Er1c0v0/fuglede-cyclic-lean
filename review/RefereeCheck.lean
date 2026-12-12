import Fuglede.MultiResidual

/-!
Independent tests of the mathematical interfaces using the supplied reference tree.
This file adds no spectral-to-tiling case. The arithmetic criterion below always
has a spectral input. All bijections use actual addition in the given cyclic group.
-/

namespace FugledeReferee
open Finset FugledeCyclic
open scoped Matrix MatrixOrder ComplexOrder

variable {N p q r : ℕ} [NeZero N] {A B : Finset (ZMod N)}

noncomputable def U (A B : Finset (ZMod N)) : Matrix A B ℂ :=
  Matrix.of fun x y =>
    Complex.exp (2 * Real.pi * Complex.I * ((x.val.val : ℂ) * (y.val.val : ℂ)) /
      (N : ℂ)) / (Real.sqrt (A.card : ℝ) : ℂ)

def Paves (A : Finset (ZMod N)) : Prop :=
  ∃ T : Finset (ZMod N), Function.Bijective (fun z : A × T => z.1.val + z.2.val)

/-- Equivalence also in the direction that is not needed by the library's normalized input. -/
theorem column_iff (ha : A.Nonempty) (hab : A.card = B.card) :
    (U A B)ᴴ * U A B = 1 ↔ IsSpectralPair N A B := by
  refine ⟨Independent.normalized_pair ha hab, ?_⟩
  intro hs
  let c := (Real.sqrt (A.card : ℝ) : ℂ)
  have hc : star c = c := by simp [c]
  have hc2 : c * c = A.card := by
    unfold c
    rw [← sq, ← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg _), Complex.ofReal_natCast]
  have hU : U A B = c⁻¹ • fourierMatrix A B := by
    ext i j
    simp only [U, fourierMatrix, Matrix.of_apply, Matrix.smul_apply, Independent.character_formula,
      smul_eq_mul, div_eq_mul_inv, c]
    rw [mul_comm]
  have hne : (A.card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (card_pos.mpr ha).ne'
  rw [hU, Matrix.conjTranspose_smul, star_inv₀, hc, Matrix.smul_mul, Matrix.mul_smul,
    hs.gram, smul_smul, ← mul_inv, hc2, inv_smul_smul₀ hne]

theorem row_iff (ha : A.Nonempty) (hab : A.card = B.card) :
    U A B * (U A B)ᴴ = 1 ↔ IsSpectralPair N B A := by
  rw [Matrix.mul_eq_one_comm_of_card_eq A B ℂ (by simpa using hab), column_iff ha hab]
  exact isSpectralPair_comm

/-- No non-emptiness assumption is needed to recover the library tiling predicate. -/
theorem paves_iff : Paves A ↔ Tiles N A := by
  constructor
  · rintro ⟨T,h⟩
    have hc : A.card * T.card = N := by
      simpa [Fintype.card_prod,ZMod.card] using Fintype.card_congr (Equiv.ofBijective _ h)
    refine ⟨T,tilesWith_of_card_inj hc ?_⟩
    intro a ha b hb x hx y hy e
    have eq : ((⟨a,ha⟩,⟨x,hx⟩) : A × T) = (⟨b,hb⟩,⟨y,hy⟩) := h.1 e
    exact congrArg (fun z : A × T => z.1.val) eq
  · rintro ⟨T,h⟩
    exact ⟨T,h.bijective⟩

/-- Test the quantifier over the spectrum separately from the complement. -/
theorem all_sizes (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p < q) (hqr : q < r) (he : N = (p*q*r)^2)
    (ha : A.Nonempty) (spec : ∃ B : Finset (ZMod N), A.card = B.card ∧ (U A B)ᴴ * U A B = 1) :
    Paves A ↔ A.card ∣ N := by
  obtain ⟨B,hab,hu⟩ := spec
  exact paves_iff.trans (Independent.three_prime_iff_dvd hp hq hr hpq hqr he
    ((column_iff ha hab).mp hu))

/-- Each side has its own translation set. No common witness for A and B is asserted. -/
theorem two_sides (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p < q) (hqr : q < r) (he : N = (p*q*r)^2)
    (ha : A.Nonempty) (hab : A.card = B.card) (hu : (U A B)ᴴ * U A B = 1) :
    (Paves A ↔ A.card ∣ N) ∧ (Paves B ↔ A.card ∣ N) := by
  have hs := (column_iff ha hab).mp hu
  refine ⟨paves_iff.trans (Independent.three_prime_iff_dvd hp hq hr hpq hqr he hs), ?_⟩
  rw [paves_iff, hab]
  exact Independent.three_prime_iff_dvd hp hq hr hpq hqr he hs.symm

/-- The converse uses an existing spectral pair. A candidate integer by itself yields no set. -/
theorem residual_for_pair (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p < q) (hqr : q < r) (he : N = (p*q*r)^2)
    (ha : A.Nonempty) (hab : A.card = B.card) (hu : (U A B)ᴴ * U A B = 1) :
    ¬ Paves A ↔
      2 < p ∧ ∃ t : ℕ, 1 < t ∧ r < q*t ∧ t*r < p*q ∧ t.Coprime (p*q*r) ∧
        A.card = p*q*r*t := by
  constructor
  · rw [paves_iff]
    exact Independent.remaining_narrow hp hq hr hpq hqr he ((column_iff ha hab).mp hu)
  · rintro ⟨_,t,ht,_,_,hc,hm⟩ htile
    have hd := (two_sides hp hq hr hpq hqr he ha hab hu).1.mp htile
    rw [hm,he,pow_two] at hd
    have hv : t ∣ p*q*r := Nat.dvd_of_mul_dvd_mul_left
      (Nat.mul_pos (Nat.mul_pos hp.pos hq.pos) hr.pos) hd
    exact ht.ne' ((Nat.gcd_eq_left hv).symm.trans hc.gcd_eq_one)

/-- Propagation compares two masks at the same argument, then changes that argument jointly. -/
theorem propagate {z w : ZMod N} (ho : addOrderOf z = addOrderOf w) :
    Independent.coeff A z = Independent.coeff B z ↔
    Independent.coeff A w = Independent.coeff B w := by
  rw [Independent.coeff_iff,Independent.coeff_iff,ho]

/-- Equal order alone does not equate the complex Fourier values of a single mask. -/
theorem unequal_values :
    addOrderOf (1 : ZMod 3) = addOrderOf (-1 : ZMod 3) ∧
    Independent.coeff ({1} : Finset (ZMod 3)) 1 ≠
    Independent.coeff ({1} : Finset (ZMod 3)) (-1) := by
  refine ⟨(addOrderOf_neg _).symm,?_⟩
  simp only [Independent.coeff, sum_singleton, charPair_std, one_mul,
    ne_eq, ZMod.injective_stdAddChar.eq_iff]
  decide

#check @Independent.three_prime_iff_dvd
#check @Independent.binary_all_unitary
#check @Independent.remaining_size
#check @Independent.remaining_narrow
#check @Independent.three_prime_wide_all
#check @Independent.dual_factor
#check @Independent.Defect.restrict
#check @Independent.line_quadratic
#check @Independent.defect_congr
#check @Independent.Sizes.mixed_of_match
#check @Independent.OddReduction.odd_saturated

#print axioms column_iff
#print axioms row_iff
#print axioms paves_iff
#print axioms all_sizes
#print axioms two_sides
#print axioms residual_for_pair
#print axioms propagate
#print axioms unequal_values
#print axioms Independent.three_prime_iff_dvd
#print axioms Independent.binary_all_unitary
#print axioms Independent.remaining_narrow
#print axioms Independent.three_prime_wide_all

end FugledeReferee
