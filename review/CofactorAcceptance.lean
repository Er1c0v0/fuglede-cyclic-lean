import Fuglede.MultiResidual
import CofactorInterface
import Fuglede.CofAll

/-!
Cross-window acceptance test. Supply the freshly proved exclusion to our
separate M6c reduction. Independently match the direct normalized endpoint.
-/
namespace FugledeReferee.Acceptance
open FugledeCyclic
open scoped Matrix

variable {N p q r : ℕ}

theorem fills_exclusion [NeZero N] (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p < q) (hqr : q < r) (he : N = (p*q*r)^2) :
    Interface.Exclusion N p q r := by
  intro hodd t ht hc A B hs hk
  exact Cofactor.exclude_cofactor hp hq hr hodd hpq hqr he ht hc hs hk

/-- The matrix and the ambient cardinality are fully explicit. -/
theorem from_exclusion (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p < q) (hqr : q < r)
    (A B : Finset (ZMod ((p*q*r)^2))) (ha : A.Nonempty) (heq : A.card = B.card)
    (hu : let M : Matrix A B ℂ := Matrix.of fun x y =>
          Complex.exp (2 * Real.pi * Complex.I * ((x.val.val : ℂ) * (y.val.val : ℂ)) /
            (↑((p*q*r)^2 : ℕ) : ℂ)) / (Real.sqrt (A.card : ℝ) : ℂ)
          Mᴴ * M = 1) :
    ∃ T : Finset (ZMod ((p*q*r)^2)), Function.Bijective (fun z : A × T => z.1.val + z.2.val) := by
  have : NeZero ((p*q*r)^2) :=
    ⟨pow_ne_zero _ (mul_ne_zero (mul_ne_zero hp.ne_zero hq.ne_zero) hr.ne_zero)⟩
  exact (Interface.exact_reduction hp hq hr hpq hqr rfl).mp
    (fills_exclusion hp hq hr hpq hqr rfl) A B ha heq hu

theorem direct [NeZero N] (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p < q) (hqr : q < r) (he : N = (p*q*r)^2) :
    Interface.Forward N :=
  Cofactor.three_prime_all_unitary hp hq hr hpq hqr he

/-- Parameter test only. No search for sets or matrices is performed. -/
theorem no_210 (A B : Finset (ZMod 11025)) (hk : A.card = 210) (hb : A.card = B.card)
    (hu : (U A B)ᴴ * U A B = 1) : False := by
  have ha : A.Nonempty := Finset.card_pos.mp (by rw [hk]; decide)
  exact fills_exclusion (N := 11025) (p := 3) (q := 5) (r := 7)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) 2 (by decide) (by decide) A B ((column_iff ha hb).mp hu) hk

#check @Cofactor.exclude_cofactor
#check @Cofactor.three_prime_all_unitary
#check @Cofactor.three_prime_both
#check @Cofactor.three_prime_divides
#check @from_exclusion
#check @direct
#check @no_210
#print axioms Cofactor.exclude_cofactor
#print axioms Cofactor.three_prime_all_unitary
#print axioms Cofactor.three_prime_both
#print axioms Cofactor.three_prime_divides
#print axioms fills_exclusion
#print axioms from_exclusion
#print axioms direct
#print axioms no_210

end FugledeReferee.Acceptance
