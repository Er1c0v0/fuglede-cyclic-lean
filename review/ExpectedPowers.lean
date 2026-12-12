import ReviewSpec
import Fuglede

/- Each direct matrix statement is matched against the Mathlib-only specification. -/
open FugledeCyclic
open scoped Matrix
#check (@Independent.Sizes.gram_unitary :
    ∀ {N p q r : ℕ} [NeZero N], p.Prime → q.Prime → r.Prime → p < q → q < r →
    N = (p*q*r)^2 → ReviewSpec.AllSizes N)
#check (@Cofactor.Cubic.family_unitary :
    ∀ {N p q r b n : ℕ} [NeZero N], p.Prime → q.Prime → r.Prime → p < q → q < r →
    0 < n → N = p^2*q^b*r^n → ReviewSpec.FixedCommonTranslations N (p*q*r))
#check (@Cofactor.Cubic.flexible_common :
    ∀ {N p q r a b n : ℕ} [NeZero N], p.Prime → q.Prime → r.Prime → p < q → q < r →
    p^a < p*q → 0 < n → N = p^a*q^b*r^n → Independent.Common N (p*q*r))
#check (@Cofactor.Cubic.cubic_unitary :
    ∀ {N p q r : ℕ} [NeZero N],
    p.Prime → q.Prime → r.Prime → p < q → q < r →
    N = p^2*q^2*r^3 →
    ∀ A B : Finset (ZMod N), A.card = p*q*r → B.card = p*q*r →
    (let U : Matrix A B ℂ := Matrix.of fun x y =>
        Complex.exp (2 * Real.pi * Complex.I *
          ((x.val.val : ℂ) * (y.val.val : ℂ)) / (N : ℂ)) / (Real.sqrt (A.card : ℝ) : ℂ)
     Uᴴ * U = 1) →
    ∃ T : Finset (ZMod N), Function.Bijective
      (fun z : A × T => (z.1.val + z.2.val : ZMod N)))
#print axioms Independent.Sizes.gram_unitary
#print axioms Cofactor.Cubic.flexible_common
#print axioms Cofactor.Cubic.family_unitary
