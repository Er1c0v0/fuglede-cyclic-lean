import Fuglede.CubicMain

open scoped Matrix

namespace M10Routes

/-- The full flexible range with the spectrum chosen before the complement,
and the complement chosen before the row set. -/
theorem flexible_unitary {N p q r a b n : ℕ} [NeZero N]
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hpq : p < q) (hqr : q < r)
    (ha : p^a < p*q) (hn : 0 < n) (he : N = p^a*q^b*r^n)
    (B : Finset (ZMod N)) :
    ∃ T : Finset (ZMod N), ∀ A : Finset (ZMod N), A.card = p*q*r → B.card = p*q*r →
      (let U : Matrix A B ℂ := Matrix.of fun x y =>
        Complex.exp (2 * Real.pi * Complex.I *
          ((x.val.val : ℂ) * (y.val.val : ℂ)) / (N : ℂ)) / (Real.sqrt (A.card : ℝ) : ℂ)
       Uᴴ * U = 1) →
      Function.Bijective (fun z : A × T => z.1.val + z.2.val) := by
  obtain ⟨T,hT⟩ := Cofactor.Cubic.flexible_common hp hq hr hpq hqr ha hn he B
  refine ⟨T,fun A hA hB hu => ?_⟩
  have hnA : A.Nonempty :=
    Finset.card_pos.mp (hA.symm ▸ Nat.mul_pos (Nat.mul_pos hp.pos hq.pos) hr.pos)
  exact (hT A hA (Independent.normalized_pair hnA (hA.trans hB.symm) hu)).bijective

#print axioms M10Routes.flexible_unitary

end M10Routes
