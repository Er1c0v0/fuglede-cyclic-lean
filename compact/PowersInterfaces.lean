import Fuglede.AllPowers

/-! Direct quantifier and boundary checks. -/
open scoped Matrix
open Independent

example {N p q r a b n : ℕ} [NeZero N] (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p < q) (hqr : q < r) (hb : 0 < b) (hn : 0 < n) (he : N = p^a*q^b*r^n) :
    ∀ B : Finset (ZMod N), ∃ T : Finset (ZMod N), ∀ A : Finset (ZMod N),
      A.card = p*q*r → B.card = p*q*r →
      (let U : Matrix A B ℂ := Matrix.of fun x y =>
        Complex.exp (2 * Real.pi * Complex.I *
          ((x.val.val : ℂ) * (y.val.val : ℂ)) / (N : ℂ)) / (Real.sqrt (A.card : ℝ) : ℂ)
       Uᴴ * U = 1) →
      Function.Bijective (fun z : A × T => z.1.val + z.2.val) :=
  Fuglede.all_powers_unitary hp hq hr hpq hqr hb hn he

example {N p q r a b n : ℕ} [NeZero N] (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p < q) (hqr : q < r) (hb : 0 < b) (hn : 0 < n) (he : N = p^a*q^b*r^n) :
    ∀ B : Finset (ZMod N), ∃ T : Finset (ZMod N), ∀ A : Finset (ZMod N),
      A.card = p*q*r → B.card = p*q*r →
      (∀ u ∈ B, ∀ v ∈ B, u ≠ v → ∑ x ∈ A, Complex.exp (2 * Real.pi * Complex.I *
          ((x * (u-v)).val : ℂ) / (N : ℂ)) = 0) →
      Function.Bijective (fun z : A × T => z.1.val + z.2.val) :=
  Fuglede.all_powers_fourier hp hq hr hpq hqr hb hn he

-- p^3 > p*q for these two examples. The statements quantify over all spectra.
example : Common 1800 30 :=
  Fuglede.all_powers_common (p := 2) (q := 3) (r := 5) (a := 3) (b := 2) (n := 2)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
example : Common 33075 105 :=
  Fuglede.all_powers_common (p := 3) (q := 5) (r := 7) (a := 3) (b := 2) (n := 2)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
example : Common 30 30 :=
  Fuglede.all_powers_common (p := 2) (q := 3) (r := 5) (a := 1) (b := 1) (n := 1)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
