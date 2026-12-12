import Fuglede.Main

/-! Explicit statements used to check the input conventions and quantifier order. -/
open scoped Matrix
variable {N p q r : ℕ} [NeZero N]

example (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p < q) (hqr : q < r) (he : N = (p*q*r)^2)
    (A B : Finset (ZMod N)) (ha : A.Nonempty) (hb : A.card = B.card)
    (hu : let U : Matrix A B ℂ := Matrix.of fun x y =>
        Complex.exp (2 * Real.pi * Complex.I *
          ((x.val.val : ℂ) * (y.val.val : ℂ)) / (N : ℂ)) / (Real.sqrt (A.card : ℝ) : ℂ)
      Uᴴ * U = 1) :
    ∃ T : Finset (ZMod N), Function.Bijective (fun z : A × T => z.1.val + z.2.val) :=
  Fuglede.unitary_tiles hp hq hr hpq hqr he A B ha hb hu

example (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p < q) (hqr : q < r) (he : N = (p*q*r)^2) :
    ∀ B : Finset (ZMod N), ∃ T : Finset (ZMod N), ∀ A : Finset (ZMod N),
      A.Nonempty → A.card = B.card →
      (let U : Matrix A B ℂ := Matrix.of fun x y =>
        Complex.exp (2 * Real.pi * Complex.I *
          ((x.val.val : ℂ) * (y.val.val : ℂ)) / (N : ℂ)) / (Real.sqrt (A.card : ℝ) : ℂ)
       Uᴴ * U = 1) →
      Function.Bijective (fun z : A × T => z.1.val + z.2.val) :=
  Fuglede.common_unitary hp hq hr hpq hqr he

example (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p < q) (hqr : q < r) (he : N = (p*q*r)^2) :
    ∀ B : Finset (ZMod N), ∃ T : Finset (ZMod N), ∀ A : Finset (ZMod N),
      A.Nonempty → A.card = B.card →
      (∀ u ∈ B, ∀ v ∈ B, u ≠ v →
        ∑ x ∈ A, Complex.exp (2 * Real.pi * Complex.I *
          ((x * (u-v)).val : ℂ) / (N : ℂ)) = 0) →
      Function.Bijective (fun z : A × T => z.1.val + z.2.val) :=
  Fuglede.common_fourier hp hq hr hpq hqr he

example (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p < q) (hqr : q < r) (he : N = (p*q*r)^2)
    {A : Finset (ZMod N)} (hs : FugledeCyclic.IsSpectral N A) :
    A.card ∣ N ∧ ∃ T : Finset (ZMod N),
        Function.Bijective (fun z : A × T => z.1.val + z.2.val) :=
  ⟨Fuglede.spectral_divides hp hq hr hpq hqr he hs, Fuglede.spectral_bijective hp hq hr hpq hqr he hs⟩

example {a b n : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p < q) (hqr : q < r) (ha : p^a < p*q) (hn : 0 < n)
    (he : N = p^a*q^b*r^n) :
    ∀ B : Finset (ZMod N), ∃ T : Finset (ZMod N), ∀ A : Finset (ZMod N),
      A.card = p*q*r → B.card = p*q*r →
      (let U : Matrix A B ℂ := Matrix.of fun x y =>
        Complex.exp (2 * Real.pi * Complex.I *
          ((x.val.val : ℂ) * (y.val.val : ℂ)) / (N : ℂ)) / (Real.sqrt (A.card : ℝ) : ℂ)
       Uᴴ * U = 1) →
      Function.Bijective (fun z : A × T => z.1.val + z.2.val) :=
  Fuglede.powers_unitary hp hq hr hpq hqr ha hn he
