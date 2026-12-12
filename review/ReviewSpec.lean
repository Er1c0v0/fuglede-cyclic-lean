import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.LinearAlgebra.Matrix.Hermitian

/- The acceptance specification is elaborated using only Mathlib.
   This module contains no theorem, no axiom and no proof from the submission. -/
namespace ReviewSpec

def InputOutput (N m : ℕ) [NeZero N] : Prop :=
  ∀ A B : Finset (ZMod N), A.card = m → B.card = m →
    (∀ u ∈ B, ∀ v ∈ B, u ≠ v →
      ∑ x ∈ A, Complex.exp (2 * Real.pi * Complex.I *
         ((x * (u - v)).val : ℂ) / (N : ℂ)) = 0) →
    ∃ T : Finset (ZMod N), Function.Bijective
       (fun z : A × T => (z.1.val + z.2.val : ZMod N))

def Even : Prop :=
  ∀ {q r N : ℕ} [NeZero N],
    Nat.Prime q → Nat.Prime r → 2 < q → q < r →
    N = (2*q*r)^2 → InputOutput N (2*q*r)

def Balanced : Prop :=
  ∀ {N p q r : ℕ} [NeZero N],
    Nat.Prime p → Nat.Prime q → Nat.Prime r → p < q → q < r →
    N = (p*q*r)^2 → InputOutput N (p*q*r)

open scoped Matrix

def MatrixInput : Prop :=
  ∀ {N p q r : ℕ} [NeZero N],
    Nat.Prime p → Nat.Prime q → Nat.Prime r → p < q → q < r →
    N = (p*q*r)^2 →
    ∀ A B : Finset (ZMod N), A.card = p*q*r → B.card = p*q*r →
      (let U : Matrix A B ℂ := Matrix.of fun x y =>
          Complex.exp (2 * Real.pi * Complex.I *
            ((x.val.val : ℂ) * (y.val.val : ℂ)) / (N : ℂ)) / (Real.sqrt (A.card : ℝ) : ℂ)
       Uᴴ * U = 1) →
       ∃ T : Finset (ZMod N), Function.Bijective
          (fun z : A × T => (z.1.val + z.2.val : ZMod N))

/- No specified cardinality and no assumption that it divides the order. -/
def AllSizes (N : ℕ) [NeZero N] : Prop :=
  ∀ A B : Finset (ZMod N), A.Nonempty → A.card = B.card →
    (let U : Matrix A B ℂ := Matrix.of fun x y =>
        Complex.exp (2 * Real.pi * Complex.I *
          ((x.val.val : ℂ) * (y.val.val : ℂ)) / (N : ℂ)) / (Real.sqrt (A.card : ℝ) : ℂ)
     Uᴴ * U = 1) →
     ∃ T : Finset (ZMod N), Function.Bijective
        (fun z : A × T => (z.1.val + z.2.val : ZMod N))

def EvenAllSizes : Prop :=
  ∀ {N q r : ℕ} [NeZero N],
    Nat.Prime q → Nat.Prime r → 2 < q → q < r →
    N = (2*q*r)^2 → AllSizes N

def DivisorSizes : Prop :=
  ∀ {p q r N : ℕ} [NeZero N],
    Nat.Prime p → Nat.Prime q → Nat.Prime r → p < q → q < r →
    N = (p*q*r)^2 →
  ∀ A B : Finset (ZMod N), A.Nonempty → A.card = B.card → A.card ∣ N →
    (let U : Matrix A B ℂ := Matrix.of fun x y =>
        Complex.exp (2 * Real.pi * Complex.I *
          ((x.val.val : ℂ) * (y.val.val : ℂ)) / (N : ℂ)) / (Real.sqrt (A.card : ℝ) : ℂ)
     Uᴴ * U = 1) →
     ∃ T : Finset (ZMod N), Function.Bijective
        (fun z : A × T => (z.1.val + z.2.val : ZMod N))

/- The position of the existential is checked without importing the development. -/
def CommonTranslations (N : ℕ) [NeZero N] : Prop :=
  ∀ B : Finset (ZMod N), ∃ T : Finset (ZMod N),
      ∀ A : Finset (ZMod N), A.Nonempty → A.card = B.card →
       (let U : Matrix A B ℂ := Matrix.of fun x y =>
          Complex.exp (2 * Real.pi * Complex.I *
             ((x.val.val : ℂ) * (y.val.val : ℂ)) / (N : ℂ)) / (Real.sqrt (A.card : ℝ) : ℂ)
        Uᴴ * U = 1) →
       Function.Bijective (fun z : A × T => (z.1.val + z.2.val : ZMod N))

def FixedCommonTranslations (N m : ℕ) [NeZero N] : Prop :=
  ∀ B : Finset (ZMod N), ∃ T : Finset (ZMod N),
      ∀ A : Finset (ZMod N), A.card = m → B.card = m →
       (let U : Matrix A B ℂ := Matrix.of fun x y =>
          Complex.exp (2 * Real.pi * Complex.I *
             ((x.val.val : ℂ) * (y.val.val : ℂ)) / (N : ℂ)) / (Real.sqrt (A.card : ℝ) : ℂ)
        Uᴴ * U = 1) →
       Function.Bijective (fun z : A × T => (z.1.val + z.2.val : ZMod N))

end ReviewSpec
