import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.LinearAlgebra.Matrix.Hermitian

/- The questions below depend only on Mathlib. -/
namespace PaperSpec
open scoped Matrix
variable {N : ℕ} [NeZero N]

def Orthogonal (A B : Finset (ZMod N)) : Prop :=
  ∀ u ∈ B, ∀ v ∈ B, u ≠ v →
    ∑ x ∈ A, Complex.exp (2 * Real.pi * Complex.I *
      ((x * (u-v)).val : ℂ) / (N : ℂ)) = 0

def Unitary (A B : Finset (ZMod N)) : Prop :=
  let U : Matrix A B ℂ := Matrix.of fun x y =>
    Complex.exp (2 * Real.pi * Complex.I *
      ((x.val.val : ℂ) * (y.val.val : ℂ)) / (N : ℂ)) / (Real.sqrt (A.card : ℝ) : ℂ)
  Uᴴ * U = 1

def OneSum (A T : Finset (ZMod N)) : Prop :=
  Function.Bijective (fun z : A × T => (z.1.val + z.2.val : ZMod N))

def Forward (N : ℕ) [NeZero N] : Prop :=
  ∀ A B : Finset (ZMod N), A.Nonempty → A.card = B.card →
    Unitary A B → ∃ T, OneSum A T

def Shared (N : ℕ) [NeZero N] : Prop :=
  ∀ B : Finset (ZMod N), ∃ T : Finset (ZMod N), ∀ A : Finset (ZMod N),
  A.Nonempty → A.card = B.card → Unitary A B → OneSum A T

def SharedAt (N m : ℕ) [NeZero N] : Prop :=
  ∀ B : Finset (ZMod N), ∃ T : Finset (ZMod N), ∀ A : Finset (ZMod N),
  A.card = m → B.card = m → Unitary A B → OneSum A T

def C (N m : ℕ) [NeZero N] : Prop :=
  ∀ B : Finset (ZMod N), ∃ T : Finset (ZMod N), ∀ A : Finset (ZMod N),
  A.card = m → (A.Nonempty ∧ A.card = B.card ∧ Orthogonal A B) →
    A.Nonempty ∧ T.Nonempty ∧
      ∀ g : ZMod N, ∃! z : ZMod N × ZMod N, z.1 ∈ A ∧ z.2 ∈ T ∧ z.1 + z.2 = g

end PaperSpec
