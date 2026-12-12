import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.LinearAlgebra.Matrix.Hermitian

/- Statement tests only. No tile, character or spectrum definitions imported. -/
namespace CheckEquivalence
open scoped Matrix
variable {N : ℕ} [NeZero N]

def UnitPair (A B : Finset (ZMod N)) : Prop :=
  A.Nonempty ∧ A.card = B.card ∧
  (let U : Matrix A B ℂ := Matrix.of fun a b =>
     Complex.exp (2 * Real.pi * Complex.I *
       ((a.val.val : ℂ) * (b.val.val : ℂ)) / (N : ℂ)) / (Real.sqrt (A.card : ℝ) : ℂ)
   Uᴴ * U = 1)

def SumOnce (A T : Finset (ZMod N)) : Prop :=
  Function.Bijective (fun z : A × T => (z.1.val + z.2.val : ZMod N))

def Eqv (N : ℕ) [NeZero N] : Prop :=
  ∀ A : Finset (ZMod N), (∃ B, UnitPair A B) ↔ (∃ T, SumOnce A T)

def Reverse (N : ℕ) [NeZero N] : Prop :=
  ∀ A T : Finset (ZMod N), SumOnce A T → ∃ B, UnitPair A B

end CheckEquivalence
