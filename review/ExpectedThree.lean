import ReviewSpec
import Fuglede.Case210
open scoped Matrix
open FugledeCyclic

#check (@Independent.Case210.no_210_unitary :
    ∀ A B : Finset (ZMod 11025), A.card = 210 → B.card = 210 →
      ¬(let U : Matrix A B ℂ := Matrix.of fun x y =>
         Complex.exp (2 * Real.pi * Complex.I *
          ((x.val.val : ℂ) * (y.val.val : ℂ)) / (11025 : ℂ)) / (Real.sqrt (210 : ℝ) : ℂ)
        Uᴴ * U = 1))
#check (@Independent.Case210.three_unitary :
    ∀ {N q r : ℕ} [NeZero N],
      q.Prime → r.Prime → 3 < q → q < r →
      N = (3*q*r)^2 → ReviewSpec.AllSizes N)
#check (@Independent.Case210.all_11025 :
    ∀ {A B : Finset (ZMod 11025)}, IsSpectralPair 11025 A B → Tiles 11025 A)
#check (@Independent.Case210.all_of_square_lt :
    ∀ {N p q r : ℕ} [NeZero N] {A B : Finset (ZMod N)},
      p.Prime → q.Prime → r.Prime → p < q → q < r →
      N = (p*q*r)^2 → p^2 < r → IsSpectralPair N A B → Tiles N A)
