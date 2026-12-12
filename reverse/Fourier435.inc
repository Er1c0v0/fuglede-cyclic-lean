/-- Local finite Fourier inversion, with the sign of the original DFT. -/
def dft (f : ZMod N → ℂ) (k : ZMod N) : ℂ :=
  rootEval f (ZMod.stdAddChar (-k))

theorem dft_eq_rootEval (f : ZMod N → ℂ) (k : ZMod N) :
    dft f k = rootEval f (ZMod.stdAddChar (-k)) := rfl

open FugledeCyclic Finset

theorem inversion (f : ZMod N → ℂ) (y : ZMod N) :
    f y = (N : ℂ)⁻¹ * ∑ k, ZMod.stdAddChar (y*k) * dft f k := by
  have h (k n : ZMod N) :
      ZMod.stdAddChar (y*k) * (f n * ZMod.stdAddChar (-k) ^ n.val) =
        f n * charPair N k (y-n) := by
    rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, ZMod.natCast_zmod_val, charPair_std,
      mul_left_comm, ← AddChar.map_add_eq_mul]
    congr 2
    ring
  simp only [dft, rootEval, mul_sum, h]
  rw [sum_comm (s := univ) (t := univ)]
  have hh (n : ZMod N) : ∑ k, (N : ℂ)⁻¹ * (f n * charPair N k (y-n)) =
      if y = n then f y else 0 := by
    rw [← mul_sum,← mul_sum]
    by_cases e : y = n
    · subst n
      simp [ZMod.card,← mul_assoc]
      rw [mul_right_comm,inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne N)),one_mul]
    rw [ite_eq_right e,charPair_sum _ (sub_ne_zero.mpr e),mul_zero,mul_zero]
  simp [hh]

theorem dft_injective : Function.Injective (dft (N := N)) := by
  intro f g h
  funext y
  rw [inversion f y,inversion g y,h]

