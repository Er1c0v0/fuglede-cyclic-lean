module

public import FugledeCyclic

/-!
# A trace test for removing digit interactions

The off-block entries of K² are P*m times the corresponding entries of K.
Testing K against the off-block part of K costs one copy of m. Thus it is
enough to bound the full Gram operator by less than (P-1)*m.
-/

@[expose] public section

namespace Independent
open Matrix Finset FugledeCyclic
open scoped MatrixOrder ComplexOrder

variable {ι τ α γ : Type} [Fintype ι] [DecidableEq ι] [Fintype τ]

theorem strict_test (G X : Matrix ι ι ℂ) {d k : ℕ} (hlt : d < k)
    (hle : G ≤ (d : ℂ) • (1 : Matrix ι ι ℂ))
    (ht : ∀ i j, X i j ≠ 0 → (G * X) i j = (k : ℂ) * X i j) : X = 0 := by
  have hpos : (0 : ℂ) < ((k-d : ℕ) : ℂ) := Nat.cast_pos.mpr (by omega)
  let H := (k : ℂ) • (1 : Matrix ι ι ℂ) - G
  have hh : H.PosDef := by
    have h := (Matrix.PosDef.one.smul hpos).add_posSemidef (Matrix.le_iff.mp hle)
    rw [← add_sub_assoc, ← add_smul, Nat.cast_sub hlt.le, sub_add_cancel] at h
    exact h
  have hz : (Xᴴ * H * X).trace = 0 := by
    rw [Matrix.mul_assoc, Matrix.trace]
    apply sum_eq_zero
    intro j _
    rw [Matrix.diag_apply, Matrix.mul_apply]
    apply sum_eq_zero
    intro i _
    by_cases h : X i j = 0
    · simp [h]
    · simp only [H, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul,
        Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, ht i j h, sub_self, mul_zero]
  have hzero := (hh.posSemidef.conjTranspose_mul_mul_same X).trace_eq_zero_iff.mp hz
  have he := psd_kill hh.posSemidef hzero
  obtain ⟨U,hu⟩ := hh.isUnit.exists_left_inv
  simpa only [← Matrix.mul_assoc,hu,Matrix.one_mul,Matrix.mul_zero] using congrArg (U * ·) he

/-- A coarse block is indexed by v, its children by u. G is only needed
on each coarse block. K is its restriction to those blocks. -/
theorem gram_gap {m d : ℕ} (v : ι → γ) (u : ι → α)
    (Q : τ → Matrix ι ι ℂ) (S G : Matrix ι ι ℂ)
    (hsq : ∀ t, Q t * Q t = (m : ℂ) • Q t)
    (habs : ∀ t, Q t * S = (m : ℂ) • Q t)
    (hoff : ∀ t s i j, u i ≠ u j → Q t i j = Q s i j)
    (hdiag : ∀ i j, u i = u j → (∑ t, Q t) i j = S i j)
    (hs : ∀ i j, u i ≠ u j → S i j = 0)
    (hv : ∀ i j, v i ≠ v j → (∑ t, Q t) i j = 0)
    (hg : ∀ i j, v i = v j → (∑ t, Q t) i j = G i j)
    (hle : G ≤ (d : ℂ) • (1 : Matrix ι ι ℂ))
    (hlt : d < (Fintype.card τ - 1) * m) :
    ∑ t, Q t = S := by
  let K := ∑ t, Q t
  let X := K - S
  have h0 (i j : ι) (h : u i = u j) : X i j = 0 := sub_eq_zero.mpr (hdiag i j h)
  have h1 (i j : ι) (h : u i ≠ u j) : X i j = K i j := by
    rw [show X = K - S from rfl,Matrix.sub_apply,hs i j h,sub_zero]
  have h2 (i j : ι) (h : v i ≠ v j) : X i j = 0 := by
    by_cases he : u i = u j
    · exact h0 i j he
    · exact (h1 i j he).trans (hv i j h)
  have hk (i j : ι) (h : u i ≠ u j) :
      (K * K) i j = (Fintype.card τ : ℂ) * ((m : ℂ) * K i j) := by
    have key (a : ι) :
        K i a * K a j = (Fintype.card τ : ℂ) * ∑ t, Q t i a * Q t a j := by
      have hp : 0 < Fintype.card τ := by
        by_contra! hz
        rw [Nat.eq_zero_of_le_zero hz, Nat.zero_sub, zero_mul] at hlt
        omega
      obtain ⟨s⟩ := Fintype.card_pos_iff.mp hp
      by_cases he : u i = u a
      · have ha := show u a ≠ u j from he ▸ h
        simp only [K,Matrix.sum_apply,fun t => hoff t s a j ha,sum_const,card_univ,
          nsmul_eq_mul,← sum_mul]
        ring
      · simp only [K,Matrix.sum_apply,fun t => hoff t s i a he,sum_const,card_univ,
          nsmul_eq_mul,← mul_sum]
        ring
    rw [Matrix.mul_apply]
    simp only [key,← mul_sum]
    rw [sum_comm]
    simp only [← Matrix.mul_apply,hsq,Matrix.smul_apply,smul_eq_mul,← mul_sum,
      K, Matrix.sum_apply]
  have hks : K * S = (m : ℂ) • K := by
    simp only [K,Matrix.sum_mul, habs, Finset.smul_sum]
  apply sub_eq_zero.mp
  apply strict_test G X hlt hle
  intro i j hn
  have hu : u i ≠ u j := fun h => hn (h0 i j h)
  have hw : v i = v j := by_contra fun h => hn (h2 i j h)
  have he : (G * X) i j = (K * X) i j := by
    rw [Matrix.mul_apply,Matrix.mul_apply]
    apply sum_congr rfl
    intro a _
    by_cases ht : v a = v j
    · rw [show K i a = G i a from hg i a (hw.trans ht.symm)]
    · rw [h2 a j ht,mul_zero,mul_zero]
  have hp : 1 ≤ Fintype.card τ := by
    by_contra! h
    rw [Nat.sub_eq_zero_of_le h.le, zero_mul] at hlt
    omega
  rw [he,h1 i j hu,show X = K - S from rfl,Matrix.mul_sub,Matrix.sub_apply,hk i j hu,
    hks, Matrix.smul_apply,smul_eq_mul,Nat.cast_mul,Nat.cast_sub hp,Nat.cast_one]
  ring

end Independent
