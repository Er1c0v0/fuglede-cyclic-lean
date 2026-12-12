module
public import Fuglede.Baseline

/-! Trace congruence for a common quadratic defect.
The anticommutator argument adapts Ali Uyar's FugledeCyclic/LocalMatrix.lean
(Apache License 2.0). The cubic relation is used here for integrality. -/

@[expose] public section
namespace Independent
open Matrix Finset FugledeCyclic
open scoped MatrixOrder ComplexOrder

variable {ι τ : Type} [Fintype ι] [DecidableEq ι] [Fintype τ] [DecidableEq τ]

omit [DecidableEq ι] in
theorem kill_smaller {A B X : Matrix ι ι ℂ}
    (ha : A.PosSemidef) (hab : A ≤ B) (hb : B * X = 0) : A * X = 0 := by
  have h := psd_le_congr hab X
  rw [Matrix.mul_assoc Xᴴ B,hb,Matrix.mul_zero] at h
  exact psd_kill ha (le_antisymm h (ha.conjTranspose_mul_mul_same X).nonneg)

omit [DecidableEq ι] in
theorem anti_kill {R X : Matrix ι ι ℂ} (hr : R.PosSemidef)
    (hx : Xᴴ = X) (he : R*X + X*R = 0) : R*X = 0 := by
  apply psd_kill hr
  apply (hr.conjTranspose_mul_mul_same X).trace_eq_zero_iff.mp
  have h := congrArg Matrix.trace (congrArg (· * X) he)
  rw [Matrix.add_mul,Matrix.zero_mul,trace_add,trace_zero,trace_mul_cycle R X X] at h
  rw [hx]
  exact (mul_eq_zero.mp ((two_mul _).trans h)).resolve_left (by norm_num)
theorem integral_trace (V : Matrix ι ι ℂ) (c : ℂ) (hc : c ≠ 0)
    (hv : V*V = c • V) : ∃ d : ℕ, V.trace = c * d := by
  let U := c⁻¹ • V
  have hu : U*U = U := by
    unfold U
    rw [Matrix.smul_mul,Matrix.mul_smul,hv,inv_smul_smul₀ hc]
  have hi : IsIdempotentElem (Matrix.toLin' U) := by
    change Matrix.toLin' U ∘ₗ Matrix.toLin' U = _
    rw [← Matrix.toLin'_mul,hu]
  have ht := ((LinearMap.isProj_range_iff_isIdempotentElem _).mpr hi).trace
  rw [Matrix.trace_toLin'_eq] at ht
  refine ⟨Module.finrank ℂ (LinearMap.range (Matrix.toLin' U)),?_⟩
  rw [← ht, show U = c⁻¹ • V from rfl,trace_smul,smul_eq_mul,mul_inv_cancel_left₀ hc]

theorem cubic_trace (X : Matrix ι ι ℂ) {k a b : ℕ} (hk : k ≠ 0)
    (hx : X*X*X = ((k : ℂ)*(k : ℂ)) • X)
    (ht : X.trace = (a : ℂ) - (b : ℂ)) : a ≡ b [MOD k] := by
  let c := (k : ℂ)
  have hc : c ≠ 0 := Nat.cast_ne_zero.mpr hk
  have hh : X*X*(X*X) = (c*c) • (X*X) := by
    rw [← Matrix.mul_assoc,hx,Matrix.smul_mul]
  have h3 : X*(X*X) = (c*c) • X := by rw [← Matrix.mul_assoc]; exact hx
  have hroot (w : ℂ) (hw : w*w = c*c) :
      (X*X+w • X)*(X*X+w • X) = (2*c*c) • (X*X+w • X) := by
    simp only [Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul,hh,h3,hx,
      smul_add,smul_smul,hw,show (k : ℂ) = c from rfl]
    rw [two_mul,add_mul,add_mul,add_smul,add_smul,mul_comm (c*c) w]
    abel
  have hc' : 2*c*c ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) hc) hc
  obtain ⟨u,hu⟩ := integral_trace _ _ hc' (hroot c rfl)
  obtain ⟨v,hv⟩ := integral_trace _ _ hc' (hroot (-c) (neg_mul_neg c c))
  rw [trace_add,trace_smul,smul_eq_mul,ht] at hu hv
  have he : (a : ℂ) + c*v = b + c*u := by
    apply mul_left_cancel₀ (show 2*c ≠ 0 from mul_ne_zero (by norm_num) hc)
    linear_combination hu - hv
  unfold c at he
  have hn : a + k*v = b + k*u := by exact_mod_cast he
  unfold Nat.ModEq
  simpa only [Nat.add_mul_mod_self_left] using congrArg (· % k) hn

theorem defect_congr (hτ : 2 < Fintype.card τ)
    (D : τ → Matrix ι ι ℂ) {k : ℕ} (hk : k ≠ 0)
    (hp : ∀ t, (D t).PosSemidef) (hs : (∑ t, D t) ≤ (k : ℂ) • (1 : Matrix ι ι ℂ))
    (hz : ∀ t s, (k : ℂ) • D t - D t * D t = (k : ℂ) • D s - D s * D s)
    (t s : τ) {a b : ℕ} (ha : (D t).trace = a) (hb : (D s).trace = b) :
    a ≡ b [MOD k] := by
  by_cases hts : t = s
  · subst s
    have he : a = b := by exact_mod_cast ha.symm.trans hb
    rw [he]
  obtain ⟨z,hz'⟩ : ∃ z : τ, z ∉ ({t,s} : Finset τ) := by
    by_contra! h
    have hh := card_le_card (show (univ : Finset τ) ⊆ {t,s} from fun i _ => h i)
    rw [card_univ,card_pair hts] at hh
    omega
  let X := D t - D s
  let S := D t + D s
  let R := (k : ℂ) • (1 : Matrix ι ι ℂ) - S
  have hzr : D z ≤ R := by
    apply le_sub_iff_add_le.mpr
    have h := (sum_le_sum_of_subset_of_nonneg (subset_univ (insert z ({t,s} : Finset τ)))
      (f := D) (fun i _ _ => (hp i).nonneg)).trans hs
    rwa [sum_insert hz',sum_pair hts] at h
  have hX : Xᴴ = X := by
    rw [show X = D t - D s from rfl,conjTranspose_sub,(hp t).isHermitian.eq,
      (hp s).isHermitian.eq]
  have hrel : R*X + X*R = 0 := by
    unfold R S X
    simp only [Matrix.sub_mul,Matrix.mul_sub,Matrix.add_mul,Matrix.mul_add,
      Matrix.smul_mul,Matrix.one_mul,Matrix.mul_smul,Matrix.mul_one,smul_sub]
    calc
      _ = ((k : ℂ) • D t - D t * D t - ((k : ℂ) • D s - D s * D s)) +
          ((k : ℂ) • D t - D t * D t - ((k : ℂ) • D s - D s * D s)) := by abel
      _ = 0 := by rw [hz t s,sub_self,add_zero]
  have hR := anti_kill (Matrix.nonneg_iff_posSemidef.mp ((hp z).nonneg.trans hzr)) hX hrel
  have hzX := kill_smaller (hp z) hzr hR
  have hD (i) : D i * D i * X = (k : ℂ) • (D i * X) := by
    have h := congrArg (· * X) (hz i z)
    simp only [Matrix.sub_mul,Matrix.smul_mul,Matrix.mul_assoc,hzX,Matrix.mul_zero,
      smul_zero,sub_zero,sub_eq_zero] at h
    rw [Matrix.mul_assoc]; exact h.symm
  unfold R at hR
  rw [Matrix.sub_mul,Matrix.smul_mul,Matrix.one_mul,sub_eq_zero] at hR
  have hSX := hR.symm
  have hSS : S*S*X = ((k : ℂ)*k) • X := by
    rw [Matrix.mul_assoc,hSX,Matrix.mul_smul,hSX,smul_smul]
  apply cubic_trace X hk _ (by rw [show X = _ from rfl,trace_sub,ha,hb])
  have he : X*X*X + S*S*X = ((k : ℂ)*k) • X + ((k : ℂ)*k) • X := by
    calc
      _ = (D t * D t * X + D s * D s * X) + (D t * D t * X + D s * D s * X) := by
        rw [← Matrix.add_mul]
        have hbase : X*X + S*S = D t*D t + D s*D s + (D t*D t + D s*D s) := by
          unfold X S
          simp only [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_add,Matrix.add_mul]
          abel
        rw [hbase,Matrix.add_mul,Matrix.add_mul]
      _ = _ := by rw [hD,hD,← smul_add,← Matrix.add_mul,hSX,smul_smul]
  rw [hSS] at he
  exact add_right_cancel he

end Independent
