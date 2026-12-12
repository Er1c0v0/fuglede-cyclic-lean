module
public import Fuglede.High

/-!
An equal-trace alternative for the compressed Grams. The anticommutator
argument is based on Ali Uyar, FugledeCyclic/LocalMatrix.lean (Apache 2.0).
We derive a witness in the top eigenspace of each member whenever equality
fails, then bound the number of frequencies belonging to that member alone.
-/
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

theorem top_witness (hτ : 2 < Fintype.card τ)
    (D : τ → Matrix ι ι ℂ) (k : ℂ)
    (hp : ∀ t, (D t).PosSemidef) (hs : (∑ t, D t) ≤ k • (1 : Matrix ι ι ℂ))
    (hz : ∀ t s, k • D t - D t * D t = k • D s - D s * D s)
    (ht : ∀ t s, (D t).trace = (D s).trace)
    (hm : ¬ ∀ t s, D t = D s) (t : τ) :
    ∃ E : Matrix ι ι ℂ, E ≠ 0 ∧ D t * E = k • E ∧ ∀ l, l ≠ t → D l * E = 0 := by
  obtain ⟨s,hs'⟩ : ∃ s, D t ≠ D s := by
    by_contra! hh
    exact hm (fun i j => (hh i).symm.trans (hh j))
  have hts : t ≠ s := fun h => hs' (congrArg D h)
  obtain ⟨z,hz'⟩ : ∃ z : τ, z ∉ ({t,s} : Finset τ) := by
    by_contra! h
    have hh := card_le_card (show (univ : Finset τ) ⊆ {t,s} from fun i _ => h i)
    rw [card_univ,card_pair hts] at hh
    omega
  let X := D t - D s
  let R := k • (1 : Matrix ι ι ℂ) - (D t + D s)
  have hzr : D z ≤ R := by
    apply le_sub_iff_add_le.mpr
    have h := (sum_le_sum_of_subset_of_nonneg (subset_univ (insert z ({t,s} : Finset τ)))
      (f := D) (fun i _ _ => (hp i).nonneg)).trans hs
    rwa [sum_insert hz',sum_pair hts] at h
  have hX : Xᴴ = X := by
    rw [show X = D t - D s from rfl,conjTranspose_sub,(hp t).isHermitian.eq,
      (hp s).isHermitian.eq]
  have hrel : R*X + X*R = 0 := by
    unfold R X
    simp only [Matrix.sub_mul,Matrix.mul_sub,Matrix.add_mul,Matrix.mul_add,
      Matrix.smul_mul,Matrix.one_mul,Matrix.mul_smul,Matrix.mul_one,smul_sub]
    calc
      _ = (k • D t - D t * D t - (k • D s - D s * D s)) +
          (k • D t - D t * D t - (k • D s - D s * D s)) := by abel
      _ = 0 := by rw [hz t s,sub_self,add_zero]
  have hR := anti_kill (Matrix.nonneg_iff_posSemidef.mp ((hp z).nonneg.trans hzr)) hX hrel
  have hzX := kill_smaller (hp z) hzr hR
  have htX : D t * (D t * X) = k • (D t * X) := by
    have h := congrArg (· * X) (hz t z)
    simp only [Matrix.sub_mul,Matrix.smul_mul,Matrix.mul_assoc,hzX,Matrix.mul_zero,
      smul_zero,sub_zero,sub_eq_zero] at h
    exact h.symm
  have hne : D t * X ≠ 0 := by
    intro h0
    have he : D s * X = k • X := by
      unfold R at hR
      rw [Matrix.sub_mul,Matrix.smul_mul,Matrix.one_mul,Matrix.add_mul,h0,zero_add,
        sub_eq_zero] at hR
      exact hR.symm
    have hn : (Xᴴ * X).trace = 0 := by
      rw [hX,show X * X = D t * X - D s * X from Matrix.sub_mul _ _ _,h0,he,
        trace_sub,trace_zero,trace_smul,show X.trace = 0 by rw [show X = _ from rfl,
          trace_sub,ht t s,sub_self], smul_zero,sub_zero]
    have hh := (posSemidef_conjTranspose_mul_self X).trace_eq_zero_iff.mp hn
    exact hs' (sub_eq_zero.mp (Matrix.conjTranspose_mul_self_eq_zero.mp hh))
  refine ⟨D t * X,hne,htX,?_⟩
  intro l hl
  have hh : D l ≤ k • (1 : Matrix ι ι ℂ) - D t := by
    apply le_sub_iff_add_le.mpr
    have ha := (sum_le_sum_of_subset_of_nonneg (subset_univ ({l,t} : Finset τ))
      (f := D) (fun i _ _ => (hp i).nonneg)).trans hs
    rwa [sum_pair hl] at ha
  apply kill_smaller (hp l) hh
  rw [Matrix.sub_mul,Matrix.smul_mul,Matrix.one_mul,htX,sub_self]

variable {h r n : ℕ} [NeZero h]

def exclusive (F : τ → Finset (ZMod h)) (t : τ) : Finset (ZMod h) :=
  (F t).filter fun z => ∀ s : τ, s ≠ t → z ∉ F s

omit [NeZero h] in
theorem exclusive_disjoint (F : τ → Finset (ZMod h)) (t s : τ) (h : t ≠ s) :
    Disjoint (exclusive F t) (exclusive F s) := by
  apply disjoint_left.mpr
  intro x hx hy
  exact (mem_filter.mp hx).2 s h.symm (mem_filter.mp hy).1

noncomputable def atomGram (f : ι → ZMod h) (z : ZMod h) : Matrix ι ι ℂ :=
  Matrix.of fun i j => charPair h z (f i - f j)

omit [DecidableEq ι] in
theorem atom_psd (f : ι → ZMod h) (z : ZMod h) : (atomGram f z).PosSemidef := by
  let v := fun i => charPair h z (f i)
  have he : atomGram f z = vecMulVec v (star v) := by
    ext i j
    exact charPair_sub z (f i) (f j)
  rw [he]
  exact posSemidef_vecMulVec_self_star _

omit [DecidableEq ι] [Fintype ι] in
theorem atom_norm (f : ι → ZMod h) (z : ZMod h) (i j : ι) : ‖atomGram f z i j‖ = 1 := by
  rw [atomGram,Matrix.of_apply,charPair_std,ZMod.stdAddChar_apply,Circle.norm_coe]

omit [DecidableEq ι] in
theorem support_bound (f : ι → ZMod h) (S : Finset (ZMod h)) (k : ℕ) (E : Matrix ι ι ℂ)
    (hne : E ≠ 0) (he : (∑ z ∈ S, atomGram f z) * E = (k : ℂ) • E) :
    k ≤ S.card * Fintype.card ι := by
  obtain ⟨i,j,hij⟩ : ∃ i j, E i j ≠ 0 := by
    by_contra! hh
    exact hne (Matrix.ext hh)
  obtain ⟨l,_,hl⟩ := exists_max_image univ (fun u => ‖E u j‖) ⟨i,mem_univ _⟩
  have hp : 0 < ‖E l j‖ := (norm_pos_iff.mpr hij).trans_le (hl i (mem_univ _))
  have hd : (k : ℝ) * ‖E l j‖ ≤ ((S.card * Fintype.card ι : ℕ) : ℝ) * ‖E l j‖ := by
    calc
      _ = ‖((∑ z ∈ S, atomGram f z) * E) l j‖ := by
        rw [he,Matrix.smul_apply,smul_eq_mul,norm_mul,Complex.norm_natCast]
      _ ≤ ∑ _ ∈ S, ∑ _ : ι, ‖E l j‖ := by
        rw [Matrix.sum_mul, Matrix.sum_apply]
        apply le_trans (norm_sum_le _ _)
        apply sum_le_sum
        intro z _
        rw [Matrix.mul_apply]
        apply le_trans (norm_sum_le _ _)
        apply sum_le_sum
        intro i _
        rw [norm_mul,atom_norm,one_mul]
        exact hl i (mem_univ _)
      _ = _ := by simp only [sum_const,card_univ,nsmul_eq_mul,Nat.cast_mul,mul_assoc]
  exact_mod_cast (le_of_mul_le_mul_right hd hp)

theorem exclusive_bound (F : τ → Finset (ZMod h)) (f : ι → ZMod h)
    (hτ : 2 < Fintype.card τ) (hn : 0 < Fintype.card ι)
    (D : τ → Matrix ι ι ℂ) (k : ℕ) (hk : r * Fintype.card ι ≤ k)
    (hd : ∀ t, D t = ∑ z ∈ F t, atomGram f z)
    (hs : (∑ t, D t) ≤ (k : ℂ) • (1 : Matrix ι ι ℂ))
    (hz : ∀ t s, (k : ℂ) • D t - D t * D t = (k : ℂ) • D s - D s * D s)
    (ht : ∀ t s, (D t).trace = (D s).trace)
    (hm : ¬ ∀ t s, D t = D s) (t : τ) : r ≤ (exclusive F t).card := by
  have hp (t) : (D t).PosSemidef := by
    rw [hd]
    exact Matrix.nonneg_iff_posSemidef.mp (sum_nonneg fun z _ => (atom_psd f z).nonneg)
  obtain ⟨E,hE,hkE,hkill⟩ := top_witness hτ D k hp hs hz ht hm t
  have he : (∑ z ∈ exclusive F t, atomGram f z) * E = (k : ℂ) • E := by
    rw [← hkE, hd, Matrix.sum_mul,Matrix.sum_mul]
    apply sum_subset (filter_subset ..)
    intro z hz' hn'
    have hex : ∃ l, l ≠ t ∧ z ∈ F l := by
      by_contra! hh
      exact hn' (mem_filter.mpr ⟨hz',hh⟩)
    obtain ⟨l,hlt,hzl⟩ := hex
    have hle : atomGram f z ≤ D l := by
      rw [hd]
      exact single_le_sum (fun y _ => (atom_psd f y).nonneg) hzl
    exact kill_smaller (atom_psd f z) hle (hkill l hlt)
  have hh := support_bound f _ k E hE he
  exact Nat.le_of_mul_le_mul_right (hk.trans hh) hn

end Independent
