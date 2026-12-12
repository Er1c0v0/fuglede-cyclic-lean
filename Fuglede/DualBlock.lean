module
public import Fuglede.Rectangles
public import Fuglede.Tall

/-! The transposed rectangle has the same alternative on the other alphabet. -/
@[expose] public section
namespace Independent
open Matrix Finset FugledeCyclic
open scoped MatrixOrder ComplexOrder

variable {N h r : ℕ} [NeZero N] [NeZero h] [NeZero r]
variable {A B : Finset (ZMod N)}

noncomputable abbrev dualBlock (h : ℕ) (A B : Finset (ZMod N)) (b : ZMod N) (t : ZMod r) :=
  rectangle (fiber B (r^2) b) A r 2 h 1 (t.val : ZMod N)

omit [NeZero r] in
theorem dual_atom (hr : r.Prime) (he : N = h*r^2) (hc : r.Coprime h)
    (hs : IsSpectralPair N A B) (hl : ¬ Low r B) (b : ZMod N) (t : ZMod r) :
    dualBlock h A B b t = ∑ z ∈ rows h A t,
      atomGram (fun y : fiber B (r^2) b => red h y.val) z := by
  ext x y
  have hz' := (block_iff hr he (by decide : 0 ≤ 2) x.val y.val).mpr
    ((mem_filter.mp x.property).2.trans (mem_filter.mp y.property).2.symm)
  rw [pow_zero,one_smul] at hz'
  have hz : r^1 • (h • (x.val-y.val)) = 0 := by rw [hz',smul_zero]
  rw [Matrix.sum_apply]
  have hin : Set.InjOn (red (N := N) h) ↑(fiber A (r^1) (t.val : ZMod N)) := by
    rw [pow_one]; exact low_inj hr he hc hs hl _
  have hh := piece_coeff he _ _ x.val y.val hin hz
  rw [pow_one] at hh
  exact hh

omit [NeZero h] in
theorem dual_relation (hr : r.Prime) (he : N = h*r^2) (hc : r.Coprime h)
    (hs : IsSpectralPair N A B) (b : ZMod N) (s t : ZMod r) :
    let D := fun z : ZMod r => dualBlock h A B b z
    (B.card : ℂ) • D s - D s*D s = (B.card : ℂ) • D t - D t*D t := by
  intro D
  have hh (z : ZMod r) := rectangle_difference hr he hc (by decide : 0 < 2) hs.symm b 0 z
  simpa only [D,dualBlock,Nat.sub_zero,child,pow_zero,one_mul,zero_add] using!
    (hh s).trans (hh t).symm

omit [NeZero h] [NeZero r] in
theorem same_exact (hr : r.Prime) (he : N = h*r^2) (hc : r.Coprime h)
    (hs : IsSpectralPair N A B) (b : ZMod N) :
    (rectangle (fiber B (r^2) b) A r 2 h 0 0) = (B.card : ℂ) • 1 := by
  ext x y
  have hz := (block_iff hr he (by decide : 0 ≤ 2) x.val y.val).mpr
    ((mem_filter.mp x.property).2.trans (mem_filter.mp y.property).2.symm)
  rw [Matrix.smul_apply,Matrix.one_apply,rectangle,Matrix.of_apply,piece,ite_eq_left hz,
    pow_zero,fiber_one]
  by_cases hh : x = y
  · subst y; simp [hs.2.1]
  rw [ite_eq_right hh,smul_zero]
  have hh' := hs.2.2 _ (mem_filter.mp x.property).1 _ (mem_filter.mp y.property).1
    (show x.val ≠ y.val from fun e => hh (Subtype.ext e))
  rw [pow_zero,one_smul] at hz
  simpa only [one_smul,hz,add_zero] using
    vanish_twist hr he hc (by decide) hr.not_dvd_one hh'

omit [NeZero h] in
theorem dual_total (hr : r.Prime) (he : N = h*r^2) (hc : r.Coprime h)
    (hs : IsSpectralPair N A B) (b : ZMod N) :
    (∑ z : ZMod r, dualBlock h A B b z) = (B.card : ℂ) • 1 := by
  have h := rectangle_sum (A := B) (B := A) hr he (by decide : 0 < 2) b 0
  simpa only [dualBlock,Nat.sub_zero,child,pow_zero,one_mul,zero_add] using!
    h.trans (same_exact hr he hc hs b)

omit [NeZero r] in
theorem dual_factor (hr : r.Prime) (he : N = h*r^2) (A B : Finset (ZMod N))
    (a b : ZMod N) :
    let U := fiber A r a
    let V := fiber B (r^2) b
    let W := strip h U V
    rectangle U B r 2 h 2 b = W * Wᴴ ∧
    rectangle V A r 2 h 1 a = (Wᴴ * W)ᵀ := by
  intro U V W
  constructor
  · have hi := rectangle_factor (A := A) (B := B) hr he (by decide : 1 < 2) a b
    dsimp only at hi
    rw [show r^(2-1) = r from pow_one r] at hi
    exact hi
  · have hi := rectangle_factor (A := B) (B := A) hr he (by decide : 0 < 2) b a
    dsimp only at hi
    rw [Nat.sub_zero,show r^(0+1) = r from pow_one r] at hi
    have hw : strip h V U = Wᵀ := by
      ext x y
      exact charPair_comm _ _
    have h1 : rectangle V A r 2 h 1 a = strip h V U * (strip h V U)ᴴ := hi
    rw [h1,hw,Matrix.transpose_mul]
    rfl

theorem dual_not_equal (hr : r.Prime) (he : N = h*r^2) (hc : r.Coprime h)
    (hs : IsSpectralPair N A B) (a b : ZMod N)
    {E : Matrix (fiber A r a) (fiber A r a) ℂ} (hne : E ≠ 0)
    (heig : rectangle (fiber A r a) B r 2 h 2 b * E = (A.card : ℂ) • E) :
    ¬ ∀ s t : ZMod r, dualBlock h A B b s = dualBlock h A B b t := by
  intro hall
  let U := fiber A r a
  let V := fiber B (r^2) b
  let W := strip h U V
  have hd : r ∣ N := (dvd_pow_self r (by decide : 2 ≠ 0)).trans
    (show r^2 ∣ N by rw [he]; exact dvd_mul_left ..)
  have hb : dualBlock h A B b (red r a) = rectangle V A r 2 h 1 a := by
    have hf : fiber A (r^1) ((red r a).val : ZMod N) = fiber A (r^1) a := by
      rw [pow_one]
      simp only [fiber,red_cast hd,ZMod.natCast_zmod_val]
    simp only [dualBlock,V,rectangle,piece,hf]
  have htot := dual_total hr he hc hs b
  simp only [fun s => hall s (red r a),sum_const,card_univ,ZMod.card,← Nat.cast_smul_eq_nsmul ℂ,
    hb,← hs.2.1] at htot
  obtain ⟨h1,h2⟩ := dual_factor hr he A B a b
  have hg : (r : ℂ) • (Wᴴ * W) = (A.card : ℂ) • 1 := by
    rw [h2] at htot
    simpa only [Matrix.transpose_smul,Matrix.transpose_transpose,Matrix.transpose_one] using!
      congrArg Matrix.transpose htot
  have hw : Wᴴ * E ≠ 0 := by
    intro hz
    rw [h1,Matrix.mul_assoc] at heig
    change W * (Wᴴ * E) = _ at heig
    rw [hz,Matrix.mul_zero] at heig
    exact hne ((smul_eq_zero.mp heig.symm).resolve_left
      (Nat.cast_ne_zero.mpr (card_pos.mpr hs.1).ne'))
  have he' : (Wᴴ * W) * (Wᴴ * E) = (A.card : ℂ) • (Wᴴ * E) := by
    rw [h1,Matrix.mul_assoc] at heig
    rw [Matrix.mul_assoc,show W * (Wᴴ * E) = (A.card : ℂ) • E from heig, Matrix.mul_smul]
  have hh := congrArg (· * (Wᴴ * E)) hg
  rw [Matrix.smul_mul,Matrix.smul_mul,Matrix.one_mul,he',smul_smul] at hh
  have hh' := smul_left_injective ℂ hw hh
  have hr1 := mul_right_cancel₀ (Nat.cast_ne_zero.mpr (card_pos.mpr hs.1).ne')
    (hh'.trans (one_mul _).symm)
  exact hr.ne_one (by exact_mod_cast hr1)

end Independent
