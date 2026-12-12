module
public import Fuglede.MultiResidual
public import Fuglede.Case210Both

/-! The top eigenvalue propagates to every row label. -/
@[expose] public section
namespace Independent.Case210
open Finset FugledeCyclic Sizes Matrix
open scoped MatrixOrder ComplexOrder
variable {N h p q r t c : ℕ} [NeZero N] [NeZero h] [NeZero r]
variable {A B : Finset (ZMod N)}

theorem unequal_from_dual (u : Parameters h c r) (he : N = h*r^2)
    (hs : IsSpectralPair N A B) (w : ZMod N) (i : ZMod r)
    {E : Matrix (fiber B (r^2) w) (fiber B (r^2) w) ℂ} (hne : E ≠ 0)
    (heig : dualBlock h A B w i * E = (B.card : ℂ) • E) :
    ¬ ∀ s t : ZMod r, compress h A B i.val w s = compress h A B i.val w t := by
  intro hall
  let a : ZMod N := i.val
  let U := fiber A r a
  let V := fiber B (r^2) w
  let W := strip h U V
  obtain ⟨h1,h2⟩ := dual_factor u.hr he A B a w
  change rectangle V A r 2 h 1 a * E = (B.card : ℂ) • E at heig
  rw [h2,← hs.2.1] at heig
  have he' : (Wᴴ * W) * Eᵀᴴ = (A.card : ℂ) • Eᵀᴴ := by
    simpa only [Matrix.transpose_mul,Matrix.transpose_transpose,Matrix.transpose_smul,
      Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,Matrix.conjTranspose_smul,
      star_natCast] using! congrArg (fun Z => Zᵀᴴ) heig
  have hne' : W * Eᵀᴴ ≠ 0 := by
    intro h
    rw [Matrix.mul_assoc,h,Matrix.mul_zero] at he'
    have hz := (smul_eq_zero.mp he'.symm).resolve_left
      (Nat.cast_ne_zero.mpr (card_pos.mpr hs.1).ne')
    exact hne (by simpa using congrArg (fun Z => Zᴴᵀ) hz)
  let Z := W * Eᵀᴴ
  let X := Z * Zᴴ
  have hn : X ≠ 0 := fun h => hne' (Matrix.self_mul_conjTranspose_eq_zero.mp h)
  have hx : (W * Wᴴ) * X = (A.card : ℂ) • X := by
    have hz : (W * Wᴴ) * Z = (A.card : ℂ) • Z := by
      unfold Z
      rw [Matrix.mul_assoc W Wᴴ,← Matrix.mul_assoc Wᴴ,he',Matrix.mul_smul]
    unfold X
    rw [← Matrix.mul_assoc,hz,Matrix.smul_mul]
  have hle := compress_le u.hr he u.hc hs a w
  change (∑ s : ZMod r, compress h A B i.val w s) ≤ (A.card : ℂ) • 1 at hle
  simp only [fun s => hall s 0,sum_const,card_univ,ZMod.card,← Nat.cast_smul_eq_nsmul ℂ,
    compress,child_zero] at hle
  change (r : ℂ) • rectangle U B r 2 h 2 w ≤ (A.card : ℂ) • 1 at hle
  rw [h1] at hle
  apply hn
  apply strict_test _ X (show A.card < r*A.card by
    simpa using Nat.mul_lt_mul_of_pos_right u.hr.one_lt (card_pos.mpr hs.1)) hle
  intro i j _
  rw [Matrix.smul_mul,hx,smul_smul,Nat.cast_mul,Matrix.smul_apply,smul_eq_mul]

theorem all_rows (u : Parameters h c r) (he : N = h*r^2)
    (hs : IsSpectralPair N A B) (hk : A.card = c*r) (ha : Low r A)
    (a w : ZMod N) {E : Matrix (fiber A r a) (fiber A r a) ℂ} (hne : E ≠ 0)
    (heig : rectangle (fiber A r a) B r 2 h 2 w * E = (A.card : ℂ) • E) :
    AllExceptional (c*r) (rows h A (r := r)) (cols h B w) := by
  let X := rows h A (r := r)
  let V := fiber B (r^2) w
  let D := fun z : ZMod r => dualBlock h A B w z
  have hbl := low_unique u he hs hk ha
  have hin := low_inj u.hr he u.hc hs hbl
  have hp (s) : (D s).PosSemidef := by
    unfold D
    rw [dual_atom u.hr he u.hc hs hbl]
    exact Matrix.nonneg_iff_posSemidef.mp (sum_nonneg fun z _ => (atom_psd _ z).nonneg)
  have ht (s) : (D s).trace = (↑(V.card*c) : ℂ) := by
    unfold D
    rw [dual_atom u.hr he u.hc hs hbl]
    have hcard : (rows h A s).card = c := by
      unfold rows
      rw [card_image_of_injOn (hin _),size_low u.hr he u.hc hk ha]
    simp [Matrix.trace,Matrix.sum_apply,atomGram,V,hcard]
  have hn := dual_not_equal u.hr he u.hc hs a w hne heig
  intro i
  obtain ⟨Z,hZ,hZ',_⟩ := top_witness (by rw [ZMod.card]; exact u.hr2)
    D B.card hp (dual_total u.hr he u.hc hs w).le (dual_relation u.hr he u.hc hs w)
    (fun i j => (ht i).trans (ht j).symm) hn i
  have hm := unequal_from_dual u he hs w i hZ hZ'
  let U := fiber A r (i.val : ZMod N)
  let f := fun x : U => red h x.val
  have h1 := (cross_families u.hr he u.hc hs hbl w).1
  have hfi : Function.Injective f := fun x y h => Subtype.ext (hin _ x.property y.property h)
  have hmem (x : U) : f x ∈ X i := mem_image_of_mem _ x.property
  have hsur (z) (hz : z ∈ X i) : ∃ x, f x = z := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    exact ⟨⟨x,hx⟩,rfl⟩
  have hD : Defect (c*r) (fun z : ZMod r => compress h A B (i.val : ZMod N) w z) := by
    rw [← hk]
    exact ⟨compress_le u.hr he u.hc hs _ w,compress_difference u.hr he u.hc hs _ w⟩
  exact exclusive_kernel h1 hfi hmem hsur (compress_entry he u.hc A B _ w) hD hm

theorem all_cols (u : Parameters h c r) (he : N = h*r^2)
    (hs : IsSpectralPair N A B) (hk : A.card = c*r) (ha : Low r A)
    (a w : ZMod N)
    (hw : ∀ t : ZMod r, ∃ E : Matrix (fiber A r a) (fiber A r a) ℂ,
      E ≠ 0 ∧ compress h A B a w t * E = (A.card : ℂ) • E ∧
      ∀ s : ZMod r, s ≠ t → compress h A B a w s * E = 0) :
    AllExceptional (c*r) (cols h B w (r := r)) (rows h A) := by
  intro i
  obtain ⟨E,hne,heig,_⟩ := hw i
  let Y := cols h B w (r := r)
  let b := child r w i
  let V := fiber B (r^2) b
  let D := fun z : ZMod r => dualBlock h A B b z
  let f := fun x : V => red h x.val
  have hbl := low_unique u he hs hk ha
  have h2 := (cross_families u.hr he u.hc hs hbl w).2
  have hin := exact_inj he u.hc B b
  have hfi : Function.Injective f := fun x y h => Subtype.ext (hin x.property y.property h)
  have hmem (x : V) : f x ∈ Y i := mem_image_of_mem _ x.property
  have hsur (z) (hz : z ∈ Y i) : ∃ x, f x = z := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    exact ⟨⟨x,hx⟩,rfl⟩
  have hD : Defect (c*r) D := by
    rw [← hk,hs.2.1]
    exact ⟨(dual_total u.hr he u.hc hs b).le,dual_relation u.hr he u.hc hs b⟩
  have he' (z : ZMod r) (x y : V) : D z x y = coeff (rows h A z) (f x - f y) := by
    unfold D
    rw [dual_atom u.hr he u.hc hs hbl,Matrix.sum_apply]
    rfl
  exact exclusive_kernel h2 hfi hmem hsur he' hD
    (dual_not_equal u.hr he u.hc hs a b hne heig)

end Independent.Case210
