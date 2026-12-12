module
public import Fuglede.FullHit

/-! A set in a fixed low class shortens the ambient Fourier matrix. -/
@[expose] public section
namespace Independent
open Matrix Finset FugledeCyclic
open scoped MatrixOrder ComplexOrder

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {p q r h s m : ℕ} [NeZero h] [NeZero r]

omit [Fintype ι] in
theorem complete_atoms (f : ι → ZMod h) (hf : Function.Injective f) :
    (∑ z : ZMod h, atomGram f z) = (h : ℂ) • 1 := by
  ext i j
  rw [Matrix.sum_apply,Matrix.smul_apply,Matrix.one_apply]
  by_cases h : i = j
  · subst j; simp [atomGram,ZMod.card]
  rw [ite_eq_right h,smul_zero]
  exact charPair_sum _ (sub_ne_zero.mpr (hf.ne h))

theorem fixed_bound (_hp : p.Prime) (he : h = p*s)
    (f : ι → ZMod h) (hf : Function.Injective f) (hconst : ∀ x y, red p (f x) = red p (f y))
    (V : Finset (ZMod h)) (hi : Set.InjOn (red (N := h) s) ↑V) :
    (p : ℂ) • (∑ z ∈ V, atomGram f z) ≤ (h : ℂ) • 1 := by
  have : NeZero s := ⟨right_ne_zero_of_mul (he ▸ NeZero.ne h : p*s ≠ 0)⟩
  let T := fun a => ∑ z : ZMod h with red s z = a, atomGram f z
  have ht (a : ZMod h) : T (red s a) = (p : ℂ) • atomGram f a := by
    have hh (z) (hz : z ∈ fiber univ s a) : atomGram f z = atomGram f a := by
      ext x y
      have hd := (order_dvd_iff_modEq (x := f x) (y := f y) (NeZero.pos s)
        (he.trans (mul_comm ..))).mpr ((red_eq_iff ..).mp (hconst x y))
      exact eq_char_of_red hd (mem_filter.mp hz).2
    change (∑ z ∈ fiber univ s a, atomGram f z) = _
    rw [sum_congr rfl hh,sum_const,box_size he,Nat.cast_smul_eq_nsmul]
  have hsum : ∑ i, T i = (h : ℂ) • 1 :=
    (sum_fiberwise univ (red s) (atomGram f)).trans (complete_atoms f hf)
  have hh := sum_le_sum_of_subset_of_nonneg (subset_univ (V.image (red s))) (f := T)
    (fun i _ _ => sum_nonneg fun z _ => (atom_psd f z).nonneg)
  rw [hsum,sum_image hi] at hh
  simpa only [ht,Finset.smul_sum] using hh

def Witness (m : ℕ) (f : ι → ZMod h) (V : Finset (ZMod h)) : Prop :=
  ∃ E : Matrix ι ι ℂ, E ≠ 0 ∧ (∑ z ∈ V, atomGram f z) * E = (m : ℂ) • E

theorem not_fixed_of_witness (hp : p.Prime) (he : h = p*s) (hlt : h < p*m)
    (f : ι → ZMod h) (hf : Function.Injective f) (hconst : ∀ x y, red p (f x) = red p (f y))
    (V : Finset (ZMod h)) (hi : Set.InjOn (red (N := h) s) ↑V) (hw : Witness m f V) :
    False := by
  obtain ⟨E,hE,heig⟩ := hw
  apply hE
  apply strict_test _ E hlt (fixed_bound hp he f hf hconst V hi)
  intro i j _
  rw [Matrix.smul_mul,heig,smul_smul,Nat.cast_mul,Matrix.smul_apply,smul_eq_mul]

variable {N : ℕ} [NeZero N] {A B : Finset (ZMod N)}

theorem dual_witness (g : Gap3 p q r) (hh : h = (p*q)^2) (he : N = h*r^2)
    (hs : IsSpectralPair N A B) (hk : A.card = p*q*r) (ha : Low r A)
    (a b : ZMod N)
    {E : Matrix (fiber A r a) (fiber A r a) ℂ} (hne : E ≠ 0)
    (heig : rectangle (fiber A r a) B r 2 h 2 b * E = (A.card : ℂ) • E) :
    Witness A.card (fun z : fiber B (r^2) b => red h z.val) (rows h A (0 : ZMod r)) := by
  have hc : r.Coprime h := hh.symm ▸ g.cop.pow_right 2
  have hl := not_both_low g (he.trans (by rw [hh])) hk hs ha
  have hin := low_inj g.hr he hc hs hl
  let V := fiber B (r^2) b
  let D := fun t : ZMod r => dualBlock h A B b t
  have hz := dual_relation g.hr he hc hs b
  have hle := (dual_total g.hr he hc hs b).le
  have hp (t) : (D t).PosSemidef := by
    unfold D
    rw [dual_atom g.hr he hc hs hl]
    exact Matrix.nonneg_iff_posSemidef.mp (sum_nonneg fun z _ => (atom_psd _ z).nonneg)
  have ht (t) : (D t).trace = (↑(V.card * (p*q)) : ℂ) := by
    unfold D
    rw [dual_atom g.hr he hc hs hl]
    have hcard : (rows h A t).card = p*q := by
      unfold rows
      rw [card_image_of_injOn (hin _),low_card g.hr he hc hk ha]
    simp [Matrix.trace,Matrix.sum_apply,atomGram,V,hcard]
  have hne' := dual_not_equal g.hr he hc hs a b hne heig
  obtain ⟨W,hW,hhW,_⟩ := top_witness (by rw [ZMod.card]; exact g.hq.two_le.trans_lt g.hqr)
    D B.card hp hle hz (fun i j => (ht i).trans (ht j).symm) hne' 0
  refine ⟨W,hW,?_⟩
  rw [← dual_atom g.hr he hc hs hl,hs.2.1]
  exact hhW

end Independent
