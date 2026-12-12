module
public import Fuglede.DualBlock

/-! Every exceptional low/high block forces both families to have many private points. -/
@[expose] public section
namespace Independent
open Matrix Finset FugledeCyclic
open scoped MatrixOrder ComplexOrder

variable {N h p q r : ℕ} [NeZero N] [NeZero h] [NeZero r]
variable {A B : Finset (ZMod N)}

def Many (F : ZMod r → Finset (ZMod h)) (n : ℕ) : Prop :=
  (∀ t, (F t).card ≤ n) ∧ ∀ t, r ≤ (exclusive F t).card

theorem reciprocal (g : Gap3 p q r) (hh : h = (p*q)^2) (he : N = h*r^2)
    (hs : IsSpectralPair N A B) (hk : A.card = p*q*r) (ha : Low r A) (hb : High r B)
    (a w : ZMod N)
    (hm : ¬ ∀ s t : ZMod r, compress h A B a w s = compress h A B a w t) :
    Many (rows h A (r := r)) (p*q) ∧ Many (cols h B w (r := r)) (p*q) ∧
    (∀ t : ZMod r, ∃ E : Matrix (fiber A r a) (fiber A r a) ℂ,
      E ≠ 0 ∧ compress h A B a w t * E = (A.card : ℂ) • E ∧
      ∀ s : ZMod r, s ≠ t → compress h A B a w s * E = 0) := by
  let X := rows h A (r := r)
  let Y := cols h B w (r := r)
  let U := fiber A r a
  let D := fun z : ZMod r => compress h A B a w z
  let f := fun x : U => red h x.val
  have hc : r.Coprime h := hh.symm ▸ g.cop.pow_right 2
  have hlow := not_both_low g (he.trans (by rw [hh])) hk hs ha
  have hin := low_inj g.hr he hc hs hlow
  have hx (i : ZMod r) : (X i).card = p*q := by
    unfold X rows
    rw [card_image_of_injOn (hin _),low_card g.hr he hc hk ha]
  have hy (i : ZMod r) : (Y i).card ≤ p*q := by
    unfold Y cols slice
    rw [card_image_of_injOn (exact_inj he hc B _)]
    apply Nat.le_of_mul_le_mul_left _ g.hr.pos
    rw [← slice_eq g.hr he hc hb w i, mul_comm r (p*q),← hk,hs.2.1]
    exact card_le_card (filter_subset ..)
  have hsize : Fintype.card U = p*q := by
    rw [Fintype.card_coe]; exact low_card g.hr he hc hk ha a
  have ht (z z' : ZMod r) : (D z).trace = (D z').trace := by
    have hh' := Nat.eq_of_mul_eq_mul_left g.hr.pos ((slice_eq g.hr he hc hb w z).symm.trans
      (slice_eq g.hr he hc hb w z'))
    unfold D compress
    rw [slice_trace,slice_trace,hh']
  have hle := compress_le g.hr he hc hs a w
  have hr2 : 2 < Fintype.card (ZMod r) := by rw [ZMod.card]; exact g.hq.two_le.trans_lt g.hqr
  have huniq (i : ZMod r) : r ≤ (exclusive Y i).card := by
    apply exclusive_bound Y f hr2 (by rw [hsize]; exact Nat.mul_pos g.hp.pos g.hq.pos)
      D A.card (by rw [hsize,hk,mul_comm r (p*q)]) (compress_sum he hc A B a w)
      hle (compress_difference g.hr he hc hs a w) ht hm
  have hwit := top_witness hr2 D A.card (compress_pos he hc A B a w)
    hle (compress_difference g.hr he hc hs a w) ht hm
  refine ⟨⟨fun i => (hx i).le,?_⟩,⟨hy,huniq⟩,hwit⟩
  let b := child r w (0 : ZMod r)
  let V := fiber B (r^2) b
  let G := fun z : ZMod r => dualBlock h A B b z
  let f' := fun z : V => red h z.val
  obtain ⟨E,hE,hE',_⟩ := hwit 0
  have hne := dual_not_equal g.hr he hc hs a b hE hE'
  have hv : (Y 0).card = Fintype.card V := by
    rw [Fintype.card_coe]
    exact card_image_of_injOn (exact_inj he hc B b)
  have hV : 0 < Fintype.card V :=
    ((g.hr.pos.trans_le (huniq 0)).trans_le (card_le_card (filter_subset ..))).trans_eq hv
  have hlim : r*Fintype.card V ≤ B.card := by
    rw [← hs.2.1,hk,← hv,mul_comm r]
    exact Nat.mul_le_mul_right _ (hy 0)
  have htr (i l : ZMod r) : (G i).trace = (G l).trace := by
    have hh' (s : ZMod r) : (G s).trace = (↑(V.card * (X s).card) : ℂ) := by
      rw [show G s = ∑ z ∈ X s, atomGram f' z from dual_atom g.hr he hc hs hlow b s]
      simp [V,Matrix.trace,Matrix.sum_apply,atomGram]
    rw [hh',hh',hx,hx]
  intro t
  exact exclusive_bound X f' hr2 hV G B.card hlim (dual_atom g.hr he hc hs hlow b)
    (dual_total g.hr he hc hs b).le (dual_relation g.hr he hc hs b) htr hne t

end Independent
