module
public import Fuglede.MultiResidual
public import Fuglede.CubicTrace

@[expose] public section
namespace Cofactor.Cubic
open Independent FugledeCyclic Finset Matrix
open scoped ComplexOrder MatrixOrder
variable {N h r n i j k c : ℕ} [NeZero N] [NeZero h] [NeZero r]
variable {A B : Finset (ZMod N)} {x y : ZMod N}

omit [NeZero N] [NeZero h] [NeZero r] in
theorem pow_dvd {l : ℕ} (he : N = h*r^n) (hl : l ≤ n) : r^l ∣ N := by
  rw [he]; exact dvd_mul_of_dvd_right (pow_dvd_pow _ hl) _

omit [NeZero r] in
theorem split_equal (hr : r.Prime) (he : N = h*r^n) (hc : r.Coprime h)
    (hij : i+j+1=n) (hs : IsSpectralPair N A B)
    (hx : x ∈ A) (hy : y ∈ A) (h0 : red (r^i) x = red (r^i) y)
    (h1 : red (r^(i+1)) x ≠ red (r^(i+1)) y)
    {b b' : ZMod N} (hbb : red (r^j) b = red (r^j) b') :
    gram h (fiber B (r^(j+1)) b) x y = gram h (fiber B (r^(j+1)) b') x y := by
  have hv : r^(j+1) • (h • (x-y)) = 0 := by
    rw [block_iff hr he (by omega),show n-(j+1) = i by omega]; exact h0
  have hu : r^j • (h • (x-y)) ≠ 0 := by
    rw [ne_eq,block_iff hr he (by omega),show n-j=i+1 by omega]; exact h1
  obtain ⟨l,_,ho⟩ := (Nat.dvd_prime_pow hr).mp
    (addOrderOf_dvd_iff_nsmul_eq_zero.mpr hv)
  have hle := (Nat.pow_dvd_pow_iff_le_right hr.one_lt).mp
    (ho ▸ addOrderOf_dvd_iff_nsmul_eq_zero.mpr hv : r^l ∣ r^(j+1))
  have hgt : ¬l ≤ j := fun e => hu (addOrderOf_dvd_iff_nsmul_eq_zero.mp
    (ho.symm ▸ (pow_dvd_pow r e)))
  have ho' : addOrderOf (h • (x-y)) = r*r^j := by rw [ho,show l = j+1 by omega,pow_succ']
  have hne : x ≠ y := fun e => h1 (congrArg _ e)
  have ht := weighted_child hr he hc (by omega) (hs.symm.2.2 x hx y hy hne) ho' hbb
  simpa only [← pow_succ',charPair_red (he.trans (mul_comm ..)),
    red_sub (show h ∣ N from ⟨_,he⟩),gram] using ht

theorem Link.full (hr : r.Prime) (he : N = h*r^n) (hc : r.Coprime h)
    (hij : i+j+1=n) (hs : IsSpectralPair N A B) (hl : Link h r i j A B) :
    ∃ b : ZMod N, ∀ t : ZMod r, 0 < (fiber B (r^(j+1)) (child (r^j) b t)).card := by
  obtain ⟨x,hx,y,hy,h0,h1,b,hb⟩ := hl
  have hd : r^j*r ∣ N := by rw [← pow_succ]; exact pow_dvd he (by omega)
  have hv : r^j ∣ N := pow_dvd he (by omega)
  have : NeZero (r^j) := ⟨pow_ne_zero _ hr.ne_zero⟩
  refine ⟨b,fun t => ?_⟩
  by_contra! ht
  apply hb
  have hu := card_eq_zero.mp (Nat.eq_zero_of_le_zero ht)
  have heq (s : ZMod r) : gram h (fiber B (r^(j+1)) (child (r^j) b s)) x y = 0 := by
    rw [split_equal hr he hc hij hs hx hy h0 h1
      ((child_red hv b s).trans (child_red hv b t).symm),hu,gram,sum_empty]
  unfold gram
  rw [← fiber_children hd (pow_pos hr.pos _) b,← pow_succ]
  exact sum_eq_zero fun s _ => heq s

omit [NeZero h] [NeZero r] in
theorem parent_cut (hr : r.Prime) (he : N = h*r^n) (hc : r.Coprime h)
    (hn : 0 < n) (hij : i+j=n) (hs : IsSpectralPair N A B) (a b : ZMod N) :
    A.card ∣ (fiber A (r^i) a).card * (fiber B (r^j) b).card := by
  have hn := cut_dvd hr he hc hn (show j ≤ n by omega) hs.symm b a
  rwa [show n-j=i by omega] at hn

theorem child_congr (hr : r.Prime) (hr2 : 2 < r) (he : N = h*r^n) (hc : r.Coprime h)
    (hj : j < n) (hs : IsSpectralPair N A B) (a b : ZMod N) (s : ZMod r) :
    let u := (fiber A (r^(n-j)) a).card
    u*(fiber B (r^(j+1)) (child (r^j) b s)).card ≡
      u*(fiber B (r^(j+1)) b).card [MOD A.card] := by
  intro u
  let U := fiber A (r^(n-j)) a
  let D := fun z : ZMod r => rectangle U B r n h (j+1) (child (r^j) b z)
  have hp (z) : (D z).PosSemidef := by
    unfold D U
    rw [rectangle_factor hr he hj]
    exact posSemidef_self_mul_conjTranspose _
  have hle : (∑ z, D z) ≤ (A.card : ℂ) • (1 : Matrix U U ℂ) := by
    apply projection_le (Matrix.nonneg_iff_posSemidef.mp (sum_nonneg fun z _ => (hp z).nonneg))
      (card_pos.mpr hs.1).ne'
    have hsum : ∑ z, D z = rectangle U B r n h j b := rectangle_sum hr he hj a b
    rw [hsum]
    exact rectangle_sq hr he hc (by omega) hj.le hs a b
  have hz (v w) : (A.card : ℂ) • D v - D v * D v = (A.card : ℂ) • D w - D w * D w :=
    (rectangle_difference hr he hc hj hs a b v).trans
      (rectangle_difference hr he hc hj hs a b w).symm
  have ht (z) : (D z).trace = (↑(u*(fiber B (r^(j+1)) (child (r^j) b z)).card) : ℂ) := by
    simp [D,Matrix.trace,rectangle,piece,U,u]
  simpa only [child_zero] using defect_congr (by rw [ZMod.card]; exact hr2) D
    (card_pos.mpr hs.1).ne' hp hle hz s 0 (ht s) (ht 0)

theorem child_cut (hr : r.Prime) (hr2 : 2 < r) (he : N = h*r^n) (hc : r.Coprime h)
    (hij : i+j+1=n) (hs : IsSpectralPair N A B) (hk : A.card = c*r) (a b : ZMod N) :
    c ∣ (fiber A (r^(i+1)) a).card * (fiber B (r^(j+1)) b).card := by
  let u := (fiber A (r^(i+1)) a).card
  let f := fun s : ZMod r => u*(fiber B (r^(j+1)) (child (r^j) b s)).card
  let v := u*(fiber B (r^(j+1)) b).card
  have ht (s) : (↑(f s) : ZMod A.card) = ↑v := by
    rw [ZMod.natCast_eq_natCast_iff]
    have hu := child_congr hr hr2 he hc (show j < n by omega) hs a b s
    dsimp only at hu
    rw [show n-j = i+1 by omega] at hu
    exact hu
  have hd : r^j*r ∣ N := by rw [← pow_succ]; exact pow_dvd he (by omega)
  have hsum : A.card ∣ ∑ s, f s := by
    unfold f
    rw [← mul_sum,fiber_counts hd]
    exact parent_cut hr he hc (by omega) (show i+1+j=n by omega) hs a b
  rw [← ZMod.natCast_eq_zero_iff,Nat.cast_sum] at hsum
  simp only [ht,sum_const,card_univ,ZMod.card,nsmul_eq_mul] at hsum
  have hdiv : A.card ∣ v*r := (ZMod.natCast_eq_zero_iff ..).mp (by
    rw [Nat.cast_mul,mul_comm]; exact hsum)
  rw [hk] at hdiv
  exact Nat.dvd_of_mul_dvd_mul_right hr.pos hdiv

end Cofactor.Cubic
