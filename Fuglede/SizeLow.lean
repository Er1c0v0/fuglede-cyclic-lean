module
public import Fuglede.SizeChoice

/-! Modulo-r congruences for the low counts, even when the cardinality
has additional prime factors. -/
@[expose] public section
namespace Independent.Sizes
open Finset FugledeCyclic Matrix
open scoped MatrixOrder ComplexOrder
variable {N h c r q K : ℕ} [NeZero N] [NeZero h] [NeZero r] {A B : Finset (ZMod N)}

def lowSet (A : Finset (ZMod N)) (i : ZMod r) := A.filter (fun z => red r z = i)

omit [NeZero h] in
theorem lowSet_eq (hd : r ∣ N) (A : Finset (ZMod N)) (i : ZMod r) :
    lowSet A i = fiber A r (i.val : ZMod N) := by
  simp only [lowSet,fiber,red_cast hd,ZMod.natCast_zmod_val]

omit [NeZero h] in
theorem uniform_of_counts (g : Parameters h c r) (he : N = h*r^2)
    (hc : ∀ i j : ZMod r, (lowSet B i).card = (lowSet B j).card) : Low r B := by
  have hd : r^2 ∣ N := by rw [he]; exact dvd_mul_left ..
  apply uniform_zero (j := 0) g.hr hd (by decide)
  intro w
  have hh : ∑ i : ZMod r, (lowSet B i).card = B.card :=
    (card_eq_sum_card_fiberwise (f := red r) (t := univ) (by intro _ _; simp)).symm
  simp only [fun i => hc i (red r w),sum_const,card_univ,ZMod.card,smul_eq_mul] at hh
  rw [pow_zero,fiber_one,pow_one]
  exact hh.symm

theorem mod_r_low (g : Parameters h c r) (he : N = h*r^2)
    (hs : IsSpectralPair N A B) (hk : A.card = c*r) (hu : High r A)
    (hl : ¬ Low r A) (i j : ZMod r) :
    (lowSet B i).card ≡ (lowSet B j).card [MOD r] := by
  have hd : r^2 ∣ N := by rw [he]; exact dvd_mul_left ..
  have hd' := (dvd_pow_self r (by decide : 2 ≠ 0)).trans hd
  have hex : ∃ a, ¬r ∣ (fiber A (r^2) a).card := by
    by_contra! h
    have hh := prefix_dvd g.hr he g.hc (le_refl 2) {2}
      (singleton_subset_iff.mpr hu) (by intro l hl; rw [mem_singleton.mp hl]) h
    rw [card_singleton,pow_one,hk] at hh
    exact g.hr.coprime_iff_not_dvd.mp g.hrc (Nat.dvd_of_mul_dvd_mul_right g.hr.pos hh)
  obtain ⟨a,ha⟩ := hex
  let D := fun t : ZMod r => dualBlock h B A a t
  let U := fiber A (r^2) a
  have hp (t) : (D t).PosSemidef := by
    unfold D
    rw [dual_atom g.hr he g.hc hs.symm hl]
    exact Matrix.nonneg_iff_posSemidef.mp (sum_nonneg fun z _ => (atom_psd _ z).nonneg)
  have ht (t) : (D t).trace = (↑(U.card * (lowSet B t).card) : ℂ) := by
    unfold D
    rw [dual_atom g.hr he g.hc hs.symm hl]
    have hcard : (rows h B t).card = (lowSet B t).card := by
      unfold rows
      rw [card_image_of_injOn (low_inj g.hr he g.hc hs.symm hl _),lowSet_eq hd']
    simp [Matrix.trace,Matrix.sum_apply,atomGram,U,hcard]
  have hh := defect_congr (by rw [ZMod.card]; exact g.hr2) D (card_pos.mpr hs.1).ne' hp
    (dual_total g.hr he g.hc hs.symm a).le (dual_relation g.hr he g.hc hs.symm a) i j (ht i) (ht j)
  exact Nat.ModEq.cancel_left_of_coprime (g.hr.coprime_iff_not_dvd.mpr ha).gcd_eq_one
    (hh.of_dvd (by rw [hk]; exact dvd_mul_left ..))

theorem mod_q_low (g : Parameters h c r) (he : N = h*r^2)
    (hs : IsSpectralPair N A B) (hk : A.card = c*r)
    (ha : ¬ Low r A) (hb : ¬Low r B) (hf : Free h r A B)
    (hq : q.Prime) (hh : h = q^2*K) (hcop : q.Coprime K)
    (hne : ¬q^2 ∣ c*r) (hlarge : q*K < c*r) (i j : ZMod r) :
    (lowSet B i).card ≡ (lowSet B j).card [MOD q] := by
  have hd := (dvd_pow_self r (by decide : 2 ≠ 0)).trans
    (show r^2 ∣ N by rw [he]; exact dvd_mul_left ..)
  have hi := hf.inj g.hr he g.hc hs hb
  have hqt : ∃ x ∈ A, ∃ y ∈ A, red (r^2) x ≠ red (r^2) y ∧
      ∃ l, addOrderOf (red h x - red h y) = q^(l+1) := by
    by_contra! hm
    have ht : A.card ≤ q*K := by
      apply cap hq he hh hcop hs.symm.1 (by rwa [← hs.2.1,hk]) hi
      intro x hx y hy hxy hdiv
      apply unphase_exact g.hr he g.hc hs hx hy hxy
      by_contra hn
      obtain ⟨l,_,hl⟩ := (Nat.dvd_prime_pow hq).mp hdiv
      cases l with
      | zero =>
        rw [pow_zero] at hl
        have hu := addOrderOf_dvd_iff_nsmul_eq_zero.mp (dvd_of_eq hl)
        rw [one_smul,sub_eq_zero] at hu
        exact hxy (hi hx hy hu)
      | succ l => exact hm x hx y hy hn l hl
    exact hlarge.not_ge (hk.ge.trans ht)
  obtain ⟨x,hx,y,hy,hxy,l,ho⟩ := hqt
  have hj := low_inj g.hr he g.hc hs.symm ha
  rw [lowSet_eq hd,lowSet_eq hd,← card_image_of_injOn (hj (i.val : ZMod N)),
    ← card_image_of_injOn (hj (j.val : ZMod N))]
  apply prime_mod hq ho
  rw [coeff,coeff,sum_image (hj _),sum_image (hj _)]
  exact cross_free g.hr he g.hc hs hf hx hy hxy _ _

theorem bound_low (g : Parameters h c r) (he : N = h*r^2)
    (hs : IsSpectralPair N A B) (hk : A.card = c*r)
    (ha : ¬ Low r A) (hf : Free h r A B)
    (hq : q.Prime) (hh : h = q^2*K) (hcop : q.Coprime K)
    (hne : ¬q^2 ∣ c*r) (i : ZMod r) : (lowSet B i).card ≤ q*K := by
  have hd := (dvd_pow_self r (by decide : 2 ≠ 0)).trans
    (show r^2 ∣ N by rw [he]; exact dvd_mul_left ..)
  rw [lowSet_eq hd]
  apply cap hq he hh hcop hs.1 (by rwa [hk]) (low_inj g.hr he g.hc hs.symm ha _)
  exact fun x hx y hy hxy _ => unphase_free g.hr he g.hc hs hf _ x hx y hy hxy

end Independent.Sizes
