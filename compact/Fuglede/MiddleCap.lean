module
public import Fuglede.MiddleOrth

/-! Uniform upper bound on rows after selecting one q digit.
The q-coordinate is removed only in inner products at equal r-residue. -/
@[expose] public section
namespace Fuglede.Middle
open Finset Independent Cofactor.Cubic FugledeCyclic
variable {N h p q r a b i j k l : ℕ} [NeZero N] [NeZero h] [NeZero q]
variable {A B S : Finset (ZMod N)}

omit [NeZero h] [NeZero q] in
theorem capacity (g : Setup N h p q r a b)
    (hm : B.card = p*r*q)
    (ho : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → red r x = red r y → coeff B (q^b • (x-y)) = 0) :
    S.card ≤ p*r := by
  have : NeZero r := ⟨g.hr.ne_zero⟩
  have he : N = p^a*(r*q^b) := by rw [g.he,g.hh,mul_assoc]
  have hd : p^a ∣ N := ⟨_,he⟩
  let J := pureZeroLevels N p a B
  have hj : J.card ≤ 1 := by
    by_contra! hh
    have hp2 : p^2 ∣ B.card := (pow_dvd_pow p hh).trans (pureZeroLevels_dvd g.hp hd B)
    rw [pow_two,hm,mul_assoc] at hp2
    exact g.hp.coprime_iff_not_dvd.mp (g.pr.mul_right g.pq)
      (Nat.dvd_of_mul_dvd_mul_left g.hp.pos hp2)
  let f : S → (J → Fin p) × ZMod r :=
    fun x => (digitCode g.hp.pos a J (q^b • x.val).val,red r x.val)
  have hi : Function.Injective f := by
    intro x y hxy
    apply Subtype.ext
    by_contra hn
    have hr : red r x.val = red r y.val := congrArg Prod.snd hxy
    have hzero := ho x.val x.property y.val y.property hn hr
    obtain ⟨u,hu,hu'⟩ := (Nat.dvd_prime_pow g.hp).mp (pure_difference g hr)
    have hu0 : 0 < u := by
      by_contra! h
      have hz := addOrderOf_dvd_iff_nsmul_eq_zero.mp (dvd_of_eq hu')
      rw [Nat.eq_zero_of_le_zero h,pow_zero,one_smul] at hz
      rw [hz] at hzero
      simp only [coeff,charPair_zero,sum_const,nsmul_eq_mul,mul_one,hm] at hzero
      exact (Nat.cast_ne_zero.mpr (Nat.mul_pos (Nat.mul_pos g.hp.pos g.hr.pos) g.hq.pos).ne'
        : (↑(p*r*q) : ℂ) ≠ 0) hzero
    have hj' : u ∈ Icc 1 a := mem_Icc.mpr ⟨hu0,hu⟩
    have hmem : u ∈ J := (pureZero_iff hd hj' hu').mpr hzero
    rw [smul_sub] at hu'
    exact diff_digit g.hp he (g.pr.mul_right (g.pq.pow_right _)) hj' hu'
      (congrArg Fin.val (congrFun (congrArg Prod.fst hxy) ⟨u,hmem⟩))
  have hle : S.card ≤ p^J.card*r := by
    simpa only [Fintype.card_coe,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,ZMod.card]
      using Fintype.card_le_of_injective f hi
  exact hle.trans (Nat.mul_le_mul_right r (by simpa using Nat.pow_le_pow_right g.hp.pos hj))

theorem first_forbidden (g : Setup N h p q r a b) (hs : IsSpectralPair N A B)
    (hm : A.card = p*r*q) (hij : i+j+1=b) (hkl : k+l+1=b)
    (hi : Link h q i j A B) (hk : Link h q k l A B)
    (ha : ∀ x, q ∣ (fiber A (q^(i+1)) x).card)
    (bounds : ∀ s d, s+d+1=b → Link h q s d A B → i ≤ s ∧ s ≤ k) : False := by
  have hnd := g.hq.coprime_iff_not_dvd.mp (g.pq.symm.mul_right g.qr)
  have hlt (t : ZMod q) : (part A q i t).card < p*r := by
    have hcap := capacity (S := part A q i t) g (hs.2.1.symm.trans hm)
      (fun _ hx _ hy => selected_orth g hs hm hij hkl hi hk ha bounds hx hy)
    exact hcap.lt_of_ne fun he => hnd (he ▸ part_dvd
      (pow_dvd g.he (by omega : i+1 ≤ b)) ha t)
  have hsum := sum_lt_sum_of_nonempty (s := univ) univ_nonempty fun t _ => hlt t
  rw [parts_sum,hm,sum_const,card_univ,ZMod.card,smul_eq_mul,mul_comm q] at hsum
  exact lt_irrefl _ hsum

end Fuglede.Middle
