module
public import Fuglede.MiddleGap

/-! A pair of rows in a selected layer and with equal r-residue is
orthogonal even after removing the entire q-coordinate. -/
@[expose] public section
namespace Fuglede.Middle
open Polynomial hiding coeff
open Finset Independent Cofactor.Cubic FugledeCyclic
variable {N h p q r a b i j k l d : ℕ} [NeZero N] [NeZero h] [NeZero q]
variable {A B : Finset (ZMod N)} {x y : ZMod N}

omit [NeZero h] [NeZero q] in
theorem count_from_equal {U V : Finset (ZMod N)} {z : ZMod N}
    (hp : p.Prime) (hd : addOrderOf z ∣ p^a) (he : coeff U z = coeff V z) :
    U.card ≡ V.card [MOD p] := by
  obtain ⟨e,_,ho⟩ := (Nat.dvd_prime_pow hp).mp hd
  cases e with
  | zero =>
    have hz := addOrderOf_dvd_iff_nsmul_eq_zero.mp (dvd_of_eq ho)
    rw [pow_zero,one_smul] at hz
    rw [hz] at he
    have heq : U.card = V.card := by
      simp only [coeff,charPair_zero,sum_const,nsmul_eq_mul,mul_one] at he
      exact_mod_cast he
    rw [heq]
  | succ e =>
    have : Fact p.Prime := ⟨hp⟩
    have hd' : cyclotomic (addOrderOf z) ℤ ∣ mask U - mask V := by
      have ht := std_primitive z
      have ho' : 0 < addOrderOf z := addOrderOf_pos z
      rw [coeff,coeff,← mask_apply,← mask_apply,← sub_eq_zero,← map_sub] at he
      rw [cyclotomic_eq_minpoly ht ho']
      exact minpoly.isIntegrallyClosed_dvd (ht.isIntegral ho') he
    rw [ho] at hd'
    have hv := map_dvd (evalRingHom (1 : ℤ)) hd'
    have hval : evalRingHom (1 : ℤ) (cyclotomic (p^(e+1)) ℤ) = (p : ℤ) :=
      eval_one_cyclotomic_prime_pow e
    have hmask (F : Finset (ZMod N)) : evalRingHom (1 : ℤ) (mask F) = (F.card : ℤ) := by
      simp [mask]
    rw [hval,map_sub,hmask,hmask] at hv
    exact Nat.ModEq.symm (Nat.modEq_iff_dvd.mpr hv)

omit [NeZero h] [NeZero q] in
theorem pure_difference (g : Setup N h p q r a b) (hr : red r x = red r y) :
    addOrderOf (q^b • (x-y)) ∣ p^a := by
  rw [addOrderOf_dvd_iff_nsmul_eq_zero,smul_smul,←addOrderOf_dvd_iff_nsmul_eq_zero]
  exact (order_dvd_iff_modEq (Nat.mul_pos (pow_pos g.hp.pos _) (pow_pos g.hq.pos _))
    (show N = p^a*q^b*r by rw [g.he,g.hh]; ac_rfl)).mpr ((red_eq_iff ..).mp hr)

omit [NeZero q] in
theorem gram_coeff (he : N = h*q^b) (U : Finset (ZMod N)) (x y : ZMod N) :
    gram h U x y = coeff U (q^b • (x-y)) := by
  simp only [gram,coeff,charPair_red (he.trans (mul_comm ..)),
    red_sub (show h ∣ N from ⟨_,he⟩)]

theorem selected_orth (g : Setup N h p q r a b) (hs : IsSpectralPair N A B)
    (hm : A.card = p*r*q) (hij : i+j+1=b) (hkl : k+l+1=b)
    (hi : Link h q i j A B) (hk : Link h q k l A B)
    (ha : ∀ x, q ∣ (fiber A (q^(i+1)) x).card)
    (bounds : ∀ s d, s+d+1=b → Link h q s d A B → i ≤ s ∧ s ≤ k)
    {t : ZMod q} (hx : x ∈ part A q i t) (hy : y ∈ part A q i t)
    (hne : x ≠ y) (hrr : red r x = red r y) : coeff B (q^b • (x-y)) = 0 := by
  obtain ⟨hx,hxt⟩ := mem_part.mp hx
  obtain ⟨hy,hyt⟩ := mem_part.mp hy
  rw [←gram_coeff g.he]
  by_cases hab : red (q^b) x = red (q^b) y
  · exact exact_zero g.hq g.he g.qh (by omega) hs hx hy hne hab
  obtain ⟨s,hsb,h0,h1⟩ := first_split hab
  let d := b-(s+1)
  have hsd : s+d+1=b := by unfold d; omega
  have hz (v : ZMod N) : gram h (fiber B (q^d) v) x y = 0 := by
    by_contra hnz
    have hs' : Link h q s d A B := ⟨x,hx,y,hy,h0,h1,v,hnz⟩
    obtain ⟨hlo,hhi⟩ := bounds s d hsd hs'
    have hsi : s ≠ i := by
      rintro rfl
      exact digit_ne h0 h1 (hxt.trans hyt.symm)
    apply gap g hs hm hij hkl hi hk ha (by omega : l ≤ d) (by omega)
    intro u w huw
    apply count_from_equal g.hp (pure_difference g hrr)
    rw [←gram_coeff g.he,←gram_coeff g.he]
    exact split_equal g.hq g.he g.qh hsd hs hx hy h0 h1 huw
  simpa only [gram,mul_one] using group_zero
    (pow_dvd g.he (by omega : d ≤ b))
    (fun z => charPair h (red h z) (red h x - red h y)) (fun _ => 1)
    (fun _ _ _ => rfl) hz

end Fuglede.Middle
