module
public import Fuglede.OddInner

/-! The power of two may be arbitrary. The size is odd and contains
one factor of the smaller odd prime and the square of the larger. -/
@[expose] public section
namespace Independent.OddReduction
open Finset FugledeCyclic
variable {M N p r a : ℕ} [NeZero M] [NeZero N] {A B : Finset (ZMod N)}

theorem projected_tile (hp : p.Prime) (hr : r.Prime) (hpr : p < r)
    (h2 : 2 < p) (he : M = p^2*r^2) (hN : N = M*2^a) (ha : 0 < a)
    (hs : IsSpectralPair N A B) (hk : A.card = p*r^2) : Tiles N A := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero r := ⟨hr.ne_zero⟩
  have hc := (Nat.coprime_primes hp hr).mpr hpr.ne
  have hcp := (Nat.coprime_primes Nat.prime_two hp).mpr h2.ne
  have hcr := (Nat.coprime_primes Nat.prime_two hr).mpr (h2.trans hpr).ne
  have hcm : Nat.Coprime 2 M := by
    rw [he]; exact (hcp.pow_right _).mul_right (hcr.pow_right _)
  have hca : Nat.Coprime 2 A.card := by
    rw [hk]; exact hcp.mul_right (hcr.pow_right _)
  have ho := Nat.prime_two.coprime_iff_not_dvd.mp hcm
  have hoa := Nat.prime_two.coprime_iff_not_dvd.mp hca
  have hi := hs.inj_coprime hN (hcm.symm.pow_right _) (hca.pow_left _)
  have hj := hs.symm.inj_coprime hN (hcm.symm.pow_right _)
    (by rw [←hs.2.1]; exact hca.pow_left _)
  let X := A.image (red M)
  let Y := B.image (red M)
  have hkx : X.card = p*r^2 := (card_image_of_injOn hi).trans hk
  have hky : Y.card = p*r^2 := (card_image_of_injOn hj).trans (hs.2.1.symm.trans hk)
  have ht : N = p^2*(r^2*2^a) := by rw [hN,he,mul_assoc]
  have hcop := (hc.pow_right 2).mul_right (hcp.symm.pow_right a)
  have hd : p*r^2 ∣ M := by rw [he,pow_two p,mul_assoc]; exact dvd_mul_left ..
  by_cases h : Cross p r X
  · have hcov := covered hN ha ho hoa hs
    have hcov' := covered hN ha ho (by rwa [← hs.2.1]) hs.symm
    have hw := whole_of_covered ho hd hcov (outer hp hr hpr he hkx.ge h)
    have hin := inj_of_covered ho hd hcov' hkx (inner hp hr hpr he hky.ge hw)
    refine ⟨_,Separated.tiles (J := {2}) hp ht hcop (by decide) (by simpa using hk) ?_⟩
    intro x hx y hy hne hxy
    refine ⟨2,mem_singleton_self _,by simp [Nat.ModEq,Nat.mod_one],?_⟩
    intro hdig
    have hh : x.val ≡ y.val [MOD p] := by simpa only [Nat.ModEq,dig,Nat.sub_self,pow_zero,Nat.div_one] using hdig
    apply hne
    apply hi hx hy
    apply hin (mem_image_of_mem _ hx) (mem_image_of_mem _ hy)
    rw [red_red hd,red_red hd]
    exact (red_eq_iff ..).mpr ((Nat.modEq_and_modEq_iff_modEq_mul (hc.pow_right _)).mp ⟨hh,hxy⟩)
  · have hd1 : p ∣ M := (dvd_mul_right ..).trans hd
    have hd2 : r^2 ∣ M := (dvd_mul_left ..).trans hd
    refine ⟨_,Separated.tiles (J := {1}) hp ht hcop (by decide) (by simpa using hk) ?_⟩
    intro x hx y hy hne hxy
    have ht' : red p x = red p y := by
      by_contra hn
      exact h ⟨_,mem_image_of_mem _ hx,_,mem_image_of_mem _ hy,by rwa [red_red hd1,red_red hd1],
        by rw [red_red hd2,red_red hd2]; exact (red_eq_iff ..).mpr hxy⟩
    have h1 : x.val ≡ y.val [MOD p^(2-1)] := by
      rw [show 2-1=1 by rfl,pow_one]; exact (red_eq_iff ..).mp ht'
    refine ⟨1,mem_singleton_self _,h1,?_⟩
    intro hdig
    have hfull : x.val ≡ y.val [MOD p^2] := modEq_step h1 hdig
    apply hne
    apply hi hx hy
    rw [red_eq_iff,he]
    exact (Nat.modEq_and_modEq_iff_modEq_mul ((hc.pow_left _).pow_right _)).mp ⟨hfull,hxy⟩

omit [NeZero M] in
theorem odd_saturated (hp : p.Prime) (hr : r.Prime) (hpr : p < r)
    (h2 : 2 < p) (he : N = 2^a*(p*r)^2) (ha : 0 < a)
    (hs : IsSpectralPair N A B) (hk : A.card = p*r^2) : Tiles N A := by
  have : NeZero ((p*r)^2) := ⟨pow_ne_zero _ (Nat.mul_pos hp.pos hr.pos).ne'⟩
  exact projected_tile hp hr hpr h2 (mul_pow p r 2) (he.trans (mul_comm ..)) ha hs hk

end Independent.OddReduction
