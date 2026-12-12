module
public import Fuglede.OddPowerOrders

@[expose] public section
/-! Odd cardinality q r^n in a group of order 2^a q^2 r^n.
The two choices of the digit depend only on the projected spectrum. -/
namespace Cofactor.Cubic.OddPower
open Independent Independent.OddReduction FugledeCyclic Finset

variable {N M q r n a : ℕ} [NeZero N] [NeZero M]

theorem projected_common (hq : q.Prime) (hr : r.Prime) (hqr : q < r)
    (h2 : 2 < q) (he : M = q^2*r^n) (hN : N = M*2^a) (ha : 0 < a) :
    Common N (q*r^n) := by
  have : NeZero q := ⟨hq.ne_zero⟩
  have : NeZero r := ⟨hr.ne_zero⟩
  have hc := (Nat.coprime_primes hq hr).mpr hqr.ne
  have hcq := (Nat.coprime_primes Nat.prime_two hq).mpr h2.ne
  have hcr := (Nat.coprime_primes Nat.prime_two hr).mpr (h2.trans hqr).ne
  have hcm : Nat.Coprime 2 M := by
    rw [he]; exact (hcq.pow_right _).mul_right (hcr.pow_right _)
  have ho := Nat.prime_two.coprime_iff_not_dvd.mp hcm
  have ht : N = q^2*(r^n*2^a) := by rw [hN,he,mul_assoc]
  have hcop := (hc.pow_right n).mul_right (hcq.symm.pow_right a)
  have hd : q*r^n ∣ M := by rw [he,pow_two q,mul_assoc]; exact dvd_mul_left ..
  have odd : Nat.Coprime 2 (q*r^n) := hcq.mul_right (hcr.pow_right _)
  intro B
  let Y := B.image (red M)
  by_cases hw : Whole (q*r^n) Y
  · refine ⟨coreComplement N q 2 (r^n) {2},fun A hk hs =>
      Separated.tiles (J := {2}) hq ht hcop (by decide) (by simpa using hk) ?_⟩
    have ha' : Nat.Coprime 2 A.card := by rw [hk]; exact odd
    have hb' : Nat.Coprime 2 B.card := by rw [← hs.2.1]; exact ha'
    have hi := hs.inj_coprime hN (hcm.symm.pow_right _) (ha'.pow_left _)
    have hj := hs.symm.inj_coprime hN (hcm.symm.pow_right _) (hb'.pow_left _)
    have hkx := (card_image_of_injOn hi).trans hk
    have hky : Y.card = q*r^n := (card_image_of_injOn hj).trans (hs.2.1.symm.trans hk)
    have hcov := covered hN ha ho (Nat.prime_two.coprime_iff_not_dvd.mp hb') hs.symm
    have hin := inj_of_covered ho hd hcov hkx (inner_power hq hr hqr he hky.ge hw)
    intro x hx y hy hne hxy
    refine ⟨2,mem_singleton_self _,by simp [Nat.ModEq,Nat.mod_one],?_⟩
    intro hdig
    have hh : x.val ≡ y.val [MOD q] := by
      simpa only [Nat.ModEq,dig,Nat.sub_self,pow_zero,Nat.div_one] using hdig
    apply hne
    apply hi hx hy
    apply hin (mem_image_of_mem _ hx) (mem_image_of_mem _ hy)
    rw [red_red hd,red_red hd]
    exact (red_eq_iff ..).mpr ((Nat.modEq_and_modEq_iff_modEq_mul (hc.pow_right _)).mp ⟨hh,hxy⟩)
  · refine ⟨coreComplement N q 2 (r^n) {1},fun A hk hs =>
      Separated.tiles (J := {1}) hq ht hcop (by decide) (by simpa using hk) ?_⟩
    have ha' : Nat.Coprime 2 A.card := by rw [hk]; exact odd
    have hi := hs.inj_coprime hN (hcm.symm.pow_right _) (ha'.pow_left _)
    have hkx := (card_image_of_injOn hi).trans hk
    have hcov := covered hN ha ho (Nat.prime_two.coprime_iff_not_dvd.mp ha') hs
    have hn : ¬Across q r n (A.image (red M)) :=
      fun h => hw (whole_of_covered ho hd hcov (outer_power hq hr hqr he hkx.ge h))
    have hd1 : q ∣ M := (dvd_mul_right ..).trans hd
    have hd2 : r^n ∣ M := (dvd_mul_left ..).trans hd
    intro x hx y hy hne hxy
    have hlow : red q x = red q y := by
      by_contra h
      exact hn ⟨_,mem_image_of_mem _ hx,_,mem_image_of_mem _ hy,by rwa [red_red hd1,red_red hd1],
        by rw [red_red hd2,red_red hd2]; exact (red_eq_iff ..).mpr hxy⟩
    have h1 : x.val ≡ y.val [MOD q^(2-1)] := by
      rw [show 2-1=1 by rfl,pow_one]; exact (red_eq_iff ..).mp hlow
    refine ⟨1,mem_singleton_self _,h1,?_⟩
    intro hdig
    have hfull : x.val ≡ y.val [MOD q^2] := modEq_step h1 hdig
    apply hne
    apply hi hx hy
    rw [red_eq_iff,he]
    exact (Nat.modEq_and_modEq_iff_modEq_mul ((hc.pow_left 2).pow_right n)).mp ⟨hfull,hxy⟩

omit [NeZero M] in
theorem odd_saturated (hq : q.Prime) (hr : r.Prime) (h2 : 2 < q) (hqr : q < r)
    (he : N = 2^a*(q^2*r^n)) (ha : 0 < a) : Common N (q*r^n) := by
  have : NeZero (q^2*r^n) := ⟨(Nat.mul_pos (pow_pos hq.pos _) (pow_pos hr.pos _)).ne'⟩
  exact projected_common hq hr hqr h2 rfl (he.trans (mul_comm ..)) ha

end Cofactor.Cubic.OddPower
