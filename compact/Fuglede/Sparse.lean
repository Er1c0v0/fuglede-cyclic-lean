module
public import Fuglede.Atoms
public import Fuglede.Prime

@[expose] public section
namespace Independent
open Finset FugledeCyclic

variable {h p q r s d : ℕ} [NeZero h] [NeZero r] {X Y : ZMod r → Finset (ZMod h)}

def Avoid (F : ZMod r → Finset (ZMod h)) (q : ℕ) : Prop :=
  ∀ i, ∀ x ∈ F i, ∀ y ∈ F i, addOrderOf (x-y) ≠ q

omit [NeZero r] in
theorem Avoid.inj (hq : q.Prime) (he : h = q*d) (ha : Avoid X q) (i : ZMod r) :
    Set.InjOn (red (N := h) d) ↑(X i) := by
  intro x hx y hy hxy
  have hd := (order_dvd_iff_modEq hq.pos he (x := x) (y := y)).mpr ((red_eq_iff ..).mp hxy)
  have ho := ((Nat.dvd_prime hq).mp hd).resolve_right (ha i x hx y hy)
  have hu := addOrderOf_dvd_iff_nsmul_eq_zero.mp (dvd_of_eq ho)
  rwa [one_smul,sub_eq_zero] at hu
omit [NeZero h] in
theorem proper_order {l : ℕ} (hp : p.Prime) (hq : q.Prime) (he : h = (p*q)^2)
    (hs : h = p*s) (hd : h = q*d) (hl : l ∣ h) (hne : l ≠ h) :
    l ∣ s ∨ l ∣ d := by
  obtain ⟨w,hw⟩ := hl
  obtain ⟨z,hz,hzw⟩ := Nat.exists_prime_and_dvd (show w ≠ 1 by
    rintro rfl; rw [mul_one] at hw; exact hne hw.symm)
  have hzh : z ∣ (p*q)^2 := by rw [← he,hw]; exact dvd_mul_of_dvd_right hzw _
  have ht : z*l ∣ h := by rw [hw,mul_comm z l]; exact Nat.mul_dvd_mul_left _ hzw
  rcases hz.dvd_mul.mp (hz.dvd_of_dvd_pow hzh) with h|h
  · have heq := (Nat.prime_dvd_prime_iff_eq hz hp).mp h
    rw [heq,hs] at ht
    exact Or.inl (Nat.dvd_of_mul_dvd_mul_left hp.pos ht)
  · have heq := (Nat.prime_dvd_prime_iff_eq hz hq).mp h
    rw [heq,hd] at ht
    exact Or.inr (Nat.dvd_of_mul_dvd_mul_left hq.pos ht)

noncomputable def mark (U : Finset (ZMod h)) (x : ZMod h) : ℂ :=
  if x ∈ U then (h : ℂ) else 0
omit [NeZero r] in
theorem spare_shift (hq : q.Prime) (hq2 : 2 < q) (hd : h = q*d)
    (ha : Avoid X q) (j : ZMod r) (y : ZMod h) :
    ∃ u : ZMod h, u ≠ 0 ∧ red d u = 0 ∧ y + u ∉ X j := by
  let U := fiber univ d (0 : ZMod h)
  have hvc : U.card = q := box_size hd _
  let S := U.filter (fun u => y+u ∈ X j)
  have hdd : d ∣ h := by rw [hd]; exact dvd_mul_left ..
  have hS : S.card ≤ 1 := by
    apply card_le_one.mpr
    intro a ha' b hb'
    obtain ⟨ha',ha''⟩ := mem_filter.mp ha'
    obtain ⟨hb',hb''⟩ := mem_filter.mp hb'
    have hh := (mem_filter.mp ha').2.trans (mem_filter.mp hb').2.symm
    apply add_left_cancel (a := y)
    apply ha.inj hq hd j ha'' hb''
    simp only [red_eq hdd,map_add] at hh ⊢
    rw [hh]
  have hle : (insert (0 : ZMod h) S).card < U.card := by
    have := card_insert_le (0 : ZMod h) S
    omega
  obtain ⟨u,hu,hu'⟩ := exists_mem_notMem_of_card_lt_card hle
  have hu0 := (mem_filter.mp hu).2
  rw [red_eq hdd (0 : ZMod h),map_zero] at hu0
  exact ⟨u,fun h => hu' (mem_insert.mpr (Or.inl h)),hu0,
    fun h => hu' (mem_insert_of_mem (mem_filter.mpr ⟨hu,h⟩))⟩

end Independent
namespace Independent
open Finset FugledeCyclic
variable {p q r h : ℕ} [NeZero h] [NeZero r] {F : ZMod r → Finset (ZMod h)}
omit [NeZero r] in
theorem full_order (hp : p.Prime) (hq : q.Prime) (he : h = (p*q)^2)
    {x y : ZMod h} (hx : red p x ≠ red p y) (hy : red q x ≠ red q y) :
    addOrderOf (x-y) = h := by
  have hp' : p^2 ∣ h := by rw [he,mul_pow]; exact dvd_mul_right ..
  have hq' : q^2 ∣ h := by rw [he,mul_pow]; exact dvd_mul_left ..
  have hu := unit_of_diff hp hq ((dvd_pow_self _ (by decide : 2 ≠ 0)).trans hp')
    ((dvd_pow_self _ (by decide : 2 ≠ 0)).trans hq') (show h ∣ p^2*q^2 by rw [he,mul_pow]) hx hy
  have hc := (ZMod.isUnit_iff_coprime (x-y).val h).mp (by simpa only [ZMod.natCast_zmod_val] using hu)
  have hh := ZMod.addOrderOf_coe (x-y).val (NeZero.ne h)
  rwa [ZMod.natCast_zmod_val,hc.symm.gcd_eq_one,Nat.div_one] at hh

end Independent
namespace Independent
open Finset FugledeCyclic
variable {N h p q r L k : ℕ} [NeZero N] [NeZero h] [NeZero r] {A B : Finset (ZMod N)}

omit [NeZero h] [NeZero r] in
theorem unphase_exact (hr : r.Prime) (he : N = h*r^2) (hc : r.Coprime h)
    (hs : IsSpectralPair N A B) {x y : ZMod N} (hx : x ∈ A) (hy : y ∈ A)
    (hne : x ≠ y) (hxy : red (r^2) x = red (r^2) y) :
    ∑ z ∈ B, charPair N z (r^2 • (x-y)) = 0 := by
  have hz := (block_iff hr he (by decide : 0 ≤ 2) x y).mpr hxy
  rw [pow_zero,one_smul] at hz
  have hu := vanish_twist hr he hc (by decide) hr.not_dvd_one (hs.symm.2.2 x hx y hy hne)
  simpa only [hz,one_smul,add_zero] using hu

end Independent
namespace Independent
open Finset FugledeCyclic Polynomial

variable {N h p q r j : ℕ} [NeZero N] [NeZero h] {A B : Finset (ZMod N)}

theorem scaled_order (he : N = r*h) (x : ZMod N) :
    addOrderOf (r • x) = addOrderOf (red h x) := by
  rw [(std_primitive _).eq_orderOf,std_scale he,(std_primitive (red h x)).eq_orderOf]

end Independent
