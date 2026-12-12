module
public import Fuglede.BinaryParity

/-! Recovery of the order 2 q² equation from a missing residue modulo 4. -/
@[expose] public section
namespace Independent
open Finset FugledeCyclic
variable {q r h n : ℕ} [NeZero h] [NeZero r] {F G : ZMod r → Finset (ZMod h)}

omit [NeZero r] in
theorem hit_coeff (hc : CrossEq F G) (hd : Hit F n)
    {z : ZMod h} (hz : addOrderOf z = n) (i j : ZMod r) : coeff (G i) z = coeff (G j) z := by
  obtain ⟨a,b,hab,x,hx,y,hy,ho⟩ := hd
  rw [coeff_iff,hz,← ho,← coeff_iff]
  exact hc _ _ hab _ hx _ hy i j

omit [NeZero r] in
theorem only_two {z : ZMod h} (hz : addOrderOf z = 2) : 2*z.val = h := by
  have hh := addOrderOf_nsmul_eq_zero z
  rw [hz] at hh
  have h0 : z.val ≠ 0 := by
    intro he
    have ht : z = 0 := ZMod.val_injective h (by simp [he])
    simp [ht] at hz
  have hd : h ∣ 2*z.val := (ZMod.natCast_eq_zero_iff ..).mp (by
    rw [Nat.cast_mul,ZMod.natCast_zmod_val,← nsmul_eq_mul]; exact hh)
  have hi := Nat.le_of_dvd (by omega : 0 < 2*z.val) hd
  have hv := z.val_lt
  by_contra hn
  obtain ⟨k,hk⟩ := hd
  have hk2 : 2 ≤ k := by
    by_contra! hk'
    rcases (show k = 0 ∨ k = 1 by omega) with hk0|hk1
    · rw [hk0,mul_zero] at hk; omega
    · rw [hk1,mul_one] at hk; exact hn hk
  have hc := Nat.mul_le_mul_left h hk2
  omega

omit [NeZero r] in
theorem binary_orders (g : BinaryRange q r) (he : h = (2*q)^2)
    {z : ZMod h} (hz : ¬addOrderOf z ∣ 4*q) :
    addOrderOf z = q^2 ∨ addOrderOf z = 2*q^2 ∨ addOrderOf z = 4*q^2 := by
  have hd := (order_dvd_N z).trans (dvd_of_eq (he.trans (mul_pow _ _ _)))
  obtain ⟨a,b,ha,hb,ho⟩ := Nat.dvd_mul.mp hd
  obtain ⟨j,hj,hj'⟩ := (Nat.dvd_prime_pow g.hq).mp hb
  have hj2 : j = 2 := by
    by_contra hne
    apply hz
    rw [← ho,hj']
    exact Nat.mul_dvd_mul ha (by simpa using pow_dvd_pow q (show j ≤ 1 by omega))
  obtain ⟨i,hi,hi'⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp ha
  rw [← ho,hj',hj2,hi']
  interval_cases i <;> simp

omit [NeZero r] in
theorem turn_four (g : BinaryRange q r) (he : h = (2*q)^2)
    {z u : ZMod h} (hz : addOrderOf z = 2*q^2) (hu : addOrderOf u = 4)
    {l : ℕ} (hl : l ∈ range 4) (hl0 : l ≠ 0) :
    addOrderOf (z+l • u) = q^2 ∨ addOrderOf (z+l • u) = 4*q^2 := by
  have hd : ¬addOrderOf z ∣ 4*q := by
    rw [hz]
    intro hh
    rw [pow_two,← mul_assoc] at hh
    have hle := Nat.le_of_dvd (Nat.mul_pos (by decide : 0 < 4) g.hq.pos) hh
    have h' := Nat.le_of_mul_le_mul_right hle g.hq.pos
    have := g.h2q
    omega
  have ht : ¬addOrderOf (z + l • u) ∣ 4*q := by
    rw [addOrderOf_dvd_iff_nsmul_eq_zero,smul_add,smul_comm _ l]
    have hv : (4*q) • u = 0 :=
      addOrderOf_dvd_iff_nsmul_eq_zero.mp (by rw [hu]; exact dvd_mul_right ..)
    rwa [hv,smul_zero,add_zero,← addOrderOf_dvd_iff_nsmul_eq_zero]
  rcases binary_orders g he ht with h1|h2|h3
  · exact Or.inl h1
  · have ho (x : ZMod h) (hx : addOrderOf x = 2*q^2) : addOrderOf (q^2 • x) = 2 := by
      rw [addOrderOf_nsmul_of_dvd (pow_ne_zero _ g.hq.ne_zero)
        (by rw [hx]; exact dvd_mul_left ..),hx,Nat.mul_div_cancel _ (pow_pos g.hq.pos 2)]
    have hh := (only_two (ho _ h2)).trans (only_two (ho _ hz)).symm
    have hv := ZMod.val_injective h (Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) hh)
    rw [smul_add,← mul_smul,add_eq_left,← addOrderOf_dvd_iff_nsmul_eq_zero,hu] at hv
    have hcop : Nat.Coprime 4 (q^2) := (g.odd.pow_left 2).pow_right 2
    have hl' := hcop.dvd_of_dvd_mul_left hv
    exact ((mem_range.mp hl).not_ge (Nat.le_of_dvd (Nat.pos_of_ne_zero hl0) hl')).elim
  · exact Or.inr h3

theorem recover_two (g : BinaryRange q r) (he : h = (2*q)^2)
    (hc : CrossEq F G) (hq : Hit F (q^2)) (h4 : Hit F (4*q^2))
    (hs : MissingFour G) {z : ZMod h} (hz : addOrderOf z = 2*q^2)
    (i j : ZMod r) : coeff (G i) z = coeff (G j) z := by
  obtain ⟨b,hb⟩ := hs
  have hd : 4 ∣ h := by rw [he,mul_pow]; exact dvd_mul_right ..
  let u := (↑(h / 4) : ZMod h)
  have hu : addOrderOf u = 4 := order_div hd
  let f := fun (a : ZMod r) (l : ℕ) => charPair h (-b) (l • u) * coeff (G a) (z+l • u)
  have hh (a) : ∑ l ∈ range 4, f a l = 0 := by
    have ht := fiber_fourier (A := G a) hu b z
    have hem : fiber (G a) 4 b = ∅ := by
      apply eq_empty_of_forall_notMem
      intro x hx
      obtain ⟨hx,hx'⟩ := mem_filter.mp hx
      exact hb x (pool_mem.mpr ⟨a,hx⟩) hx'
    rw [hem,sum_empty,mul_zero] at ht
    exact ht.symm
  have hv : ∑ l ∈ range 4, (f i l - f j l) = 0 := by rw [sum_sub_distrib,hh,hh,sub_self]
  rw [sum_eq_single_of_mem 0 (by decide : 0 ∈ range 4)] at hv
  · simpa only [f,zero_smul,add_zero,charPair_zero,one_mul,sub_eq_zero] using hv
  intro l hl hl0
  have eq : coeff (G i) (z+l • u) = coeff (G j) (z+l • u) := by
    rcases turn_four g he hz hu hl hl0 with h|h
    · exact hit_coeff hc hq h i j
    · exact hit_coeff hc h4 h i j
  simp only [f,eq,sub_self]

theorem binary_period (g : BinaryRange q r) (he : h = (2*q)^2)
    (hc : CrossEq F G) (hf : Many F (2*q)) (h4 : Hit F (4*q^2))
    (hh : Hit F (2*q^2) ∨ MissingFour G) (i j : ZMod r) :
    PeriodDiff (4*q) (G i) (G j) := by
  intro z hz
  have hq := hit_q2 g he hf
  rcases binary_orders g he hz with h|h|h
  · exact hit_coeff hc hq h i j
  · rcases hh with h2|hm
    · exact hit_coeff hc h2 h i j
    · exact recover_two g he hc hq h4 hm h i j
  · exact hit_coeff hc h4 h i j

end Independent
