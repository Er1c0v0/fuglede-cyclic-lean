module
public import Fuglede.OddOrders
public import Fuglede.CubicDigit

@[expose] public section
namespace Cofactor.Cubic
open Independent FugledeCyclic Finset
variable {N M h r n d i j k l a b : ℕ} [NeZero N] [NeZero M] [NeZero h] [NeZero r]
variable {A B : Finset (ZMod N)} {x y : ZMod N} {F G : ZMod N → ZMod M}

omit [NeZero N] [NeZero h] [NeZero r] in
theorem split_order (hr : r.Prime) (hm : M = h*r^d) (hab : a+b+1=d)
    {u v : ZMod M} (h0 : red (r^a) u = red (r^a) v)
    (h1 : red (r^(a+1)) u ≠ red (r^(a+1)) v) :
    addOrderOf (h • (u-v)) = r^(b+1) := by
  have hv : r^(b+1) • (h • (u-v)) = 0 := by
    rw [block_iff hr hm (by omega),show d-(b+1) = a by omega]; exact h0
  have hu : r^b • (h • (u-v)) ≠ 0 := by
    rw [ne_eq,block_iff hr hm (by omega),show d-b=a+1 by omega]; exact h1
  obtain ⟨s,h,hs⟩ := (Nat.dvd_prime_pow hr).mp
    (addOrderOf_dvd_iff_nsmul_eq_zero.mpr hv)
  have hgt : ¬s ≤ b := fun e => hu (addOrderOf_dvd_iff_nsmul_eq_zero.mp
    (hs.symm ▸ (pow_dvd_pow r e)))
  rw [hs,show s=b+1 by omega]

end Cofactor.Cubic

/-! The odd projection q² r^n, where q < r. Generalizes the two-digit
counting rules in Independent.OddReduction to arbitrary r exponents. -/
namespace Cofactor.Cubic.OddPower
open Independent Independent.OddReduction FugledeCyclic Finset
variable {M q r n i k : ℕ} [NeZero M] [NeZero r] [NeZero q] {X : Finset (ZMod M)}

def Across (q r n : ℕ) (X : Finset (ZMod M)) : Prop :=
  ∃ x ∈ X, ∃ y ∈ X, red q x ≠ red q y ∧ red (r^n) x = red (r^n) y

omit [NeZero q] [NeZero r] in
theorem outer_step (hq : q.Prime) (hr : r.Prime) (hqr : q < r)
    (he : M = q^2*r^n) (hk : q*r^n ≤ X.card) (hc : Across q r n X) (hi : i < n) :
    ∃ x ∈ X, ∃ y ∈ X, red q x ≠ red q y ∧ red (r^i) x = red (r^i) y ∧
      red (r^(i+1)) x ≠ red (r^(i+1)) y := by
  by_contra! hn
  have : NeZero (r^i) := ⟨pow_ne_zero _ hr.ne_zero⟩
  let k := n-(i+1)
  have hpow : r^n = r^i*r*r^k := by
    rw [← pow_succ,← pow_add,show i+1+k=n by unfold k; omega]
  let S := fun a => X.filter fun x => red (r^i) x = a
  have hcop := ((Nat.coprime_primes hq hr).mpr hqr.ne).pow_right i
  have aux (a) : (S a).card ≤ q*r*r^k ∧
      ((S a).card = q*r*r^k → ∀ x ∈ S a, ∀ y ∈ S a, red q x = red q y) := by
    have hh : ∀ x ∈ S a, ∀ y ∈ S a, red q x ≠ red q y → red (r^(i+1)) x = red (r^(i+1)) y := by
      intro x hx y hy hne
      exact hn x (mem_filter.mp hx).1 y (mem_filter.mp hy).1 hne
        ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)
    rcases unique_color (red q) (red (r^(i+1))) (S a) hh with h|h
    · refine ⟨capacity (show M = q*r*r^k*(q*r^i) by rw [he,hpow,pow_two]; ac_rfl) ?_,fun _ => h⟩
      intro x hx y hy
      exact (red_mul_iff hcop _ _).mpr ⟨h _ hx _ hy,(mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm⟩
    · have hlt := (capacity (show M = q^2*r^k*r^(i+1) by rw [he,hpow,pow_succ r i]; ac_rfl) h).trans_lt
        (show q^2*r^k < q*r*r^k by
          rw [pow_two]; exact Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left hqr hq.pos) (pow_pos hr.pos _))
      exact ⟨hlt.le,fun e => (hlt.ne e).elim⟩
  obtain ⟨x,hx,y,hy,hxy,hxy'⟩ := hc
  have hx' : x ∈ S (red (r^i) x) := mem_filter.mpr ⟨hx,rfl⟩
  have hy' : y ∈ S (red (r^i) x) := mem_filter.mpr ⟨hy,subred (pow_dvd_pow _ hi.le) hxy'.symm⟩
  have hlt : (S (red (r^i) x)).card < q*r*r^k :=
    (aux _).1.lt_of_ne (fun e => hxy ((aux _).2 e _ hx' _ hy'))
  have hh : ∑ a, (S a).card < ∑ _a : ZMod (r^i), q*r*r^k :=
    sum_lt_sum (fun a _ => (aux a).1) ⟨_,mem_univ _,hlt⟩
  have hf : ∑ a, (S a).card = X.card :=
    (card_eq_sum_card_fiberwise (f := red (r^i)) (t := univ) (by intro _ _; simp)).symm
  rw [hf,sum_const,card_univ,ZMod.card,smul_eq_mul] at hh
  exact hh.not_ge ((show r^i*(q*r*r^k) = q*r^n by rw [hpow]; ac_rfl).le.trans hk)

omit [NeZero q] [NeZero r] in
theorem inner_step (hq : q.Prime) (hr : r.Prime) (hqr : q < r)
    (he : M = q^2*r^n) (hk : q*r^n ≤ X.card) (hi : i < n) :
    ∃ x ∈ X, ∃ y ∈ X, red q x = red q y ∧ red (r^i) x = red (r^i) y ∧
      red (r^(i+1)) x ≠ red (r^(i+1)) y := by
  by_contra! hn
  have : NeZero (q*r^i) := ⟨(Nat.mul_pos hq.pos (pow_pos hr.pos _)).ne'⟩
  let k := n-(i+1)
  have hpow : r^n = r^i*r*r^k := by
    rw [← pow_succ,← pow_add,show i+1+k=n by unfold k; omega]
  have hcop := (Nat.coprime_primes hq hr).mpr hqr.ne
  have bound (a) : (X.filter fun x => red (q*r^i) x = a).card ≤ q*r^k := by
    apply capacity (show M = q*r^k*(q*r^(i+1)) by rw [he,hpow,pow_succ r i,pow_two]; ac_rfl)
    intro x hx y hy
    obtain ⟨h1,h2⟩ := (red_mul_iff (hcop.pow_right i) x y).mp
      ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)
    exact (red_mul_iff (hcop.pow_right _) x y).mpr
      ⟨h1,hn x (mem_filter.mp hx).1 y (mem_filter.mp hy).1 h1 h2⟩
  have hh := by_boxes X (red (q*r^i)) bound
  rw [ZMod.card,show q*r^i*(q*r^k)=q*r^i*r^k*q by ac_rfl] at hh
  rw [hpow,show q*(r^i*r*r^k)=q*r^i*r^k*r by ac_rfl] at hk
  exact (Nat.mul_lt_mul_of_pos_left hqr
    (Nat.mul_pos (Nat.mul_pos hq.pos (pow_pos hr.pos _)) (pow_pos hr.pos _))).not_ge (hk.trans hh)

omit [NeZero q] [NeZero r] in
theorem power_match (hr : r.Prime) (hd : r^n ∣ M) {x y z : ZMod M}
    (h0 : red (r^i) x = red (r^i) y) (h1 : red (r^(i+1)) x ≠ red (r^(i+1)) y)
    (hz : red (r^i) z = red (r^i) (0 : ZMod M)) (hz' : red (r^(i+1)) z ≠ red (r^(i+1)) (0 : ZMod M))
    (hi : i < n) : addOrderOf (red (r^n) (x-y)) = addOrderOf (red (r^n) z) := by
  have : NeZero (r^n) := ⟨pow_ne_zero _ hr.ne_zero⟩
  have aux {u v : ZMod M} (h0 : red (r^i) u = red (r^i) v)
      (h1 : red (r^(i+1)) u ≠ red (r^(i+1)) v) :
      addOrderOf (red (r^n) (u-v)) = r^(n-(i+1)+1) := by
    have h := split_order hr (show r^n=1*r^n by simp) (show i+(n-(i+1))+1=n by omega)
      (u := red (r^n) u) (v := red (r^n) v)
      (by rwa [red_red (pow_dvd_pow r hi.le),red_red (pow_dvd_pow r hi.le)])
      (by rwa [red_red (pow_dvd_pow r hi),red_red (pow_dvd_pow r hi)])
    rwa [one_smul,← red_sub hd] at h
  exact (aux h0 h1).trans (by simpa using (aux hz hz').symm)

omit [NeZero q] [NeZero r] in
theorem outer_power (hq : q.Prime) (hr : r.Prime) (hqr : q < r)
    (he : M = q^2*r^n) (hk : q*r^n ≤ X.card) (hc : Across q r n X)
    (z : ZMod M) (hz : ¬addOrderOf z ∣ q*r^n) :
    ∃ x ∈ X, ∃ y ∈ X, addOrderOf (x-y) = addOrderOf z := by
  have : NeZero (q^2) := ⟨pow_ne_zero _ hq.ne_zero⟩
  have : NeZero (r^n) := ⟨pow_ne_zero _ hr.ne_zero⟩
  have hcop := (Nat.coprime_primes hq hr).mpr hqr.ne
  have hqd : q^2 ∣ M := ⟨_,he⟩
  have hrd : r^n ∣ M := by rw [he]; exact dvd_mul_left ..
  have hd' := dvd_pow_self q (by decide : 2 ≠ 0)
  have hq0 : red q z ≠ 0 := mt (red_zero (Nat.mul_pos hq.pos (pow_pos hr.pos _))
    (show M = q*r^n*q by rw [he,pow_two]; ac_rfl) z).mp hz
  have hq1 : red (q^2) z ≠ 0 := by
    intro h
    have hh := subred hd' (h.trans (show 0 = red (q^2) (0 : ZMod M) by rw [red_eq hqd,map_zero]))
    exact hq0 (hh.trans (by rw [red_eq (hd'.trans hqd),map_zero]))
  have aux {x y : ZMod M} (hxy : red q x ≠ red q y)
      (h : addOrderOf (red (r^n) (x-y)) = addOrderOf (red (r^n) z)) :
      addOrderOf (x-y) = addOrderOf z := by
    apply order_same he ((hcop.pow_left 2).pow_right _) _ h
    apply square_order hq
    · rw [red_red hd',red_red hd',red_sub_eq (hd'.trans hqd)]
      exact iff_of_false hxy hq0
    rw [red_sub_eq hqd]
    exact iff_of_false (mt (subred hd') hxy) hq1
  by_cases h : red (r^n) z = red (r^n) (0 : ZMod M)
  · obtain ⟨x,hx,y,hy,hxy,h1⟩ := hc
    exact ⟨x,hx,y,hy,aux hxy (by rw [h,red_sub hrd,h1,sub_self,red_eq hrd (0 : ZMod M),map_zero])⟩
  obtain ⟨i,hi,h0,h1⟩ := first_split h
  obtain ⟨x,hx,y,hy,hxy,h2,h3⟩ := outer_step hq hr hqr he hk hc hi
  exact ⟨x,hx,y,hy,aux hxy (power_match hr hrd h2 h3 h0 h1 hi)⟩

omit [NeZero q] [NeZero r] in
theorem inner_power (hq : q.Prime) (hr : r.Prime) (hqr : q < r)
    (he : M = q^2*r^n) (hk : q*r^n ≤ X.card) (hw : Whole (q*r^n) X)
    (z : ZMod M) (_hne : z ≠ 0) (hz : addOrderOf z ∣ q*r^n) :
    ∃ x ∈ X, ∃ y ∈ X, addOrderOf (x-y) = addOrderOf z := by
  have : NeZero (q^2) := ⟨pow_ne_zero _ hq.ne_zero⟩
  have : NeZero (r^n) := ⟨pow_ne_zero _ hr.ne_zero⟩
  have hcop := (Nat.coprime_primes hq hr).mpr hqr.ne
  have hqd : q^2 ∣ M := ⟨_,he⟩
  have hrd : r^n ∣ M := by rw [he]; exact dvd_mul_left ..
  have hd' := dvd_pow_self q (by decide : 2 ≠ 0)
  have hz1 := (red_zero (Nat.mul_pos hq.pos (pow_pos hr.pos _))
    (show M=q*r^n*q by rw [he,pow_two]; ac_rfl) z).mpr hz
  have seed : ∃ x ∈ X, ∃ y ∈ X, red q x = red q y ∧
      addOrderOf (red (r^n) (x-y)) = addOrderOf (red (r^n) z) := by
    by_cases h : red (r^n) z = red (r^n) (0 : ZMod M)
    · obtain ⟨x,hx⟩ := card_pos.mp ((Nat.mul_pos hq.pos (pow_pos hr.pos _)).trans_le hk)
      exact ⟨x,hx,x,hx,rfl,by rw [sub_self,h]⟩
    obtain ⟨i,hi,h0,h1⟩ := first_split h
    obtain ⟨x,hx,y,hy,hxy,h2,h3⟩ := inner_step hq hr hqr he hk hi
    exact ⟨x,hx,y,hy,hxy,power_match hr hrd h2 h3 h0 h1 hi⟩
  obtain ⟨x,hx,y,hy,hxy,hrr⟩ := seed
  obtain ⟨v,hv,hv'⟩ := OddReduction.crt_exists he ((hcop.pow_left 2).pow_right n)
    (red (q^2) (z+y)) (red (r^n) x)
  have hvp : red q v = red q y := by
    have hdp := hd'.trans hqd
    rw [subred hd' hv,red_eq hdp,map_add,←red_eq hdp,hz1,zero_add,←red_eq hdp]
  have hvin := hw x hx v ((red_mul_iff (hcop.pow_right n) v x).mpr
    ⟨hvp.trans hxy.symm,hv'⟩)
  refine ⟨v,hvin,y,hy,order_same he ((hcop.pow_left 2).pow_right n) ?_ ?_⟩
  · rw [red_sub hqd,hv,red_eq hqd (z+y),map_add,←red_eq hqd,←red_eq hqd,add_sub_cancel_right]
  rw [red_sub hrd,hv',←red_sub hrd,hrr]

end Cofactor.Cubic.OddPower
