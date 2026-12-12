module
public import Fuglede.MultiResidual
public import Fuglede.CofAxes

@[expose] public section
namespace Cofactor
open Independent FugledeCyclic Finset

variable {N p q r t : ℕ} [NeZero N] {A B : Finset (ZMod N)} {w : ZMod N}

abbrev arm (A : Finset (ZMod N)) (p : ℕ) (w : ZMod N) :=
  A.filter fun x => red p x ≠ red p w

omit [NeZero N] in
theorem arm_card (A : Finset (ZMod N)) (p : ℕ) (w : ZMod N) :
    (fiber A p w).card + (arm A p w).card = A.card :=
  card_filter_add_card_filter_not ..

omit [NeZero N] in
theorem arm_nonempty (hf : ¬Fixed p A) (w : ZMod N) : (arm A p w).Nonempty := by
  by_contra h
  apply hf
  refine ⟨w,filter_eq_self.mpr fun x hx => ?_⟩
  by_contra he
  exact h ⟨x,mem_filter.mpr ⟨hx,he⟩⟩

omit [NeZero N] in
theorem order_pair {d : ℕ} (hp : p.Prime) (hq : q.Prime) (hd : d ∣ p*q)
    (hn : d ≠ p*q) : d ∣ p ∨ d ∣ q := by
  obtain ⟨l,hl⟩ := hd
  obtain ⟨s,hs,hsl⟩ := Nat.exists_prime_and_dvd (show l ≠ 1 by
    rintro rfl; rw [mul_one] at hl; exact hn hl.symm)
  have ht : s*d ∣ p*q := by rw [hl,mul_comm s d]; exact Nat.mul_dvd_mul_left _ hsl
  rcases hs.dvd_mul.mp ((dvd_mul_right ..).trans ht) with h|h
  · rw [(Nat.prime_dvd_prime_iff_eq hs hp).mp h] at ht
    exact Or.inr (Nat.dvd_of_mul_dvd_mul_left hp.pos ht)
  · rw [(Nat.prime_dvd_prime_iff_eq hs hq).mp h,mul_comm p q] at ht
    exact Or.inl (Nat.dvd_of_mul_dvd_mul_left hq.pos ht)

theorem rectangle_counts {d : ℕ} (hd : d ∣ N) (hr1 : p ∣ N) (hr2 : q ∣ N)
    (hproper : ∀ {k : ℕ}, k ∣ d → k ≠ d → k ∣ p ∨ k ∣ q)
    (hz : ZeroAt A d) {x y z : ZMod N} (hxp : red p x = red p z)
    (hyq : red q y = red q z) (hxq : red q x = red q w) (hyp : red p y = red p w) :
    (fiber A d w).card + (fiber A d z).card =
    (fiber A d x).card + (fiber A d y).card := by
  have ho := order_div hd
  have L (a : ZMod N) := fiber_fourier (A := A) ho a 0
  have hh : (↑d : ℂ) * ((fiber A d w).card + ((fiber A d z).card : ℂ)) =
      (↑d : ℂ) * ((fiber A d x).card + ((fiber A d y).card : ℂ)) := by
    simp only [zero_add,charPair_zero,sum_const,nsmul_eq_mul,mul_one] at L
    rw [mul_add,mul_add,L,L,L,L,← sum_add_distrib,← sum_add_distrib]
    refine sum_congr rfl fun l _ => ?_
    let u := l • (↑(N/d) : ZMod N)
    have hu : addOrderOf u ∣ d := by
      rw [addOrderOf_dvd_iff_nsmul_eq_zero,smul_comm]
      rw [addOrderOf_dvd_iff_nsmul_eq_zero.mp (dvd_of_eq ho),smul_zero]
    by_cases he : addOrderOf u = d
    · have hv := hz u he
      simp only [coeff,u,nsmul_eq_mul] at hv
      rw [hv]; ring
    rcases hproper hu he with h|h
    · have hc {a b : ZMod N} (hab : red p a = red p b) :
          charPair N (-a) u = charPair N (-b) u :=
        eq_char_of_red h (by simpa only [red_eq hr1,map_neg] using congrArg Neg.neg hab)
      simp only [u,nsmul_eq_mul] at hc
      rw [hc hxp,hc hyp,add_comm]
    · have hc {a b : ZMod N} (hab : red q a = red q b) :
          charPair N (-a) u = charPair N (-b) u :=
        eq_char_of_red h (by simpa only [red_eq hr2,map_neg] using congrArg Neg.neg hab)
      simp only [u,nsmul_eq_mul] at hc
      rw [hc hxq,hc hyq]
  exact_mod_cast mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Nat.pos_of_dvd_of_pos hd (NeZero.pos N)).ne' :
    (↑d : ℂ) ≠ 0) hh

omit [NeZero N] in
theorem sparse_label (g : Data N p q r t) (A : Finset (ZMod N)) (w : ZMod N) :
    ∃ i : ZMod r, i ≠ red r w ∧
      (r-1) * (A.filter fun x => red r x = i).card ≤ (arm A r w).card := by
  have : NeZero r := ⟨g.hr.ne_zero⟩
  let S := univ.erase (red r w)
  have hS : S.card = r-1 := by
    rw [show S = univ.erase (red r w) from rfl,card_erase_of_mem (mem_univ _),card_univ,ZMod.card]
  have hn : S.Nonempty := card_pos.mp (by rw [hS]; have := g.orm; omega)
  let f := fun i => (A.filter fun x => red r x = i).card
  obtain ⟨i,hi,hmin⟩ := exists_min_image S f hn
  refine ⟨i,(mem_erase.mp hi).1,?_⟩
  have hsum : ∑ i ∈ S, f i = (arm A r w).card := by
    rw [card_eq_sum_card_fiberwise (s := arm A r w) (t := S) (f := red r)
      (fun x hx => mem_erase.mpr ⟨(mem_filter.mp hx).2,mem_univ _⟩)]
    apply sum_congr rfl
    intro j hj
    have hv := (mem_erase.mp hj).1
    unfold f arm
    congr 1
    ext x
    simp only [mem_filter]
    exact ⟨fun h => ⟨⟨h.1,by rw [h.2]; exact hv⟩,h.2⟩,fun h => ⟨h.1.1,h.2⟩⟩
  have ht := sum_le_sum (s := S) (fun j hj => hmin j hj)
  rw [hsum,sum_const,hS,smul_eq_mul] at ht
  exact ht

theorem no_pq (g : Data N p q r t) (ha : Axes A p q r w)
    (hp : (arm A p w).card ≤ (arm A r w).card)
    (hq : (arm A q w).card ≤ (arm A r w).card)
    (hr : 0 < (arm A r w).card) : ¬ZeroAt A (p*q) := by
  intro hz
  have : NeZero p := ⟨g.hp.ne_zero⟩
  have : NeZero q := ⟨g.hq.ne_zero⟩
  obtain ⟨i,hi,hi'⟩ := sparse_label g.rot A w
  obtain ⟨j,hj,hj'⟩ := sparse_label g.rot.rot A w
  obtain ⟨x,hxp,hxq⟩ := Data.crt g.pq g.rot.rd1 g.rot.rot.rd1 i (red q w)
  obtain ⟨y,hyp,hyq⟩ := Data.crt g.pq g.rot.rd1 g.rot.rot.rd1 (red p w) j
  obtain ⟨z,hzp,hzq⟩ := Data.crt g.pq g.rot.rd1 g.rot.rot.rd1 i j
  have hh := rectangle_counts (g.pq.mul_dvd_of_dvd_of_dvd g.rot.rd1 g.rot.rot.rd1)
    g.rot.rd1 g.rot.rot.rd1 (order_pair g.hp g.hq) hz (hxp.trans hzp.symm) (hyq.trans hzq.symm) hxq hyp
  have hsub : arm A r w ⊆ fiber A (p*q) w := by
    intro a h
    obtain ⟨h,h'⟩ := mem_filter.mp h
    obtain ⟨_,h₂,h₃⟩ := ha _ h
    exact mem_filter.mpr ⟨h,(red_mult g.pq).mpr ⟨h₃.resolve_left h',h₂.resolve_right h'⟩⟩
  have h1 : (fiber A (p*q) x).card ≤ (A.filter fun a => red p a = i).card := by
    apply card_le_card
    intro a h
    exact mem_filter.mpr ⟨(mem_filter.mp h).1,((red_mult g.pq).mp (mem_filter.mp h).2).1.trans hxp⟩
  have h2 : (fiber A (p*q) y).card ≤ (A.filter fun a => red q a = j).card := by
    apply card_le_card
    intro a h
    exact mem_filter.mpr ⟨(mem_filter.mp h).1,((red_mult g.pq).mp (mem_filter.mp h).2).2.trans hyq⟩
  have h3 := card_le_card hsub
  have h4 := g.op
  have h5 := g.oq
  rcases g.ne.lt_or_gt with h|h
  · have a := (Nat.mul_le_mul_right _ (by omega : 2 ≤ p-1)).trans (hi'.trans hp)
    have b := (Nat.mul_le_mul_right _ (by omega : 3 ≤ q-1)).trans (hj'.trans hq)
    omega
  · have a := (Nat.mul_le_mul_right _ (by omega : 3 ≤ p-1)).trans (hi'.trans hp)
    have b := (Nat.mul_le_mul_right _ (by omega : 2 ≤ q-1)).trans (hj'.trans hq)
    omega

theorem low_small (g : Data N p q r t) (hk : A.card = p*q*r*t)
    (h : Low r A) (w : ZMod N) : A.card < 2 * (arm A r w).card := by
  have hs := Sizes.size_low g.hr g.eq g.params.hc (hk.trans (mul_right_comm ..)) h w
  have hc := arm_card A r w
  have ht : 2 * (p*q*t) < A.card := by
    rw [hk,mul_right_comm (p*q) r t,mul_comm 2]
    exact Nat.mul_lt_mul_of_pos_left g.orm g.params.cp
  omega

omit [NeZero N] in
theorem Axes.disjoint (ha : Axes A p q r w) : Disjoint (arm A p w) (arm A q w) := by
  apply disjoint_left.mpr
  intro a hp hq
  exact (mem_filter.mp hq).2 (((ha a (mem_filter.mp hp).1).1).resolve_left (mem_filter.mp hp).2)

omit [NeZero N] in
theorem Axes.bound (ha : Axes A p q r w) :
    (arm A p w).card + (arm A q w).card + (arm A r w).card ≤ A.card := by
  have hs : arm A p w ∪ arm A q w ∪ arm A r w ⊆ A :=
    union_subset (union_subset (filter_subset ..) (filter_subset ..)) (filter_subset ..)
  have h := card_le_card hs
  rwa [card_union_of_disjoint (disjoint_union_left.mpr
    ⟨ha.rot.rot.disjoint.symm,ha.rot.disjoint⟩),card_union_of_disjoint ha.disjoint] at h

theorem dominant_inj (g : Data N p q r t) (hs : IsSpectralPair N A B)
    (hk : A.card = p*q*r*t) (ha : Axes A p q r w)
    (hp : (arm A p w).card ≤ (arm A r w).card)
    (hq : (arm A q w).card ≤ (arm A r w).card)
    {x y} (hx : x ∈ B) (hy : y ∈ B) (hl : red (p*q*r) x = red (p*q*r) y)
    (he : red (r^2) x = red (r^2) y) : x = y := by
  have hr := card_pos.mpr (arm_nonempty (no_fixed g hs hk) w)
  have hbd := ha.bound
  have h1 : ¬Low p A := fun h => by
    have ht := low_small g.rot (A := A) (by rw [hk]; ac_rfl) h w
    omega
  have h2 : ¬Low q A := fun h => by
    have ht := low_small g.rot.rot (A := A) (by rw [hk]; ac_rfl) h w
    omega
  have hred := (red_mult (g.rc.symm.pow_right 2)).mpr ⟨((red_mult g.rc.symm).mp hl).1,he⟩
  have ho := (order_dvd_iff_modEq (Nat.mul_pos g.hp.pos g.hq.pos)
    (show N = p*q*(p*q*r^2) by rw [g.he]; ring)).mpr ((red_eq_iff ..).mp hred)
  by_contra hne
  by_cases hu : addOrderOf (x-y) = p*q
  · exact no_pq g ha hp hq hr (zero_same hs.symm hx hy hne hu)
  have hn : addOrderOf (x-y) ≠ 1 := by
    intro h
    have ht := addOrderOf_dvd_iff_nsmul_eq_zero.mp (dvd_of_eq h)
    rw [one_smul,sub_eq_zero] at ht
    exact hne ht
  rcases order_pair g.hp g.hq ho hu with h|h
  · exact thin g.rot hs.symm h1 _ hx _ hy (((Nat.dvd_prime g.hp).mp h).resolve_left hn)
  · exact thin g.rot.rot hs.symm h2 _ hx _ hy (((Nat.dvd_prime g.hq).mp h).resolve_left hn)
end Cofactor
