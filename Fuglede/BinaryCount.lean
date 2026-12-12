module
public import Fuglede.Reciprocal

/-! Counting with two binary digits and one odd prime square. -/
@[expose] public section
namespace Independent
open Finset FugledeCyclic

variable {q r h d : ℕ} [NeZero h] [NeZero r] {F : ZMod r → Finset (ZMod h)}

def Hit (F : ZMod r → Finset (ZMod h)) (d : ℕ) : Prop :=
  ∃ i j, i ≠ j ∧ ∃ x ∈ F i, ∃ y ∈ F j, addOrderOf (x-y) = d

abbrev pool (F : ZMod r → Finset (ZMod h)) := univ.biUnion F

omit [NeZero h] in
theorem pool_mem {x : ZMod h} : x ∈ pool F ↔ ∃ i, x ∈ F i := by
  simp [pool]

omit [NeZero h] in
theorem pool_many {n : ℕ} (hm : Many F n) : r^2 ≤ (pool F).card := by
  have hd : (↑(univ : Finset (ZMod r)) : Set (ZMod r)).PairwiseDisjoint (exclusive F) :=
    fun t _ u _ htu => exclusive_disjoint F t u htu
  have he : univ.biUnion (exclusive F) ⊆ pool F := by
    intro z hz
    obtain ⟨t,_,ht⟩ := mem_biUnion.mp hz
    exact pool_mem.mpr ⟨t,(mem_filter.mp ht).1⟩
  apply le_trans _ (card_le_card he)
  rw [card_biUnion hd]
  simpa only [sum_const,card_univ,ZMod.card,smul_eq_mul,pow_two] using
    sum_le_sum (s := univ) (fun t _ => hm.2 t)

omit [NeZero h] [NeZero r] in
theorem BinaryRange.four (g : BinaryRange q r) : 4 < r := by
  have := g.sep; have := g.h2q; omega

omit [NeZero h] [NeZero r] in
theorem BinaryRange.odd (g : BinaryRange q r) : Nat.Coprime 2 q :=
  (Nat.coprime_primes Nat.prime_two g.hq).mpr g.h2q.ne

theorem hit_q2 (g : BinaryRange q r) (he : h = (2*q)^2) (hm : Many F (2*q)) :
    Hit F (q^2) := by
  by_contra hn
  have hh : h = q^2*4 := by rw [he]; ring
  have hb (z : ZMod 4) : ((pool F).filter (fun x => red 4 x = z)).card ≤ 2*q := by
    let S := (pool F).filter (fun x => red 4 x = z)
    by_cases hem : S.Nonempty
    case neg => change S.card ≤ _; rw [not_nonempty_iff_eq_empty.mp hem,card_empty]; omega
    obtain ⟨x,hx⟩ := hem
    obtain ⟨i,hi⟩ := pool_mem.mp (mem_filter.mp hx).1
    by_cases hsub : S ⊆ F i
    · exact (card_le_card hsub).trans (hm.1 i)
    obtain ⟨y,hy,hy'⟩ := not_subset.mp hsub
    obtain ⟨j,hj⟩ := pool_mem.mp (mem_filter.mp hy).1
    have hij : i ≠ j := fun e => hy' (e.symm ▸ hj)
    have aux (t l : ZMod r) (u v : ZMod h) (ht : t ≠ l) (hu : u ∈ S) (hv : v ∈ S)
        (hu' : u ∈ F t) (hv' : v ∈ F l) : red (q*4) u = red (q*4) v := by
      have hd := (order_dvd_iff_modEq (pow_pos g.hq.pos 2) hh (x := u) (y := v)).mpr
        ((red_eq_iff ..).mp ((mem_filter.mp hu).2.trans (mem_filter.mp hv).2.symm))
      obtain ⟨k,hk,ho⟩ := (Nat.dvd_prime_pow g.hq).mp hd
      have hk' : k ≠ 2 := fun e => hn ⟨t,l,ht,u,hu',v,hv',by rw [ho,e]⟩
      rw [red_eq_iff,← order_dvd_iff_modEq g.hq.pos
        (show h = q*(q*4) by rw [hh,pow_two,mul_assoc]),ho]
      simpa using pow_dvd_pow q (show k ≤ 1 by omega)
    have hs : S.filter (fun u => red (q*4) u = red (q*4) x) = S := by
      apply filter_eq_self.mpr
      intro u hu
      obtain ⟨t,ht⟩ := pool_mem.mp (mem_filter.mp hu).1
      by_cases h : t = i
      · subst t
        exact (aux i j u y hij hu hy ht hj).trans (aux i j x y hij hx hy hi hj).symm
      exact aux t i u x h hu hx ht hi
    have ht := fiber_le (Nat.mul_pos g.hq.pos (by decide : 0 < 4))
      (show h = q*(q*4) by rw [hh,pow_two,mul_assoc]) S (red (q*4) x)
    rw [hs] at ht
    exact ht.trans (by omega)
  have hle := (pool_many hm).trans (by_boxes (pool F) (red 4) hb)
  rw [ZMod.card] at hle
  have := g.eight
  omega

omit [NeZero r] in
theorem order4q (g : BinaryRange q r) (he : h = (2*q)^2) {x y : ZMod h}
    (h2 : red 2 x ≠ red 2 y) (hq : red q x ≠ red q y) :
    addOrderOf (x-y) = 4*q^2 := by
  have h4 : 2^2 ∣ h := by rw [he,mul_pow]; exact dvd_mul_right ..
  have hq' : q^2 ∣ h := by rw [he,mul_pow]; exact dvd_mul_left ..
  have hu := unit_of_diff Nat.prime_two g.hq ((dvd_pow_self _ (by decide : 2 ≠ 0)).trans h4)
    ((dvd_pow_self _ (by decide : 2 ≠ 0)).trans hq') (show h ∣ 2^2*q^2 by rw [he,mul_pow]) h2 hq
  have hc := (ZMod.isUnit_iff_coprime (x-y).val h).mp (by simpa only [ZMod.natCast_zmod_val] using hu)
  have hh := ZMod.addOrderOf_coe (x-y).val (NeZero.ne h)
  rw [ZMod.natCast_zmod_val,hc.symm.gcd_eq_one,Nat.div_one] at hh
  rw [hh,he,mul_pow]; rfl

def OneParity (F : ZMod r → Finset (ZMod h)) : Prop :=
  ∀ x ∈ pool F, ∀ y ∈ pool F, red 2 x = red 2 y

theorem hit_four_or_one (g : BinaryRange q r) (he : h = (2*q)^2) (hm : Many F (2*q)) :
    Hit F (4*q^2) ∨ OneParity F := by
  by_cases hn : Hit F (4*q^2)
  · exact Or.inl hn
  right
  intro x hx y hy
  by_contra hxy
  have haux (u v : ZMod h) (hu : u ∈ pool F) (huv : red 2 u ≠ red 2 v) :
      ((pool F).filter (fun z => red 2 z = red 2 v)).card ≤ 4*q := by
    obtain ⟨i,hi⟩ := pool_mem.mp hu
    let T := (pool F).filter (fun z => red 2 z = red 2 v ∧ red q z = red q u)
    have ht : T.card ≤ 2*q := by
      by_cases hh : T.Nonempty
      case neg => simp [not_nonempty_iff_eq_empty.mp hh]
      obtain ⟨a,ha⟩ := hh
      have heq : T.filter (fun z => red (2*q) z = red (2*q) a) = T := by
        apply filter_eq_self.mpr
        intro z hz
        obtain ⟨_,hz1,hz2⟩ := mem_filter.mp hz
        obtain ⟨_,ha1,ha2⟩ := mem_filter.mp ha
        exact (red_eq_iff ..).mpr ((Nat.modEq_and_modEq_iff_modEq_mul g.odd).mp
          ⟨(red_eq_iff ..).mp (hz1.trans ha1.symm),(red_eq_iff ..).mp (hz2.trans ha2.symm)⟩)
      have hl := fiber_le (Nat.mul_pos (by decide : 0 < 2) g.hq.pos)
        (he.trans (pow_two _)) T (red (2*q) a)
      rwa [heq] at hl
    have hsub : (pool F).filter (fun z => red 2 z = red 2 v) ⊆ F i ∪ T := by
      intro z hz
      obtain ⟨hz,hzv⟩ := mem_filter.mp hz
      obtain ⟨j,hj⟩ := pool_mem.mp hz
      by_cases hh : i = j
      · exact mem_union_left _ (hh.symm ▸ hj)
      have ht : red q z = red q u := by
        by_contra hn'
        exact hn ⟨i,j,hh,u,hi,z,hj,order4q g he (by rwa [hzv]) (Ne.symm hn')⟩
      exact mem_union_right _ (mem_filter.mpr ⟨hz,hzv,ht⟩)
    apply (card_le_card hsub).trans
    exact (card_union_le _ _).trans (by have := hm.1 i; omega)
  have h2 (a b c : ZMod 2) (hab : a ≠ b) : c = a ∨ c = b := by
    revert a b c; decide
  have hle := by_boxes (pool F) (red 2) (b := 4*q) (by
    intro z
    rcases h2 _ _ z hxy with h|h
    · rw [h]; exact haux y x hy (Ne.symm hxy)
    · rw [h]; exact haux x y hx hxy)
  rw [ZMod.card] at hle
  have hh := pool_many hm
  have ht := g.eight
  omega

end Independent
