module
public import Fuglede.BinaryFourier

@[expose] public section
namespace Independent
open Finset FugledeCyclic
variable {q r h : ℕ} [NeZero h] [NeZero r] {F G : ZMod r → Finset (ZMod h)}

structure FullLines (F : ZMod r → Finset (ZMod h)) (q : ℕ) : Prop where
  full : ∀ i, (F i).card = 2*q
  line : ∀ i, ∃ x ∈ F i, ∃ y ∈ F i, addOrderOf (x-y) = q
  large : 2*q*r ≤ (pool F).card

theorem lines_of_period (g : BinaryRange q r) (he : h = (2*q)^2) (hf : Many F (2*q))
    (hp : ∀ i j, PeriodDiff (4*q) (F i) (F j)) : FullLines F q := by
  have hh : h = q*(4*q) := by rw [he]; ring
  have hd : 4*q ∣ h := by rw [hh]; exact dvd_mul_left ..
  have hdiv : q ∣ h := by rw [hh]; exact dvd_mul_right ..
  have hsize := box_size hh
  have : Fact r.Prime := ⟨g.hr⟩
  have hall (i) (x : ZMod h) (hx : x ∈ exclusive F i) :
      fiber univ (4*q) x ⊆ exclusive F i := by
    intro y hy
    obtain ⟨hx,hx'⟩ := mem_filter.mp hx
    have hp' (j) (h : j ≠ i) : y ∈ F i \ F j :=
      (hp i j).sdiff_dvd hd (mem_sdiff.mpr ⟨hx,hx' j h⟩) (mem_filter.mp hy).2
    obtain ⟨j,hj⟩ := exists_ne i
    exact mem_filter.mpr ⟨(mem_sdiff.mp (hp' j hj)).1,fun l hl => (mem_sdiff.mp (hp' l hl)).2⟩
  have hmany (i) : 2*q ≤ (exclusive F i).card := by
    obtain ⟨x,hx⟩ := card_pos.mp (g.hr.pos.trans_le (hf.2 i))
    obtain ⟨y,hy,hny⟩ := exists_mem_notMem_of_card_lt_card
      ((hsize x).trans_lt (g.hqr.trans_le (hf.2 i)))
    have hdis : Disjoint (fiber univ (4*q) x) (fiber univ (4*q) y) := by
      apply disjoint_left.mpr
      intro z hz hz'
      apply hny
      exact mem_filter.mpr ⟨mem_univ _,
        (mem_filter.mp hz').2.symm.trans (mem_filter.mp hz).2⟩
    have hle := card_le_card (union_subset (hall i x hx) (hall i y hy))
    rwa [card_union_of_disjoint hdis,hsize,hsize,← two_mul] at hle
  have hf' (i) : 2*q ≤ (F i).card := (hmany i).trans (card_le_card (filter_subset ..))
  refine ⟨fun i => le_antisymm (hf.1 i) (hf' i),?_,?_⟩
  · intro i
    obtain ⟨x,hx⟩ := card_pos.mp (g.hr.pos.trans_le (hf.2 i))
    let z := (↑(4*q) : ZMod h)
    have h0 : red (4*q) (z+x) = red (4*q) x := by
      rw [red_eq hd,red_eq hd,map_add]
      simp only [z,map_natCast,ZMod.natCast_self,zero_add]
    have hy := hall i x hx (show z+x ∈ fiber univ (4*q) x from mem_filter.mpr ⟨mem_univ _,h0⟩)
    refine ⟨z+x,(mem_filter.mp hy).1,x,(mem_filter.mp hx).1,?_⟩
    have ho := order_div hdiv
    rw [show h/q = 4*q by rw [hh,Nat.mul_div_cancel_left _ g.hq.pos]] at ho
    rw [add_sub_cancel_right]
    exact ho
  · have hd' : (↑(univ : Finset (ZMod r)) : Set (ZMod r)).PairwiseDisjoint (exclusive F) :=
      fun t _ u _ htu => exclusive_disjoint F t u htu
    have hsub : univ.biUnion (exclusive F) ⊆ pool F := by
      intro z hz
      obtain ⟨t,_,ht⟩ := mem_biUnion.mp hz
      exact pool_mem.mpr ⟨t,(mem_filter.mp ht).1⟩
    apply le_trans _ (card_le_card hsub)
    rw [card_biUnion hd']
    simpa only [sum_const,card_univ,ZMod.card,smul_eq_mul,mul_comm r] using
      sum_le_sum (s := univ) (fun t _ => hmany t)

theorem must_hit (g : BinaryRange q r) (he : h = (2*q)^2)
    (hf : Many F (2*q)) (hg : Many G (2*q)) (hc : CrossEq G F)
    (h4 : Hit G (4*q^2)) : Hit F (4*q^2) ∧ Hit F (2*q^2) := by
  have h2 : Hit F (2*q^2) := by
    by_contra hn
    obtain ⟨hm,hl⟩ := parity_sizes g he hf hn
    have hp := binary_period g he hc hg h4 (Or.inr hm)
    exact hl.not_ge (lines_of_period g he hf hp).large
  refine ⟨?_,h2⟩
  rcases hit_four_or_one g he hf with h|hpar
  · exact h
  have hmiss : MissingFour F := by
    obtain ⟨x,hx⟩ := card_pos.mp ((pow_pos g.hr.pos 2).trans_le (pool_many hf))
    have hd : 2 ∣ h := by rw [he,mul_pow]; exact dvd_mul_of_dvd_left (by decide : 2 ∣ 2^2) _
    refine ⟨x+1,?_⟩
    intro z hz hz4
    have hz2 := (red_eq_iff ..).mpr (((red_eq_iff ..).mp hz4).of_dvd (by decide : 2 ∣ 4))
    have hh := (hpar x hx z hz).trans hz2
    rw [red_eq hd,red_eq hd,map_add,map_one] at hh
    exact one_ne_zero (add_left_cancel (hh.symm.trans (add_zero _).symm))
  have hbig := (lines_of_period g he hf (binary_period g he hc hg h4 (Or.inr hmiss))).large
  obtain ⟨x,hx⟩ := card_pos.mp ((pow_pos g.hr.pos 2).trans_le (pool_many hf))
  have hh := fiber_le (by decide : 0 < 2)
    (show h = 2*q^2*2 by rw [he]; ring) (pool F) (red 2 x)
  rw [filter_eq_self.mpr (fun y hy => hpar y hy x hx)] at hh
  have hlt := Nat.mul_lt_mul_of_pos_left g.hqr (Nat.mul_pos (by decide : 0 < 2) g.hq.pos)
  rw [pow_two,← mul_assoc] at hh
  exact (hlt.not_ge (hbig.trans hh)).elim

theorem lines_or_parity (g : BinaryRange q r) (he : h = (2*q)^2)
    (hf : Many F (2*q)) (hg : Many G (2*q)) (hc : CrossEq G F) (hd : CrossEq F G) :
    (FullLines F q ∧ FullLines G q) ∨ (OneParity F ∧ OneParity G) := by
  by_cases h4 : Hit G (4*q^2) ∨ Hit F (4*q^2)
  · have hb : Hit G (4*q^2) ∧ Hit F (4*q^2) := by
      rcases h4 with h|h
      · exact ⟨h,(must_hit g he hf hg hc h).1⟩
      · exact ⟨(must_hit g he hg hf hd h).1,h⟩
    have h1 := (must_hit g he hf hg hc hb.1).2
    have h2 := (must_hit g he hg hf hd hb.2).2
    exact Or.inl ⟨lines_of_period g he hf (binary_period g he hc hg hb.1 (Or.inl h2)),
      lines_of_period g he hg (binary_period g he hd hf hb.2 (Or.inl h1))⟩
  exact Or.inr ⟨(hit_four_or_one g he hf).resolve_left (fun h => h4 (Or.inr h)),
    (hit_four_or_one g he hg).resolve_left (fun h => h4 (Or.inl h))⟩

end Independent
