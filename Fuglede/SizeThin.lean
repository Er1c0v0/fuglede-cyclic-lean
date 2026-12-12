module
public import Fuglede.SizeOdd

/-! Thinning keeps one representative of each residue modulo four. -/
@[expose] public section
namespace Independent.Sizes
open Finset FugledeCyclic

variable {q r h n : ℕ} [NeZero h] [NeZero r] {F G : ZMod r → Finset (ZMod h)}

omit [NeZero h] [NeZero r] in
theorem small_reps (S : Finset (ZMod h)) :
    ∃ T ⊆ S, T.card ≤ 4 ∧ ∀ x ∈ S, ∃ y ∈ T, red 4 y = red 4 x := by
  let K := S.image (red 4)
  have aux (u : K) : ∃ x ∈ S, red 4 x = u.val := mem_image.mp u.property
  choose f hf hg using aux
  let T := univ.image f
  refine ⟨T, image_subset_iff.mpr (fun i _ => hf i), ?_, ?_⟩
  · have ht := (card_image_le (s := univ) (f := f))
    rw [card_univ,Fintype.card_coe] at ht
    exact ht.trans (by simpa only [ZMod.card] using card_le_univ K)
  · intro x hx
    let i : K := ⟨red 4 x,mem_image_of_mem _ hx⟩
    exact ⟨f i,mem_image_of_mem _ (mem_univ i),hg i⟩

omit [NeZero h] in
theorem thin (hm : Many F n) (hsize : r+4 ≤ 2*q) :
    ∃ X : ZMod r → Finset (ZMod h), Many X (2*q) ∧
      (∀ i, X i ⊆ F i) ∧ ∀ x ∈ pool F, ∃ y ∈ pool X, red 4 y = red 4 x := by
  choose T ht hcard hrep using fun i => small_reps (F i)
  choose E he hec using fun i => exists_subset_card_eq (hm.2 i)
  let X := fun i => E i ∪ T i
  have hsub (i) : X i ⊆ F i := union_subset ((he i).trans (filter_subset ..)) (ht i)
  refine ⟨X,⟨fun i => (card_union_le _ _).trans ((Nat.add_le_add (hec i).le (hcard i)).trans hsize),?_⟩,
    hsub,?_⟩
  · intro i
    apply (hec i).ge.trans
    apply card_le_card
    intro x hx
    exact mem_filter.mpr ⟨mem_union_left _ hx,fun l hl h => (mem_filter.mp (he i hx)).2 l hl (hsub l h)⟩
  · intro x hx
    obtain ⟨i,hi⟩ := pool_mem.mp hx
    obtain ⟨y,hy,hx'⟩ := hrep i x hi
    exact ⟨y,pool_mem.mpr ⟨i,mem_union_right _ hy⟩,hx'⟩

omit [NeZero h] [NeZero r] in
theorem hit_mono {d} (hm : ∀ i, F i ⊆ G i) (hh : Hit F d) : Hit G d := by
  obtain ⟨i,j,hij,x,hx,y,hy,ho⟩ := hh
  exact ⟨i,j,hij,x,hm i hx,y,hm j hy,ho⟩

theorem thin_period (g : BinaryRange q r) (he : h = (2*q)^2)
    (hc : CrossEq F G) (hf : Many F n) (hs : r+4 ≤ 2*q) (h4 : Hit F (4*q^2))
    (hh : Hit F (2*q^2) ∨ MissingFour G) (i j : ZMod r) :
    PeriodDiff (4*q) (G i) (G j) := by
  intro z hz
  obtain ⟨X,hx,hsub,_⟩ := thin hf hs
  have hq := hit_mono hsub (hit_q2 g he hx)
  rcases binary_orders g he hz with h|h|h
  · exact hit_coeff hc hq h i j
  · rcases hh with h2|hm
    · exact hit_coeff hc h2 h i j
    · exact recover_two g he hc hq h4 hm h i j
  · exact hit_coeff hc h4 h i j

theorem thin_four (g : BinaryRange q r) (he : h = (2*q)^2)
    (hm : Many F n) (hs : r+4 ≤ 2*q) : Hit F (4*q^2) ∨ OneParity F := by
  obtain ⟨X,hx,hsub,hrep⟩ := thin hm hs
  rcases hit_four_or_one g he hx with h|h
  · exact Or.inl (hit_mono hsub h)
  right
  intro x hx y hy
  obtain ⟨a,ha,he1⟩ := hrep x hx
  obtain ⟨b,hb,he2⟩ := hrep y hy
  simpa only [red_red (by decide : 2 ∣ 4)] using
    (congrArg (red 2) he1.symm).trans ((show red 2 (red 4 a) = red 2 (red 4 b) by
      rw [red_red (by decide : 2 ∣ 4),red_red (by decide : 2 ∣ 4)]; exact h a ha b hb).trans
      (congrArg (red 2) he2))

theorem periodic_big (g : BinaryRange q r) (he : h = (2*q)^2) (hf : Many F n)
    (hp : ∀ i j, PeriodDiff (4*q) (F i) (F j)) : ∀ i, 2*q ≤ (exclusive F i).card := by
  have hh : h = q*(4*q) := by rw [he]; ring
  have hd : 4*q ∣ h := by rw [hh]; exact dvd_mul_left ..
  have hdiv : q ∣ h := by rw [hh]; exact dvd_mul_right ..
  have hsize := box_size hh
  have hall (i) := period_exclusive g.hr (s := 4*q) (X := F)
    (fun u v _ hx _ hxy => (hp u v).sdiff_dvd hd hx hxy) i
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
    have hle := card_le_card (union_subset ((hall i).sub hx) ((hall i).sub hy))
    rwa [card_union_of_disjoint hdis,hsize,hsize,← two_mul] at hle
  exact hmany

omit [NeZero h] in
theorem big_family (g : BinaryRange q r) (hf : ∀ i, 2*q ≤ (exclusive F i).card) :
    ∃ X : ZMod r → Finset (ZMod h), Many X (2*q) ∧
      (∀ i, X i ⊆ F i) ∧ 2*q*r ≤ (pool X).card := by
  choose X hx hxc using fun i => exists_subset_card_eq (hf i)
  have hsub (i) : X i ⊆ F i := (hx i).trans (filter_subset ..)
  have hd : (↑(univ : Finset (ZMod r)) : Set (ZMod r)).PairwiseDisjoint X :=
    fun i _ j _ hij => (exclusive_disjoint F i j hij).mono (hx i) (hx j)
  refine ⟨X,⟨fun i => (hxc i).le,?_⟩,hsub,?_⟩
  · intro i
    apply (g.hrn.le.trans (hxc i).ge).trans
    apply card_le_card
    intro x h
    exact mem_filter.mpr ⟨h, fun j hj ht => (mem_filter.mp (hx i h)).2 j hj (hsub j ht)⟩
  · rw [pool,card_biUnion hd]
    simp only [hxc,sum_const,card_univ,ZMod.card,smul_eq_mul,mul_comm r,le_refl]

theorem must_hit (g : BinaryRange q r) (he : h = (2*q)^2) (hs : r+4 ≤ 2*q)
    (hf : Many F n) (hg : Many G n) (hc : CrossEq G F)
    (h4 : Hit G (4*q^2)) : Hit F (4*q^2) ∧ Hit F (2*q^2) := by
  have h2 : Hit F (2*q^2) := by
    by_contra hn
    obtain ⟨X,hx,hsub,hp⟩ := thin hf hs
    obtain ⟨⟨b,hb⟩,_⟩ := parity_sizes g he hx (fun h => hn (hit_mono hsub h))
    have hmiss : MissingFour F := by
      refine ⟨b,fun x h h' => ?_⟩
      obtain ⟨y,hy,hy'⟩ := hp x h
      exact hb y hy (hy'.trans h')
    have hp' := thin_period g he hc hg hs h4 (Or.inr hmiss)
    obtain ⟨Y,hy,hsub',hbig⟩ := big_family g (periodic_big g he hf hp')
    exact (parity_sizes g he hy (fun h => hn (hit_mono hsub' h))).2.not_ge hbig
  refine ⟨?_,h2⟩
  rcases thin_four g he hf hs with h|hpar
  · exact h
  obtain ⟨x,hx⟩ := card_pos.mp ((pow_pos g.hr.pos 2).trans_le (pool_many hf))
  have hmiss : MissingFour F := by
    have hd : 2 ∣ h := by rw [he,mul_pow]; exact dvd_mul_of_dvd_left (by decide : 2 ∣ 2^2) _
    refine ⟨x+1,?_⟩
    intro z hz hz4
    have hz2 := (red_eq_iff ..).mpr (((red_eq_iff ..).mp hz4).of_dvd (by decide : 2 ∣ 4))
    have hh := (hpar x hx z hz).trans hz2
    rw [red_eq hd,red_eq hd,map_add,map_one] at hh
    exact one_ne_zero (add_left_cancel (hh.symm.trans (add_zero _).symm))
  obtain ⟨X,_,hsub,hbig⟩ := big_family g
    (periodic_big g he hf (thin_period g he hc hg hs h4 (Or.inr hmiss)))
  have hh := fiber_le (by decide : 0 < 2)
    (show h = 2*q^2*2 by rw [he]; ring) (pool F) (red 2 x)
  rw [filter_eq_self.mpr (fun y hy => hpar y hy x hx)] at hh
  have hlt := Nat.mul_lt_mul_of_pos_left g.hqr (Nat.mul_pos (by decide : 0 < 2) g.hq.pos)
  rw [pow_two,← mul_assoc] at hh
  exact (hlt.not_ge (hbig.trans ((card_le_card (biUnion_mono fun i _ => hsub i)).trans hh))).elim

theorem binary_parity (g : BinaryRange q r) (he : h = (2*q)^2) (hs : r+4 ≤ 2*q)
    (hf : Many F n) (hg : Many G n) (hc : CrossEq G F) (hd : CrossEq F G)
    (ha : Avoid F q ∨ Avoid G q) : OneParity F ∧ OneParity G := by
  by_cases h4 : Hit G (4*q^2) ∨ Hit F (4*q^2)
  · have hb : Hit G (4*q^2) ∧ Hit F (4*q^2) := by
      rcases h4 with h|h
      · exact ⟨h,(must_hit g he hs hf hg hc h).1⟩
      · exact ⟨(must_hit g he hs hg hf hd h).1,h⟩
    have hdv : h = q*(4*q) := by rw [he]; ring
    have hd' : 4*q ∣ h := by rw [hdv]; exact dvd_mul_left ..
    exfalso
    rcases ha with ha|ha
    · have hp := thin_period g he hc hg hs hb.1 (Or.inl (must_hit g he hs hg hf hd hb.2).2)
      exact whole_ne_avoid g.hq hdv ha (card_pos.mp (g.hr.pos.trans_le (hf.2 0)))
        (period_exclusive g.hr (fun i j _ hx _ hxy => (hp i j).sdiff_dvd hd' hx hxy) 0)
    · have hp := thin_period g he hd hf hs hb.2 (Or.inl (must_hit g he hs hf hg hc hb.1).2)
      exact whole_ne_avoid g.hq hdv ha (card_pos.mp (g.hr.pos.trans_le (hg.2 0)))
        (period_exclusive g.hr (fun i j _ hx _ hxy => (hp i j).sdiff_dvd hd' hx hxy) 0)
  exact ⟨(thin_four g he hf hs).resolve_left (fun h => h4 (Or.inr h)),
    (thin_four g he hg hs).resolve_left (fun h => h4 (Or.inl h))⟩

end Independent.Sizes
