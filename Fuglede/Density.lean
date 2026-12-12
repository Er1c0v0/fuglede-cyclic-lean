module
public import Fuglede.ThirdPrime

/-! Counting cross-label differences in a cyclic square. -/
@[expose] public section
namespace Independent
open Finset FugledeCyclic

structure Range3 (p q r : ℕ) : Prop where
  hp : p.Prime
  hq : q.Prime
  hr : r.Prime
  hpq : p < q
  hqr : q < r
  hrn : r < p*q
  hp2 : p^2 < r
  hrp : r < 2*p^2
  hq2 : q^2 < 2*r
  hbox : p*q^2 < (2*r-q^2)*(r-p^2)
  hsquare : p^2*(p*q) < r^2
  hmix : 2*(p+q)*(p*q) < r^2
  hhalf : p*q < 2*r
  hgap : (p*q)^3 < (r*(r-1))^2

variable {p q r h d s : ℕ}

/-- The intermediate range, with no further size assumptions. -/
structure Gap3 (p q r : ℕ) : Prop where
  hp : p.Prime
  hq : q.Prime
  hr : r.Prime
  hpq : p < q
  hqr : q < r
  hrn : r < p*q

theorem Range3.gap (g : Range3 p q r) : Gap3 p q r :=
  ⟨g.hp,g.hq,g.hr,g.hpq,g.hqr,g.hrn⟩

theorem Gap3.cop (g : Gap3 p q r) : r.Coprime (p*q) :=
  ((Nat.coprime_primes g.hr g.hp).mpr (g.hpq.trans g.hqr).ne').mul_right
    ((Nat.coprime_primes g.hr g.hq).mpr g.hqr.ne')

theorem Gap3.rbig (g : Gap3 p q r) : p*q < r*(r-1) := by
  have h := g.hpq
  have k := g.hqr
  rw [mul_comm r]
  exact (Nat.mul_lt_mul_of_pos_left k g.hp.pos).trans_le
    (Nat.mul_le_mul_right r (by omega))

theorem Range3.cop (g : Range3 p q r) : r.Coprime (p*q) :=
  ((Nat.coprime_primes g.hr g.hp).mpr (g.hpq.trans g.hqr).ne').mul_right
    ((Nat.coprime_primes g.hr g.hq).mpr g.hqr.ne')

theorem Range3.rbig (g : Range3 p q r) : p*q < r*(r-1) := by
  have h := g.hpq
  have k := g.hqr
  rw [mul_comm r]
  exact (Nat.mul_lt_mul_of_pos_left k g.hp.pos).trans_le
    (Nat.mul_le_mul_right r (by omega))

theorem fiber_le [NeZero h] (hs : 0 < s) (he : h = d*s)
    (T : Finset (ZMod h)) (z : ZMod s) :
    (T.filter (fun x => red s x = z)).card ≤ d := by
  let U := T.filter (fun x => red s x = z)
  let f : U → Fin d := fun x =>
    ⟨x.val.val / s, (Nat.div_lt_iff_lt_mul hs).mpr (he ▸ x.val.val_lt)⟩
  have hi : Function.Injective f := by
    intro x y hxy
    have h1 : x.val.val / s = y.val.val / s := congrArg Fin.val hxy
    have h2 : x.val.val % s = y.val.val % s :=
      (red_eq_iff ..).mp ((mem_filter.mp x.property).2.trans (mem_filter.mp y.property).2.symm)
    apply Subtype.ext
    apply ZMod.val_injective
    exact (Nat.mod_add_div _ s).symm.trans (by rw [h1,h2,Nat.mod_add_div])
  simpa only [Fintype.card_coe, Fintype.card_fin, U] using Fintype.card_le_of_injective f hi

theorem by_boxes {ι κ : Type} [DecidableEq κ] [Fintype κ]
    (S : Finset ι) (f : ι → κ) {b : ℕ} (hb : ∀ i, (S.filter (fun x => f x = i)).card ≤ b) :
    S.card ≤ Fintype.card κ * b := by
  rw [card_eq_sum_card_fiberwise (t := univ) (f := f) (by intro i _; simp)]
  simpa only [sum_const,card_univ,smul_eq_mul] using
    sum_le_sum (s := univ) (fun i _ => hb i)

variable [NeZero h]

/-- Several labels with exactly r representatives each. -/
structure Painted (h r : ℕ) [NeZero h] [NeZero r] where
  U : Finset (ZMod h)
  tag : ZMod h → ZMod r
  size : U.card = r^2
  each : ∀ t, (U.filter (fun x => tag x = t)).card = r

variable [NeZero r]

def Painted.Cross (C : Painted h r) (d : ℕ) : Prop :=
  ∃ x ∈ C.U, ∃ y ∈ C.U, C.tag x ≠ C.tag y ∧ addOrderOf (x-y) = d

theorem mono_large {ι κ : Type} [DecidableEq κ]
    (S : Finset ι) (f : ι → κ) (l : ι → ZMod r)
    (hn : ∀ x ∈ S, ∀ y ∈ S, l x ≠ l y → f x = f y)
    (ht : ∀ t, (S.filter (fun x => f x = t)).card < S.card) :
    ∃ t, ∀ x ∈ S, l x = t := by
  by_contra! hh
  obtain ⟨x,hx,_⟩ := hh 0
  obtain ⟨y,hy,hyx⟩ := hh (l x)
  have he : S.filter (fun i => f i = f x) = S := by
    apply filter_eq_self.mpr
    intro z hz
    by_cases h : l z = l x
    · exact (hn z hz y hy (h ▸ hyx.symm)).trans (hn y hy x hx hyx)
    · exact hn z hz x hx h
  exact (ht (f x)).ne (congrArg card he)

theorem Painted.box_mono (C : Painted h r) (hp : p.Prime) (hs : 0 < s)
    (he : h = p^2*s) (hn : ¬ C.Cross (p^2)) (z : ZMod s)
    (hb : p < (C.U.filter (fun x => red s x = z)).card) :
    ∃ t, ∀ x ∈ C.U, red s x = z → C.tag x = t := by
  let S := C.U.filter (fun x => red s x = z)
  have hs' := Nat.mul_pos hp.pos hs
  have hr (x y : ZMod h) (hx : x ∈ S) (hy : y ∈ S) (ht : C.tag x ≠ C.tag y) :
      red (p*s) x = red (p*s) y := by
    obtain ⟨hx,hx'⟩ := mem_filter.mp hx
    obtain ⟨hy,hy'⟩ := mem_filter.mp hy
    have hd := (order_dvd_iff_modEq (pow_pos hp.pos 2) he).mpr
      ((red_eq_iff ..).mp (hx'.trans hy'.symm))
    obtain ⟨k,hk,hord⟩ := (Nat.dvd_prime_pow hp).mp hd
    have hk2 : k ≠ 2 := fun e => hn ⟨x,hx,y,hy,ht,by rw [hord,e]⟩
    have he' : h = p * (p*s) := by rw [he,pow_two,mul_assoc]
    rw [red_eq_iff,← order_dvd_iff_modEq hp.pos he',hord]
    simpa using pow_dvd_pow p (show k ≤ 1 by omega)
  have hf (t : ZMod (p*s)) : (S.filter (fun i => red (p*s) i = t)).card < S.card :=
    (fiber_le hs' (show h = p * (p*s) by rw [he,pow_two,mul_assoc]) S t).trans_lt hb
  obtain ⟨t,ht⟩ := mono_large S (red (p*s)) C.tag (fun x hx y hy => hr x y hx hy) hf
  exact ⟨t, fun x hx hz => ht x (mem_filter.mpr ⟨hx,hz⟩)⟩

theorem Painted.large_square (C : Painted h r) (hp : p.Prime) (hs : 0 < s)
    (he : h = p^2*s) (hpr : p < r) (hsr : s < r) : C.Cross (p^2) := by
  have : NeZero s := ⟨hs.ne'⟩
  by_contra hn
  have hle (z : ZMod s) : (C.U.filter (fun x => red s x = z)).card ≤ r := by
    by_cases hb : (C.U.filter (fun x => red s x = z)).card ≤ p
    · exact hb.trans hpr.le
    obtain ⟨t,ht⟩ := C.box_mono hp hs he hn z (lt_of_not_ge hb)
    exact (card_le_card (show C.U.filter (fun x => red s x = z) ⊆
      C.U.filter (fun x => C.tag x = t) by
        intro x hx
        obtain ⟨hx,hx'⟩ := mem_filter.mp hx
        exact mem_filter.mpr ⟨hx,ht x hx hx'⟩)).trans_eq (C.each t)
  have hu := by_boxes C.U (red s) hle
  rw [ZMod.card,C.size,pow_two] at hu
  exact (Nat.mul_lt_mul_of_pos_right hsr (NeZero.pos _)).not_ge hu

theorem Painted.small_square (C : Painted h r) (hp : p.Prime) (hs : 0 < s)
    (he : h = p^2*s) (hpr : p^2 < r) (hrp : r < 2*p^2)
    (hbox : p*s < (2*r-s)*(r-p^2)) : C.Cross (p^2) := by
  classical
  have : NeZero s := ⟨hs.ne'⟩
  by_contra hn
  let box (z : ZMod s) := C.U.filter (fun x => red s x = z)
  let big := univ.filter (fun z => p < (box z).card)
  have hall : ∀ z : ZMod s, ∃ t, z ∈ big → ∀ x ∈ C.U, red s x = z → C.tag x = t := by
    intro z
    by_cases hz : z ∈ big
    · obtain ⟨t,ht⟩ := C.box_mono hp hs he hn z (mem_filter.mp hz).2
      exact ⟨t,fun _ => ht⟩
    · exact ⟨0,fun h => (hz h).elim⟩
  choose f hf using hall
  let small := C.U.filter (fun x => red s x ∉ big)
  let count := fun t => (big.filter (fun z => f z = t)).card
  let nsmall := fun t => (small.filter (fun x => C.tag x = t)).card
  have hsmall : small.card ≤ p*s := by
    have hlt (z : ZMod s) : (small.filter (fun x => red s x = z)).card ≤ p := by
      by_cases hz : z ∈ big
      · have hem : small.filter (fun x => red s x = z) = ∅ := by
          apply eq_empty_of_forall_notMem
          intro x hx
          obtain ⟨hx,hx'⟩ := mem_filter.mp hx
          exact (mem_filter.mp hx).2 (hx'.symm ▸ hz)
        rw [hem,card_empty]; exact Nat.zero_le _
      · have hle : (box z).card ≤ p :=
          le_of_not_gt (fun h => hz (mem_filter.mpr ⟨mem_univ _,h⟩))
        exact (card_le_card (filter_subset_filter _ (filter_subset ..))).trans hle
    simpa only [ZMod.card,mul_comm s p] using by_boxes small (red s) hlt
  have hl (t : ZMod r) : 2*(r-p^2) ≤ nsmall t + count t * (r-p^2) := by
    let V := C.U.filter (fun x => C.tag x = t)
    let E := V.filter (fun x => red s x ∈ big)
    have hva : E.card + nsmall t = r := by
      have hs' : V.filter (fun x => red s x ∉ big) = small.filter (fun x => C.tag x = t) := by
        ext x
        simp only [V,small,mem_filter]
        tauto
      unfold nsmall
      rw [← hs',show E = _ from rfl,card_filter_add_card_filter_not]
      exact C.each t
    have hvc : E.card ≤ count t * p^2 := by
      have hm : Set.MapsTo (red s) (↑E : Set (ZMod h))
          ↑(big.filter (fun z => f z = t)) := by
        intro x hx
        obtain ⟨hx,hz⟩ := mem_filter.mp hx
        obtain ⟨hx,ht⟩ := mem_filter.mp hx
        exact mem_filter.mpr ⟨hz,(hf _ hz x hx rfl).symm.trans ht⟩
      rw [card_eq_sum_card_fiberwise hm]
      simpa only [count, sum_const, smul_eq_mul] using
        (sum_le_sum (s := big.filter (fun z => f z = t)) (fun z _ => fiber_le hs he E z))
    by_cases h2 : 2 ≤ count t
    · exact (Nat.mul_le_mul_right (r-p^2) h2).trans (Nat.le_add_left _ _)
    have heq : count t = 0 ∨ count t = 1 := by omega
    rcases heq with h|h <;> rw [h] at hvc ⊢ <;> simp only [zero_mul,one_mul] at hvc ⊢ <;> omega
  have hh := sum_le_sum (s := univ) (fun t _ => hl t)
  have hns : ∑ t, nsmall t = small.card :=
    (card_eq_sum_card_fiberwise (f := C.tag) (by intro i _; simp)).symm
  have hnc : ∑ t, count t = big.card :=
    (card_eq_sum_card_fiberwise (f := f) (by intro i _; simp)).symm
  rw [sum_const,card_univ,ZMod.card,smul_eq_mul,sum_add_distrib,hns,← sum_mul,hnc,
    ← mul_assoc,mul_comm r 2] at hh
  have hbc : big.card ≤ s := by simpa only [ZMod.card] using card_le_univ big
  have hle := hh.trans (Nat.add_le_add hsmall (Nat.mul_le_mul_right _ hbc))
  rw [Nat.sub_mul] at hbox
  omega

omit [NeZero h] [NeZero r] in
theorem smaller_order {k l : ℕ} (g : Range3 p q r) (he : h = (p*q)^2)
    (hd : p*q*k ∣ h) (ha : l ∣ p*q*k) (hne : l ≠ p*q*k) :
    l ∣ p*k ∨ l ∣ q*k := by
  obtain ⟨w,hw⟩ := ha
  obtain ⟨z,hz,hzw⟩ := Nat.exists_prime_and_dvd (show w ≠ 1 by
    rintro rfl; rw [mul_one] at hw; exact hne hw.symm)
  have hzh : z ∣ (p*q)^2 := by
    rw [← he]
    apply dvd_trans _ hd
    rw [hw]
    exact dvd_mul_of_dvd_right hzw _
  have hl : z*l ∣ p*q*k := by rw [hw,mul_comm z l]; exact Nat.mul_dvd_mul_left _ hzw
  rcases hz.dvd_mul.mp (hz.dvd_of_dvd_pow hzh) with hf | hf
  · have hzp := (Nat.prime_dvd_prime_iff_eq hz g.hp).mp hf
    rw [hzp,mul_assoc] at hl
    exact Or.inr (Nat.dvd_of_mul_dvd_mul_left g.hp.pos hl)
  · have hzq := (Nat.prime_dvd_prime_iff_eq hz g.hq).mp hf
    rw [hzq,mul_comm p q,mul_assoc] at hl
    exact Or.inl (Nat.dvd_of_mul_dvd_mul_left g.hq.pos hl)

theorem Painted.mixed (C : Painted h r) (g : Range3 p q r) (he : h = (p*q)^2)
    {k : ℕ} (hk : 0 < k) (hs : 0 < s) (hks : k*s = p*q) (hsq : s ≤ q) :
    C.Cross (p*q*k) := by
  have : NeZero s := ⟨hs.ne'⟩
  have hm : h = p*q*k*s := by rw [mul_assoc (p*q), hks,he,pow_two]
  by_contra hn
  have hb (i : ZMod s) :
      (C.U.filter (fun x => red s x = i)).card ≤ max r (2*((p+q)*k)) := by
    let V := C.U.filter (fun x => red s x = i)
    by_cases hm' : ∃ t, ∀ x ∈ V, C.tag x = t
    · obtain ⟨t,ht⟩ := hm'
      have hu : V ⊆ C.U.filter (fun x => C.tag x = t) :=
        fun x hx => mem_filter.mpr ⟨(mem_filter.mp hx).1,ht x hx⟩
      exact ((card_le_card hu).trans_eq (C.each t)).trans (le_max_left ..)
    push Not at hm'
    obtain ⟨x,hx,_⟩ := hm' 0
    obtain ⟨y,hy,hyx⟩ := hm' (C.tag x)
    let bad (z : ZMod h) :=
      (V.filter (fun w => red (q*s) w = red (q*s) z)) ∪
      (V.filter (fun w => red (p*s) w = red (p*s) z))
    have hq' : h = p*k*(q*s) := by rw [hm]; ac_rfl
    have hp' : h = q*k*(p*s) := by rw [hm]; ac_rfl
    have small (z) : (bad z).card ≤ (p+q)*k := by
      rw [add_mul]
      exact (card_union_le _ _).trans (Nat.add_le_add
        (fiber_le (Nat.mul_pos g.hq.pos hs) hq' V _)
        (fiber_le (Nat.mul_pos g.hp.pos hs) hp' V _))
    have aux (w z) (hw : w ∈ V) (hz : z ∈ V) (hne : C.tag w ≠ C.tag z) : w ∈ bad z := by
      have hd := (order_dvd_iff_modEq (Nat.mul_pos (Nat.mul_pos g.hp.pos g.hq.pos) hk) hm).mpr
        ((red_eq_iff ..).mp ((mem_filter.mp hw).2.trans (mem_filter.mp hz).2.symm))
      have ho : addOrderOf (w-z) ≠ p*q*k := fun e =>
        hn ⟨w,(mem_filter.mp hw).1,z,(mem_filter.mp hz).1,hne,e⟩
      rcases smaller_order g he ⟨s,hm⟩ hd ho with hc | hc
      · exact mem_union_left _ (mem_filter.mpr ⟨hw,(red_eq_iff ..).mpr
          ((order_dvd_iff_modEq (Nat.mul_pos g.hp.pos hk) hq').mp hc)⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨hw,(red_eq_iff ..).mpr
          ((order_dvd_iff_modEq (Nat.mul_pos g.hq.pos hk) hp').mp hc)⟩)
    have hu : V ⊆ bad x ∪ bad y := by
      intro w hw
      by_cases h : C.tag w = C.tag x
      · exact mem_union_right _ (aux w y hw hy (by rw [h]; exact hyx.symm))
      · exact mem_union_left _ (aux w x hw hx h)
    apply le_trans (card_le_card hu)
    apply le_trans (card_union_le _ _)
    rw [two_mul]
    exact (Nat.add_le_add (small x) (small y)).trans (le_max_right ..)
  have hu := by_boxes C.U (red s) hb
  rw [ZMod.card,C.size] at hu
  have h1 : s*r < r^2 := by
    rw [pow_two]
    exact Nat.mul_lt_mul_of_pos_right (hsq.trans_lt g.hqr) g.hr.pos
  have h2 : s*(2*((p+q)*k)) < r^2 := by
    rw [show s*(2*((p+q)*k)) = 2*(p+q)*(k*s) by ac_rfl,hks]
    exact g.hmix
  rcases le_total r (2*((p+q)*k)) with ht|ht
  · rw [max_eq_right ht] at hu; exact h2.not_ge hu
  · rw [max_eq_left ht] at hu; exact h1.not_ge hu

theorem Painted.cross_all (C : Painted h r) (g : Range3 p q r) (he : h = (p*q)^2)
    (hd : d ∣ h) (hne : ¬ d ∣ p*q) : C.Cross d := by
  have hep : h = p^2*q^2 := by rw [he,mul_pow]
  have hp := C.small_square g.hp (pow_pos g.hq.pos 2) hep g.hp2 g.hrp g.hbox
  have hq := C.large_square g.hq (pow_pos g.hp.pos 2) (hep.trans (mul_comm ..)) g.hqr g.hp2
  have h1 := C.mixed g he g.hp.pos g.hq.pos rfl le_rfl
  have h2 := C.mixed g he g.hq.pos g.hp.pos (mul_comm q p) g.hpq.le
  have h3 := C.mixed g he (Nat.mul_pos g.hp.pos g.hq.pos) (by decide : 0 < 1) (mul_one _)
    g.hq.pos
  rw [hep] at hd
  obtain ⟨l,m,hl,hm,rfl⟩ := Nat.dvd_mul.mp hd
  obtain ⟨i,hi,rfl⟩ := (Nat.dvd_prime_pow g.hp).mp hl
  obtain ⟨j,hj,rfl⟩ := (Nat.dvd_prime_pow g.hq).mp hm
  interval_cases i <;> interval_cases j <;> try simp only [pow_zero,pow_one,one_mul,mul_one] at hne ⊢
  · exact (hne (one_dvd _)).elim
  · exact (hne (dvd_mul_left ..)).elim
  · exact hq
  · exact (hne (dvd_mul_right ..)).elim
  · exact (hne (dvd_refl _)).elim
  · rwa [show p*q^2 = p*q*q by ring]
  · exact hp
  · rwa [show p^2*q = p*q*p by ring]
  · rwa [show p^2*q^2 = p*q*(p*q) by ring]

theorem cross_family (g : Range3 p q r) (he : h = (p*q)^2)
    (Y : ZMod r → Finset (ZMod h)) (hy : ∀ t, r ≤ (Y t).card)
    (hdis : ∀ t s, t ≠ s → Disjoint (Y t) (Y s)) (hd : d ∣ h) (hne : ¬ d ∣ p*q) :
    ∃ t s, t ≠ s ∧ ∃ x ∈ Y t, ∃ y ∈ Y s, addOrderOf (x-y) = d := by
  classical
  choose F hs hf using fun t => exists_subset_card_eq (hy t)
  let S := univ.biUnion F
  have hd' : (↑(univ : Finset (ZMod r)) : Set (ZMod r)).PairwiseDisjoint F :=
    fun t _ u _ htu => (hdis t u htu).mono (hs t) (hs u)
  have htag : ∀ x : ZMod h, ∃ t, x ∈ S → x ∈ F t := by
    intro x
    by_cases hx : x ∈ S
    · obtain ⟨t,_,ht⟩ := mem_biUnion.mp hx
      exact ⟨t,fun _ => ht⟩
    · exact ⟨0,fun h => (hx h).elim⟩
  choose tag ht using htag
  have hsize : S.card = r^2 := by simp only [S,card_biUnion hd',hf,sum_const,card_univ,
    ZMod.card,smul_eq_mul,pow_two]
  have heach (t) : (S.filter (fun x => tag x = t)).card = r := by
    have hEq : S.filter (fun x => tag x = t) = F t := by
      ext x
      rw [mem_filter]
      constructor
      · rintro ⟨hx,rfl⟩; exact ht x hx
      · intro hx
        have hS : x ∈ S := mem_biUnion.mpr ⟨t,mem_univ _,hx⟩
        refine ⟨hS,?_⟩
        by_contra! hne
        exact disjoint_left.mp (hdis _ _ hne) (hs _ (ht x hS)) (hs _ hx)
    rw [hEq,hf]
  let C : Painted h r := ⟨S,tag,hsize,heach⟩
  obtain ⟨x,hx,y,hy',hxy,ho⟩ := C.cross_all g he hd hne
  exact ⟨tag x, tag y, hxy,x,hs _ (ht x hx),y,hs _ (ht y hy'),ho⟩

end Independent
