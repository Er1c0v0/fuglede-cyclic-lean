module
public import Fuglede.MultiResidual
public import Fuglede.Case210Split

/-! Ruling out exceptional blocks when both families realize the
primitive order. No numerical gap beyond p,q < r is needed here. -/
@[expose] public section
namespace Independent.Case210
open Finset FugledeCyclic Matrix OddReduction
open scoped MatrixOrder ComplexOrder
variable {p q r t h m : ℕ} [NeZero h] [NeZero r]
variable {F G : ZMod r → Finset (ZMod h)}

def AllExceptional (m : ℕ) (F G : ZMod r → Finset (ZMod h)) : Prop :=
  ∀ i, Defect m (fun s => kernel (exclusive F i) (G s)) ∧
    ¬ ∀ s t, kernel (exclusive F i) (G s) = kernel (exclusive F i) (G t)

omit [NeZero r] in
/-- One p-low class in a q-avoiding layer has at most pq points. -/
theorem axis_p_cap (g : Axes p q r t) (hh : h = (p*q)^2) (ha : Avoid F q)
    {S : Finset (ZMod h)} {i : ZMod r} (hs : S ⊆ F i)
    (hp : ∀ x ∈ S, ∀ y ∈ S, red p x = red p y) : S.card ≤ p*q := by
  have he : h = q*(p^2*q) := by rw [hh]; ring
  have hd : p ∣ p^2*q := dvd_mul_of_dvd_left (dvd_pow_self _ (by decide : 2 ≠ 0)) _
  have : NeZero (p^2*q) := ⟨(Nat.mul_pos (pow_pos g.hp.pos 2) g.hq.pos).ne'⟩
  rw [← card_image_of_injOn ((ha.inj g.hq he i).mono hs)]
  apply capacity (d := p) (by ring)
  intro x hx y hy
  obtain ⟨x,hxs,rfl⟩ := mem_image.mp hx
  obtain ⟨y,hys,rfl⟩ := mem_image.mp hy
  rw [red_red hd,red_red hd]
  exact hp _ hxs _ hys

/-- A large family of private points has two of different labels in the
same low p class and different low q classes. -/
theorem axis_pair (g : Axes p q r t) (hh : h = (p*q)^2)
    (hm : ∀ i, p*q ≤ (exclusive F i).card) (ha : Avoid F q) :
    ∃ i j, i ≠ j ∧ ∃ x ∈ exclusive F i, ∃ y ∈ exclusive F j,
      red p x = red p y ∧ red q x ≠ red q y := by
  have : NeZero p := ⟨g.hp.ne_zero⟩
  let V := pool (exclusive F)
  have hbig : p^2*q < r*(p*q) := by
    rw [pow_two,mul_assoc]
    exact Nat.mul_lt_mul_of_pos_right g.hpr (Nat.mul_pos g.hp.pos g.hq.pos)
  have hv : r*(p*q) ≤ V.card := by
    unfold V pool
    rw [card_biUnion (show (↑(univ : Finset (ZMod r)) : Set (ZMod r)).PairwiseDisjoint
      (exclusive F) from fun i _ j _ hij => exclusive_disjoint F i j hij)]
    simpa only [sum_const,card_univ,ZMod.card,smul_eq_mul,pow_two] using
      sum_le_sum (s := univ) (fun i _ => hm i)
  obtain ⟨a,ha'⟩ : ∃ a : ZMod p, p*q < (V.filter (fun x => red p x = a)).card := by
    by_contra! hn
    have hl := hv.trans (by_boxes V (red p) hn)
    rw [ZMod.card,← mul_assoc p,← pow_two] at hl
    exact hbig.not_ge hl
  let S := V.filter (fun x => red p x = a)
  have same (x) (hx : x ∈ S) (y) (hy : y ∈ S) : red p x = red p y :=
    (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
  choose! l hl using (fun x (hx : x ∈ S) => (pool_mem (F := exclusive F)).mp (mem_filter.mp hx).1)
  by_contra! hn
  have ht : ∀ x ∈ S, ∀ y ∈ S, l x ≠ l y → red q x = red q y :=
    fun x hx y hy h => hn _ _ h _ (hl x hx) _ (hl y hy) (same x hx y hy)
  apply ha'.not_ge
  rcases unique_color l (red q) S ht with h1|h2
  · obtain ⟨x,hx⟩ := card_pos.mp ((Nat.zero_le _).trans_lt ha')
    apply axis_p_cap g hh ha (i := l x) _ same
    intro y hy
    rw [← h1 y hy x hx]
    exact (mem_filter.mp (hl y hy)).1
  · apply capacity (hh.trans (pow_two _))
    intro x hx y hy
    exact (red_mul_iff ((Nat.coprime_primes g.hp g.hq).mpr g.hpq) ..).mpr
      ⟨same x hx y hy,h2 x hx y hy⟩

/-- All frequencies of order divisible by q² occur up to conjugacy.
For a target z with zero low p digit, vary one point along its p-line
to prescribe the p² component of the difference. -/
theorem axis_hits (g : Axes p q r t) (hh : h = (p*q)^2)
    (hm : ∀ i, p*q ≤ (exclusive F i).card) (ha : Avoid F q) (hf : Hit F h)
    (hw : ∀ i, Whole (p*q^2) (exclusive F i))
    {z : ZMod h} (hz : ¬ addOrderOf z ∣ p^2*q) : Hit F (addOrderOf z) := by
  have hc := (Nat.coprime_primes g.hp g.hq).mpr g.hpq
  have he := hh.trans (mul_pow p q 2)
  have hpd : p^2 ∣ h := ⟨_,he⟩
  have hqd : q^2 ∣ h := by rw [he]; exact dvd_mul_left ..
  have : NeZero (q^2) := ⟨pow_ne_zero _ g.hq.ne_zero⟩
  have hq0 : red q z ≠ 0 := mt (red_zero (Nat.mul_pos (pow_pos g.hp.pos 2) g.hq.pos)
    (show h = p^2*q*q by rw [he,pow_two q,mul_assoc]) z).mp hz
  have hp' : p ∣ p^2 := dvd_pow_self p (by decide)
  have hq' : q ∣ q^2 := dvd_pow_self q (by decide)
  by_cases hp0 : red p z = 0
  case neg =>
    have heq : addOrderOf z = h := by
      simpa using full_order g.hp g.hq hh (x := z) (y := 0)
        (by rw [red_eq (hp'.trans hpd) 0,map_zero]; exact hp0)
        (by rw [red_eq (hq'.trans hqd) 0,map_zero]; exact hq0)
    rwa [heq]
  obtain ⟨i,j,hij,x,hx,y,hy,hxy,hneq⟩ := axis_pair g hh hm ha
  obtain ⟨n,hn1,hn2⟩ := Nat.chineseRemainder ((hc.pow_left 2).pow_right 2) (y+z).val x.val
  let u := (n : ZMod h)
  have h1 : red (p^2) u = red (p^2) (y+z) := by
    rw [show u = _ from rfl,red_cast hpd]
    exact (ZMod.natCast_eq_natCast_iff ..).mpr hn1
  have h2 : red (q^2) u = red (q^2) x := by
    rw [show u = _ from rfl,red_cast hqd]
    exact (ZMod.natCast_eq_natCast_iff ..).mpr hn2
  have hp1 : red p u = red p y := by
    have ht := lesser h1
    rwa [red_eq (hp'.trans hpd) (y+z),map_add,← red_eq (hp'.trans hpd),
      ← red_eq (hp'.trans hpd),hp0,add_zero] at ht
  have hq1 : red q u ≠ red q y := (lesser h2).trans_ne hneq
  have hu := hw i _ hx u ((red_mul_iff (hc.pow_right 2) ..).mpr ⟨hp1.trans hxy.symm,h2⟩)
  refine ⟨i,j,hij,u,(mem_filter.mp hu).1,y,(mem_filter.mp hy).1,?_⟩
  apply match_order g.hp g.hq hc he
  · exact iff_of_true hp1 hp0
  · rw [h1,red_eq hpd (y+z),map_add,← red_eq hpd,← red_eq hpd,add_eq_left]
  · exact iff_of_false hq1 hq0
  · exact iff_of_false (fun e => hq1 (lesser e)) (fun e => hq0 (by
      rw [← red_red hq' z,e,red_eq hq',map_zero]))

/-- A second localization, now to a low q class on the row side. -/
theorem split_match (g : Axes p q r t) (hh : h = (p*q)^2)
    (ht : Thin p q G) (ha : Avoid F q)
    (hc : CrossEq F G) (hf : Hit F h)
    (hw : ∀ i, Whole (p*q^2) (exclusive F i))
    (hm : ∀ i, p*q ≤ (exclusive F i).card)
    (i : ZMod r) (hD : Defect (p*q*t*r) (fun s => kernel (exclusive F i) (G s)))
    (s t₁ : ZMod r) :
    kernel (exclusive F i) (G s) = kernel (exclusive F i) (G t₁) := by
  let U := exclusive F i
  let D := fun s => kernel U (G s)
  have he : h = q*(p^2*q) := by rw [hh]; ring
  have hd : p^2*q ∣ h := ⟨q,he.trans (mul_comm ..)⟩
  have hp (b d : ZMod r) : PeriodDiff (p^2*q) (G b) (G d) :=
    fun _ hz => hit_coeff hc (axis_hits g hh hm ha hf hw hz) rfl b d
  have hwhole (b d : ZMod r) : Whole (p^2*q) (G b \ G d) :=
    fun _ hx _ hy => (hp b d).sdiff_dvd hd hx hy
  have hout (b d : ZMod r) (x y : U) (hn : red q x.val ≠ red q y.val) :
      D b x y = D d x y := by
    unfold D
    rw [kernel_entry,kernel_entry]
    exact hp b d _ (fun h => hn ((red_eq_iff ..).mpr
      ((order_dvd_iff_modEq (Nat.mul_pos (pow_pos g.hp.pos 2) g.hq.pos)
        (he.trans (mul_comm ..))).mp h)))
  ext x y
  by_cases hxy : red q x.val = red q y.val
  case neg => exact hout s t₁ x y hxy
  let W := sectionAt q U x.val
  let e : W → U := fun z => ⟨z.val,(mem_filter.mp z.property).1⟩
  have hin : Function.Injective e := fun x y h => Subtype.ext (congrArg (fun z : U => z.val) h)
  have hne (z : W) (v : U) (hv : v ∉ Set.range e) : red q (e z).val ≠ red q v.val := by
    intro h
    exact hv ⟨⟨v.val,mem_filter.mpr ⟨v.property,h.symm.trans (mem_filter.mp z.property).2⟩⟩,rfl⟩
  have hd' : Defect (p*q*t*r) (fun b => kernel W (G b)) := by
    have hr := restrict_links hD e hin
      (fun b d z v hv => hout b d _ _ (hne z v hv))
      (fun b d z v hv => hout b d _ _ (hne z v hv).symm)
    have heq (b) : (kernel U (G b)).submatrix e e = kernel W (G b) := by
      ext x y
      rw [Matrix.submatrix_apply,kernel_entry,kernel_entry]
    change Defect _ (fun b => (kernel U (G b)).submatrix e e) at hr
    simp only [heq] at hr
    exact hr
  have hw' : Whole (p*q^2) W :=
    (hw i).restrict (dvd_mul_of_dvd_right (dvd_pow_self q (by decide : 2 ≠ 0)) _) _
  have hsub : W ⊆ sectionAt q (F i) x.val :=
    filter_subset_filter _ (filter_subset ..)
  have hsize : W.card < p*r :=
    ((card_le_card hsub).trans (avoid_section g hh ha i _)).trans_lt
      (by rw [pow_two]; exact Nat.mul_lt_mul_of_pos_left g.hpr g.hp.pos)
  have hx : x.val ∈ W := mem_filter.mpr ⟨x.property,rfl⟩
  have hy : y.val ∈ W := mem_filter.mpr ⟨y.property,hxy.symm⟩
  have heq := local_lines g hh ht hw' ⟨_,hx⟩ hsize (Or.inr hwhole) hd' s t₁
  have hz := congrFun (congrFun heq (⟨_,hx⟩ : W)) (⟨_,hy⟩ : W)
  rw [kernel_entry,kernel_entry] at hz ⊢
  exact hz

theorem both_hit (g : Axes p q r t) (hq : 2 < q) (hh : h = (p*q)^2)
    (ht : Thin p q G) (ha : Avoid F q)
    (hc : CrossEq F G) (hd : CrossEq G F) (hf : Hit F h) (hg : Hit G h)
    (hm : Many F (p*q*t)) (he : AllExceptional (p*q*t*r) F G) : False := by
  have hw := period_exclusive g.hr (whole_from_cube g.hp g.hq hq hh
    (show h = p*(p*q^2) by rw [hh]; ring) (show h = q*(p^2*q) by rw [hh]; ring) hd hg ha)
  have hbig (i) : p*q ≤ (exclusive F i).card := by
    by_contra! hsmall
    exact (he i).2 (local_lines g hh ht (hw i) (card_pos.mp (g.hr.pos.trans_le (hm.2 i)))
      (hsmall.trans (Nat.mul_lt_mul_of_pos_left g.hqr g.hp.pos)) (Or.inl hsmall) (he i).1)
  exact (he 0).2 (split_match g hh ht ha hc hf hw hbig 0 (he 0).1)

end Independent.Case210
