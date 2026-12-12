module
public import Fuglede.MultiResidual

/-! Cross-label frequencies from an entire p-line. -/
@[expose] public section
namespace Independent.Case210
open Finset FugledeCyclic OddReduction
variable {p q r h c : ℕ} [NeZero h] [NeZero r]
variable {F G : ZMod r → Finset (ZMod h)}

omit [NeZero r] in
/-- In a family avoiding order q inside each layer, a fixed low q digit
leaves at most p² entries per layer. -/
theorem section_cap (g : Gap3 p q r) (hh : h = (p*q)^2) (ha : Avoid F q)
    (i : ZMod r) (a : ZMod h) : (sectionAt q (F i) a).card ≤ p^2 := by
  have : NeZero (p^2) := ⟨pow_ne_zero _ g.hp.ne_zero⟩
  let S := sectionAt q (F i) a
  have hi : Set.InjOn (red (N := h) (p^2)) ↑S := by
    intro x hx y hy hxy
    exact ha.inj g.hq (show h = q*(p^2*q) by rw [hh]; ring) i
      (mem_filter.mp hx).1 (mem_filter.mp hy).1
      ((red_mul_iff (((Nat.coprime_primes g.hp g.hq).mpr g.hpq.ne).pow_left 2) ..).mpr
        ⟨hxy,(mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm⟩)
  change S.card ≤ p^2
  rw [← card_image_of_injOn hi]
  simpa only [ZMod.card] using card_le_univ (S.image (red (p^2)))

omit [NeZero r] in
/-- One p-low class in a q-avoiding layer has at most pq points. -/
theorem same_p_cap (g : Gap3 p q r) (hh : h = (p*q)^2) (ha : Avoid F q)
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
theorem private_pair (g : Gap3 p q r) (hh : h = (p*q)^2) (hbig : p^2*q < r^2)
    (hm : Many F c) (ha : Avoid F q) :
    ∃ i j, i ≠ j ∧ ∃ x ∈ exclusive F i, ∃ y ∈ exclusive F j,
      red p x = red p y ∧ red q x ≠ red q y := by
  have : NeZero p := ⟨g.hp.ne_zero⟩
  let V := pool (exclusive F)
  have hv : r^2 ≤ V.card := by
    unfold V pool
    rw [card_biUnion (show (↑(univ : Finset (ZMod r)) : Set (ZMod r)).PairwiseDisjoint
      (exclusive F) from fun i _ j _ hij => exclusive_disjoint F i j hij)]
    simpa only [sum_const,card_univ,ZMod.card,smul_eq_mul,pow_two] using
      sum_le_sum (s := univ) (fun i _ => hm.2 i)
  obtain ⟨a,ha'⟩ : ∃ a : ZMod p, p*q < (V.filter (fun x => red p x = a)).card := by
    by_contra! hn
    have hl := hv.trans (by_boxes V (red p) hn)
    rw [ZMod.card,← mul_assoc,← pow_two] at hl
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
    apply same_p_cap g hh ha (i := l x) _ same
    intro y hy
    rw [← h1 y hy x hx]
    exact (mem_filter.mp (hl y hy)).1
  · apply capacity (hh.trans (pow_two _))
    intro x hx y hy
    exact (red_mul_iff ((Nat.coprime_primes g.hp g.hq).mpr g.hpq.ne) ..).mpr
      ⟨same x hx y hy,h2 x hx y hy⟩

/-- All frequencies of order divisible by q² occur up to conjugacy.
For a target z with zero low p digit, vary one point along its p-line
to prescribe the p² component of the difference. -/
theorem high_hits (g : Gap3 p q r) (hh : h = (p*q)^2) (hbig : p^2*q < r^2)
    (hm : Many F c) (ha : Avoid F q) (hf : Hit F h)
    (hw : ∀ i, Whole (p*q^2) (exclusive F i))
    {z : ZMod h} (hz : ¬ addOrderOf z ∣ p^2*q) : Hit F (addOrderOf z) := by
  have hc := (Nat.coprime_primes g.hp g.hq).mpr g.hpq.ne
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
  obtain ⟨i,j,hij,x,hx,y,hy,hxy,hneq⟩ := private_pair g hh hbig hm ha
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

theorem opposite_whole (g : Gap3 p q r) (hp : 2 < p) (hh : h = (p*q)^2)
    (hbig : p^2*q < r^2) (hm : Many F c) (ha : Avoid F q)
    (hf : Hit F h) (hg : Hit G h) (hc : CrossEq F G) (hd : CrossEq G F) :
    (∀ i j, Whole (p*q^2) (F i \ F j)) ∧ (∀ i j, Whole (p^2*q) (G i \ G j)) := by
  have hs : h = p*(p*q^2) := by rw [hh]; ring
  have ht : h = q*(p^2*q) := by rw [hh]; ring
  have hw := whole_from_cube g.hp g.hq (hp.trans g.hpq) hh hs ht hd hg ha
  refine ⟨hw,?_⟩
  intro i j x hx y hy
  have hper : PeriodDiff (p^2*q) (G i) (G j) := by
    intro z hz
    exact hit_coeff hc (high_hits g hh hbig hm ha hf (period_exclusive g.hr hw) hz) rfl i j
  exact hper.sdiff_dvd ⟨q,ht.trans (mul_comm ..)⟩ hx hy

end Independent.Case210
