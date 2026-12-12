module
public import Fuglede.MultiResidual
public import Fuglede.Case210Rich

@[expose] public section
namespace Independent.Case210
open Finset FugledeCyclic OddReduction
variable {p q r h : ℕ} [NeZero h] [NeZero r] {X : Finset (ZMod h)}
variable {tag : ZMod h → ZMod r}

def Sparse (p q : ℕ) (X : Finset (ZMod h)) (tag : ZMod h → ZMod r) :=
  ∀ x ∈ X, ∀ y ∈ X, tag x = tag y → red (p^2) x = red (p^2) y → red q x = red q y → x = y

omit [NeZero r] in
theorem Rich.inner (g : Rich p q X tag) (ha : Sparse p q X tag) {z : ZMod h}
    (hz : red q z = 0) (hnz : red (q^2) z ≠ 0) : Realizes X tag z := by
  have : NeZero p := ⟨g.hp.ne_zero⟩
  have : NeZero q := ⟨g.hq.ne_zero⟩
  have : NeZero (p^2) := ⟨pow_ne_zero _ g.hp.ne_zero⟩
  have hpd : p^2 ∣ h := ⟨_,g.hh⟩
  have lift (x) (hx : x ∈ X) (y) (hy : y ∈ X) (ht : tag x ≠ tag y)
      (h1 : red p x = red p y ↔ red p z = 0)
      (h2 : red (p^2) x = red (p^2) y ↔ red (p^2) z = 0)
      (hq : red q x = red q y) (hn : red (q^2) x ≠ red (q^2) y) : Realizes X tag z :=
    ⟨x,hx,y,hy,ht,match_order g.hp g.hq g.hc g.hh h1 h2 (iff_of_true hq hz)
      (iff_of_false hn hnz)⟩
  by_cases h1 : red p z = 0
  case neg =>
    have hs : 2*(p*max p q)*q < X.card := by
      rw [show 2*(p*max p q)*q = 2*(p*q*max p q) by ac_rfl]; exact g.hsize
    obtain ⟨V,hv,hb,hv'⟩ := heavy_red hs
    have ht : Bounded (p*max p q) V tag := by
      intro T hT hh
      have hi : Set.InjOn (red (N := h) (p^2)) ↑T :=
        fun x hx y hy e => ha x (hv (hT hx)) y (hv (hT hy)) (hh x hx y hy) e
          (hv' x (hT hx) y (hT hy))
      rw [← card_image_of_injOn hi]
      exact (card_le_univ _).trans (by
        rw [ZMod.card,pow_two]; exact Nat.mul_le_mul_left p (le_max_left ..))
    have hp : Bounded (p*max p q) V (red p) := by
      intro T hT hh
      refine (capacity (show h = p*q*(p*q) by rw [g.hh]; ring) ?_).trans
        (Nat.mul_le_mul_left p (le_max_right ..))
      exact fun x hx y hy => (red_mul_iff g.hc ..).mpr
        ⟨hh _ hx _ hy,hv' _ (hT hx) _ (hT hy)⟩
    have hq : Bounded (p*max p q) V (red (q^2)) := fun _ _ hh =>
      (capacity g.hh hh).trans (by rw [pow_two]; exact Nat.mul_le_mul_left p (le_max_left ..))
    obtain ⟨x,hx,y,hy,ht',hp',hq'⟩ := three_diff tag _ _ ht hp hq hb
    exact lift x (hv hx) y (hv hy) ht' (iff_of_false hp' h1)
      (iff_of_false (mt lesser hp') (mt (zero_low_of_square hpd) h1)) (hv' x hx y hy) hq'
  by_cases h2 : red (p^2) z = 0
  · have hs : 1*(p^2*q) < X.card := by
      refine lt_of_le_of_lt ?_ g.hsize
      rw [one_mul,show p^2*q = p*q*p by ring]
      exact (Nat.mul_le_mul_left _ (le_max_left p q)).trans (Nat.le_mul_of_pos_left _ (by decide))
    obtain ⟨V,hv,hb,hv'⟩ := heavy_red hs
    obtain ⟨x,hx,y,hy,hne⟩ := one_lt_card.mp hb
    obtain ⟨hp',hq'⟩ := (red_mul_iff (g.hc.pow_left 2) ..).mp (hv' _ hx _ hy)
    refine lift x (hv hx) y (hv hy) (fun h => hne (ha _ (hv hx) _ (hv hy) h hp' hq'))
      (iff_of_true (lesser hp') h1) (iff_of_true hp' h2) hq' ?_
    intro he
    have hxy := (red_mul_iff ((g.hc.pow_left 2).pow_right 2) ..).mpr ⟨hp',he⟩
    rw [← g.hh,red_eq_iff] at hxy
    exact hne (ZMod.val_injective h (Nat.ModEq.eq_of_lt_of_lt hxy x.val_lt y.val_lt))
  have hs : 2*max p q*(p*q) < X.card := by
    rw [show 2*max p q*(p*q) = 2*(p*q*max p q) by ac_rfl]; exact g.hsize
  obtain ⟨V,hv,hb,hv'⟩ := heavy_red hs
  have hpq (x) (hx : x ∈ V) (y) (hy : y ∈ V) :=
    (red_mul_iff g.hc ..).mp (hv' x hx y hy)
  have ht : Bounded (max p q) V tag := by
    intro T hT hh
    have hi : Set.InjOn (red (N := h) (p^2)) ↑T :=
      fun x hx y hy e => ha x (hv (hT hx)) y (hv (hT hy)) (hh x hx y hy) e
        (hpq x (hT hx) y (hT hy)).2
    rw [← card_image_of_injOn hi]
    exact (p_image_bound g.hp (fun x hx y hy => (hpq x (hT hx) y (hT hy)).1)).trans
      (le_max_left ..)
  have hp : Bounded (max p q) V (red (p^2)) := by
    intro T hT hh
    refine (capacity (show h = q*(p^2*q) by rw [g.hh]; ring) ?_).trans (le_max_right ..)
    exact fun x hx y hy => (red_mul_iff (g.hc.pow_left 2) ..).mpr
      ⟨hh _ hx _ hy,(hpq _ (hT hx) _ (hT hy)).2⟩
  have hq : Bounded (max p q) V (red (q^2)) := by
    intro T hT hh
    refine (capacity (show h = p*(p*q^2) by rw [g.hh]; ring) ?_).trans (le_max_left ..)
    exact fun x hx y hy => (red_mul_iff (g.hc.pow_right 2) ..).mpr
      ⟨(hpq _ (hT hx) _ (hT hy)).1,hh _ hx _ hy⟩
  obtain ⟨x,hx,y,hy,ht',hp',hq'⟩ := three_diff tag _ _ ht hp hq hb
  exact lift x (hv hx) y (hv hy) ht' (iff_of_true (hpq x hx y hy).1 h1)
    (iff_of_false hp' h2) (hpq x hx y hy).2 hq'

omit [NeZero r] in
theorem Rich.periodic (g : Rich p q X tag)
    {U V : Finset (ZMod h)}
    (hc : ∀ x ∈ X, ∀ y ∈ X, tag x ≠ tag y → coeff U (x-y) = coeff V (x-y))
    (ha : Sparse p q X tag ∨ Set.InjOn (red (N := h) (p^2*q)) ↑U)
    (hb : ∀ S ⊆ U, (∀ x ∈ S, ∀ y ∈ S, red (p^2) x = red (p^2) y) → S.card ≤ q) :
    U ⊆ V := by
  have same {z : ZMod h} (hz : Realizes X tag z) : coeff U z = coeff V z := by
    obtain ⟨x,hx,y,hy,hn,ho⟩ := hz
    rw [coeff_iff,← ho,← coeff_iff]
    exact hc _ hx _ hy hn
  intro x hx
  by_contra hx'
  have hs := mem_sdiff.mpr (And.intro hx hx')
  rcases ha with ha|ha
  · have hd : p^2 ∣ h := ⟨_,g.hh⟩
    have hp : PeriodDiff (p^2) U V := by
      intro z hz
      by_cases hq : red q z = 0
      · exact same (g.inner ha hq (mt (red_zero (pow_pos g.hp.pos 2) g.hh z).mp hz))
      exact same (g.outer hq)
    have hle : fiber univ (p^2) x ⊆ U := fun _ hy =>
      (mem_sdiff.mp (hp.sdiff_dvd hd hs (mem_filter.mp hy).2)).1
    have hh := hb _ hle (fun _ hy _ hz => (mem_filter.mp hy).2.trans (mem_filter.mp hz).2.symm)
    rw [box_size (g.hh.trans (mul_comm ..))] at hh
    exact (by simpa using (Nat.pow_lt_pow_right g.hq.one_lt (show 1 < 2 by decide)) : q < q^2).not_ge hh
  · have he : h = q*(p^2*q) := by rw [g.hh]; ring
    have hd : p^2*q ∣ h := ⟨q,he.trans (mul_comm ..)⟩
    have hp : PeriodDiff (p^2*q) U V := by
      intro z hz
      exact same (g.outer (mt (red_zero (Nat.mul_pos (pow_pos g.hp.pos 2) g.hq.pos)
        (he.trans (mul_comm ..)) z).mp hz))
    let S := fiber (univ : Finset (ZMod h)) (p^2*q) x
    have hle : S ⊆ U := fun _ hy =>
      (mem_sdiff.mp (hp.sdiff_dvd hd hs (mem_filter.mp hy).2)).1
    have hh : S.card ≤ 1 := card_le_one.mpr (fun _ hy _ hz =>
      ha (hle hy) (hle hz) ((mem_filter.mp hy).2.trans (mem_filter.mp hz).2.symm))
    unfold S at hh; rw [box_size he] at hh
    exact g.hq.one_lt.not_ge hh

end Independent.Case210
