module
public import Fuglede.MultiResidual
public import Fuglede.Case210General

/-! Large, possibly overlapping row layers. In one low p class, either
all labels have fewer than r points, or a heavy label leaves just two
corners for every other label. -/
@[expose] public section
namespace Independent.Case210
open Finset FugledeCyclic OddReduction
variable {h p q r t c d : ℕ} [NeZero r] [NeZero h] {F : ZMod r → Finset (ZMod h)}

omit [NeZero h] in
theorem heavy_slice [NeZero d] (F : ZMod r → Finset (ZMod h))
    (hm : ∀ i, r^2 ≤ (F i).card) (hb : d*c < r*r^2) :
    ∃ z : ZMod d, c < ∑ i, ((F i).filter (fun x => red d x = z)).card := by
  by_contra! hn
  have hl := sum_le_sum (s := univ) (fun i _ => hm i)
  have hu := sum_le_sum (s := univ) (fun z _ => hn z)
  rw [sum_comm] at hu
  have hcnt (i) : ∑ z : ZMod d, ((F i).filter (fun x => red d x = z)).card = (F i).card :=
    (card_eq_sum_card_fiberwise (s := F i) (f := red d) (by intro _ _; simp)).symm
  simp only [hcnt,sum_const,card_univ,ZMod.card,smul_eq_mul] at hu hl
  exact hb.not_ge (hl.trans hu)

omit [NeZero h] in
theorem single_large (f : ZMod r → ℕ) (hs : r*c < ∑ i, f i) : ∃ i, c < f i := by
  by_contra! hn
  have hl := sum_le_sum (s := univ) (fun i _ => hn i)
  rw [sum_const,card_univ,ZMod.card,smul_eq_mul] at hl
  exact hs.not_ge hl

omit [NeZero h] in
theorem one_heavy (f : ZMod r → ℕ) (i : ZMod r)
    (hi : f i ≤ c) (hother : ∀ j, j ≠ i → f j ≤ d) :
    ∑ j, f j ≤ c + (r-1)*d := by
  rw [← add_sum_erase _ _ (mem_univ i)]
  apply Nat.add_le_add hi
  have hl := sum_le_sum (s := univ.erase i) (fun j hj => hother j (mem_erase.mp hj).1)
  rwa [sum_const,card_erase_of_mem (mem_univ _),card_univ,ZMod.card,smul_eq_mul] at hl

omit [NeZero r] in
theorem inj_pair (g : Axes p q r t) (hh : h = (p*q)^2) (ha : Avoid F q) (i : ZMod r) :
    Set.InjOn (fun z => (red (p^2) z,red q z)) (↑(F i) : Set (ZMod h)) := by
  intro x hx y hy e
  exact ha.inj g.hq (show h = q*(p^2*q) by rw [hh]; ring) i hx hy
    ((red_mul_iff (((Nat.coprime_primes g.hp g.hq).mpr g.hpq).pow_left 2) ..).mpr
      ⟨congrArg Prod.fst e,congrArg Prod.snd e⟩)

theorem pure_large_pair (g : Axes p q r t) (hh : h = (p*q)^2)
    (ha : Avoid F q) (hm : ∀ i, r^2 ≤ (F i).card) :
    ∃ i j, i ≠ j ∧ ∃ x ∈ F i, ∃ y ∈ F j, red (p^2) x = red (p^2) y ∧ red q x ≠ red q y := by
  have : NeZero (p^2) := ⟨pow_ne_zero _ g.hp.ne_zero⟩
  obtain ⟨z,hz⟩ := heavy_slice (d := p^2) (c := r) F hm (by
    rw [mul_comm r (r^2)]
    exact Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_left g.hpr (by decide)) g.hr.pos)
  let V := fun i => (F i).filter (fun x => red (p^2) x = z)
  have hbig : r*1 < ∑ i, (V i).card := by rwa [mul_one]
  obtain ⟨i,hi⟩ := single_large (fun i => (V i).card) hbig
  obtain ⟨x,hx,y,hy,hxy⟩ := one_lt_card.mp hi
  have hn : red q x ≠ red q y := fun e => hxy
    (inj_pair g hh ha i (mem_filter.mp hx).1 (mem_filter.mp hy).1
      (Prod.ext ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm) e))
  by_contra! hhnot
  have hsmall (j) (hji : j ≠ i) : (V j).card ≤ 0 := by
    suffices V j = ∅ by simp [this]
    apply eq_empty_of_forall_notMem
    intro a haz
    have same (u) (hu : u ∈ V i) : red q a = red q u :=
      hhnot j i hji _ (mem_filter.mp haz).1 _ (mem_filter.mp hu).1
        ((mem_filter.mp haz).2.trans (mem_filter.mp hu).2.symm)
    exact hn ((same x hx).symm.trans (same y hy))
  -- A single label in one p² class has at most q points.
  have : NeZero q := ⟨g.hq.ne_zero⟩
  have hcap' : (V i).card ≤ q := by
    have hin : Set.InjOn (red (N := h) q) ↑(V i) := fun _ hx _ hy e =>
      inj_pair g hh ha i (mem_filter.mp hx).1 (mem_filter.mp hy).1
        (Prod.ext ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm) e)
    rw [← card_image_of_injOn hin]
    simpa only [ZMod.card] using card_le_univ ((V i).image (red q))
  have ht' := hz.trans_le (one_heavy (fun z => (V z).card) i hcap' hsmall)
  simp only [mul_zero,add_zero] at ht'
  exact g.hqr.not_ge ht'.le

theorem mixed_large_pair (g : Axes p q r t) (hh : h = (p*q)^2)
    (ha : Avoid F q) (hm : ∀ i, r^2 ≤ (F i).card) :
    ∃ i j, i ≠ j ∧ ∃ x ∈ F i, ∃ y ∈ F j, red p x = red p y ∧
      red (p^2) x ≠ red (p^2) y ∧ red q x ≠ red q y := by
  have : NeZero p := ⟨g.hp.ne_zero⟩
  have : NeZero q := ⟨g.hq.ne_zero⟩
  obtain ⟨z,hz⟩ := heavy_slice (d := p) (c := r^2) F hm
    (Nat.mul_lt_mul_of_pos_right g.hpr (pow_pos g.hr.pos 2))
  let V := fun i => (F i).filter (fun x => red p x = z)
  have hbig : r*r < ∑ i, (V i).card := by rwa [← pow_two]
  obtain ⟨i,hi⟩ := single_large (fun i => (V i).card) hbig
  have hsub (j) : V j ⊆ F j := filter_subset ..
  have hpf (j k) (x) (hx : x ∈ V j) (y) (hy : y ∈ V k) : red p x = red p y :=
    (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
  have hcap : (V i).card ≤ p*q := axis_p_cap g hh ha (hsub i) (hpf i i)
  have hq : Bounded r (V i) (red q) := by
    intro T hT ht
    have hin : Set.InjOn (red (N := h) (p^2)) ↑T := fun x hx y hy e =>
      inj_pair g hh ha i (hsub i (hT hx)) (hsub i (hT hy)) (Prod.ext e (ht _ hx _ hy))
    rw [← card_image_of_injOn hin]
    exact (p_image_bound g.hp (fun x hx y hy => hpf i i _ (hT hx) _ (hT hy))).trans g.hpr.le
  have hp : Bounded r (V i) (red (p^2)) := by
    intro T hT ht
    have hin : Set.InjOn (red (N := h) q) ↑T := fun x hx y hy e =>
      inj_pair g hh ha i (hsub i (hT hx)) (hsub i (hT hy)) (Prod.ext (ht _ hx _ hy) e)
    rw [← card_image_of_injOn hin]
    exact (card_le_univ _).trans (by rw [ZMod.card]; exact g.hqr.le)
  obtain ⟨x,hx,y,hy,hp',hq'⟩ := two_diff _ _ hp hq hi
  by_contra! hn
  have hsmall (j) (hji : j ≠ i) : (V j).card ≤ 2 := by
    let f := fun z : ZMod h => (red (p^2) z,red q z)
    have hcorner : (V j).image f ⊆
        {(red (p^2) x,red q y),(red (p^2) y,red q x)} := by
      intro u hu
      obtain ⟨a,ha',rfl⟩ := mem_image.mp hu
      have he (v) (hv : v ∈ V i) : red (p^2) a ≠ red (p^2) v → red q a = red q v :=
        hn j i hji a (hsub j ha') v (hsub i hv) (hpf j i _ ha' _ hv)
      simp only [f,mem_insert,mem_singleton,Prod.mk.injEq]
      by_cases h : red (p^2) a = red (p^2) x
      · exact Or.inl ⟨h,he y hy (h.trans_ne hp')⟩
      have hu := he x hx h
      exact Or.inr ⟨by_contra fun h' => hq' (hu.symm.trans (he y hy h')),hu⟩
    have hle := card_le_card hcorner
    rw [card_image_of_injOn ((inj_pair g hh ha j).mono (hsub j))] at hle
    exact hle.trans (by simp [hp'])
  have ht := hz.trans_le (one_heavy (fun z => (V z).card) i hcap hsmall)
  have hp1 : p ≤ r-1 := by have := g.hpr; omega
  have hq1 : q ≤ r-1 := by have := g.hqr; omega
  have hle := Nat.mul_le_mul hp1 hq1
  have hr1 : r-1+1 = r := Nat.sub_add_cancel g.hr.pos
  have hne : (r-1)*(r-1)+(r-1)*2 < r^2 := by
    conv_rhs => rw [← hr1]
    nlinarith
  exact ht.not_ge (le_trans (Nat.add_le_add_right hle _) hne.le)

theorem large_hits (g : Axes p q r t) (hh : h = (p*q)^2) (ha : Avoid F q)
    (hm : ∀ i, r^2 ≤ (F i).card) (hf : Hit F h)
    {z : ZMod h} (hz : ¬ addOrderOf z ∣ p^2*q) : Hit F (addOrderOf z) := by
  have hc := (Nat.coprime_primes g.hp g.hq).mpr g.hpq
  have he := hh.trans (mul_pow p q 2)
  have hqd : q^2 ∣ h := by rw [he]; exact dvd_mul_left ..
  have : NeZero (q^2) := ⟨pow_ne_zero _ g.hq.ne_zero⟩
  have hq0 : red q z ≠ 0 := mt (red_zero (Nat.mul_pos (pow_pos g.hp.pos 2) g.hq.pos)
    (show h = p^2*q*q by rw [he,pow_two q,mul_assoc]) z).mp hz
  have hp' : p ∣ p^2 := dvd_pow_self p (by decide)
  have hq' : q ∣ q^2 := dvd_pow_self q (by decide)
  by_cases hp0 : red p z = 0
  case neg =>
    have hpd : p^2 ∣ h := ⟨_,he⟩
    have heq : addOrderOf z = h := by
      simpa using full_order g.hp g.hq hh (x := z) (y := 0)
        (by rw [red_eq (hp'.trans hpd) 0,map_zero]; exact hp0)
        (by rw [red_eq (hq'.trans hqd) 0,map_zero]; exact hq0)
    rwa [heq]
  have hq2 := mt (zero_low_of_square hqd) hq0
  by_cases hp2 : red (p^2) z = 0
  · obtain ⟨i,j,hij,x,hx,y,hy,heq,hneq⟩ := pure_large_pair g hh ha hm
    exact ⟨i,j,hij,x,hx,y,hy,match_order g.hp g.hq hc he (iff_of_true (lesser heq) hp0)
      (iff_of_true heq hp2) (iff_of_false hneq hq0) (iff_of_false (mt lesser hneq) hq2)⟩
  obtain ⟨i,j,hij,x,hx,y,hy,h1,h2,h3⟩ := mixed_large_pair g hh ha hm
  exact ⟨i,j,hij,x,hx,y,hy,match_order g.hp g.hq hc he (iff_of_true h1 hp0)
    (iff_of_false h2 hp2) (iff_of_false h3 hq0) (iff_of_false (mt lesser h3) hq2)⟩

end Independent.Case210
