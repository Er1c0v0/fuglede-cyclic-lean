module
public import Fuglede.Cube

@[expose] public section
namespace Independent
open Finset FugledeCyclic
variable {p q r h : ℕ} [NeZero h] [NeZero r] {F : ZMod r → Finset (ZMod h)}

def FixedLow (p : ℕ) (F : ZMod r → Finset (ZMod h)) : Prop :=
  ∀ x ∈ pool F, ∀ y ∈ pool F, red p x = red p y

omit [NeZero r] in
theorem full_order (hp : p.Prime) (hq : q.Prime) (he : h = (p*q)^2)
    {x y : ZMod h} (hx : red p x ≠ red p y) (hy : red q x ≠ red q y) :
    addOrderOf (x-y) = h := by
  have hp' : p^2 ∣ h := by rw [he,mul_pow]; exact dvd_mul_right ..
  have hq' : q^2 ∣ h := by rw [he,mul_pow]; exact dvd_mul_left ..
  have hu := unit_of_diff hp hq ((dvd_pow_self _ (by decide : 2 ≠ 0)).trans hp')
    ((dvd_pow_self _ (by decide : 2 ≠ 0)).trans hq') (show h ∣ p^2*q^2 by rw [he,mul_pow]) hx hy
  have hc := (ZMod.isUnit_iff_coprime (x-y).val h).mp (by simpa only [ZMod.natCast_zmod_val] using hu)
  have hh := ZMod.addOrderOf_coe (x-y).val (NeZero.ne h)
  rwa [ZMod.natCast_zmod_val,hc.symm.gcd_eq_one,Nat.div_one] at hh

theorem hit_or_fixed {n : ℕ} (g : Gap3 p q r) (he : h = (p*q)^2) (hm : Many F n) :
    Hit F h ∨ FixedLow p F ∨ FixedLow q F := by
  by_cases hn : Hit F h
  · exact Or.inl hn
  have hh : (pool F).Nonempty :=
    card_pos.mp ((pow_pos g.hr.pos 2).trans_le (pool_many hm))
  rcases fixed_or_cross p q hh with ⟨w,hw⟩|⟨w,hw⟩|⟨x,hx,y,hy,hxp,hxq⟩
  · exact Or.inr (Or.inl (fun _ ha _ hb =>
      (filter_eq_self.mp hw _ ha).trans (filter_eq_self.mp hw _ hb).symm))
  · exact Or.inr (Or.inr (fun _ ha _ hb =>
      (filter_eq_self.mp hw _ ha).trans (filter_eq_self.mp hw _ hb).symm))
  obtain ⟨i,hi⟩ := pool_mem.mp hx
  obtain ⟨j,hj⟩ := pool_mem.mp hy
  have hji : j = i := by
    by_contra hne
    exact hn ⟨i,j,Ne.symm hne,x,hi,y,hj,full_order g.hp g.hq he hxp hxq⟩
  subst j
  exfalso
  have hc (l t) (hlt : l ≠ t) (z u : ZMod h) (hz : z ∈ F l) (hu : u ∈ F t) :
      red p z = red p u ∨ red q z = red q u := by
    by_contra! h
    exact hn ⟨l,t,hlt,z,hz,u,hu,full_order g.hp g.hq he h.1 h.2⟩
  have corners (l) (hl : l ≠ i) (z) (hz : z ∈ F l) :
      (red p z = red p x ∧ red q z = red q y) ∨
      (red p z = red p y ∧ red q z = red q x) := by
    rcases hc l i hl z x hz hi with h1|h1 <;>
      rcases hc l i hl z y hz hj with h2|h2
    · exact (hxp (h1.symm.trans h2)).elim
    · exact Or.inl ⟨h1,h2⟩
    · exact Or.inr ⟨h2,h1⟩
    · exact (hxq (h1.symm.trans h2)).elim
  have align (l t) (hl : l ≠ i) (ht : t ≠ i) (hlt : l ≠ t) (z u : ZMod h)
      (hz : z ∈ F l) (hu : u ∈ F t) : red (p*q) z = red (p*q) u := by
    have hh' : red p z = red p u ∧ red q z = red q u := by
      have hor := hc l t hlt z u hz hu
      rcases corners l hl z hz with ⟨a,b⟩|⟨a,b⟩ <;>
        rcases corners t ht u hu with ⟨c,d⟩|⟨c,d⟩ <;> rw [a,b,c,d] at hor ⊢ <;>
        simp [hxp,hxq,hxp.symm,hxq.symm] at hor ⊢
    exact (red_eq_iff ..).mpr ((Nat.modEq_and_modEq_iff_modEq_mul
      ((Nat.coprime_primes g.hp g.hq).mpr g.hpq.ne)).mp
        ⟨(red_eq_iff ..).mp hh'.1,(red_eq_iff ..).mp hh'.2⟩)
  have : Fact r.Prime := ⟨g.hr⟩
  obtain ⟨l,hl⟩ := exists_ne i
  obtain ⟨t,ht⟩ : ∃ t : ZMod r, t ∉ ({l,i} : Finset (ZMod r)) := by
    by_contra! h
    have hh' := card_le_card (show (univ : Finset (ZMod r)) ⊆ {l,i} from fun z _ => h z)
    rw [card_univ,ZMod.card,card_pair hl] at hh'
    exact (g.hq.two_le.trans_lt g.hqr).not_ge hh'
  rw [mem_insert,mem_singleton,not_or] at ht
  have hn' (v) : (F v).Nonempty := (card_pos.mp (g.hr.pos.trans_le (hm.2 v))).mono
    (filter_subset ..)
  obtain ⟨z,hz⟩ := hn' l
  obtain ⟨u,hu⟩ := hn' t
  let S := (univ : Finset (ZMod r)).erase i
  have hsub : S.biUnion (exclusive F) ⊆ fiber univ (p*q) z := by
    intro a ha
    obtain ⟨j,hj',ha'⟩ := mem_biUnion.mp ha
    have hji := (mem_erase.mp hj').1
    have haj := (mem_filter.mp ha').1
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    by_cases hjl : j = l
    · subst j
      exact (align l t hl ht.2 (Ne.symm ht.1) a u haj hu).trans (align t l ht.2 hl ht.1 u z hu hz)
    · exact align j l hji hl hjl a z haj hz
  have hle := card_le_card hsub
  rw [exact_box he,card_biUnion (show (↑S : Set (ZMod r)).PairwiseDisjoint (exclusive F)
    from fun _ _ _ _ ht => exclusive_disjoint _ _ _ ht)] at hle
  have hh' := (sum_le_sum (s := S) (fun j _ => hm.2 j)).trans hle
  rw [sum_const,smul_eq_mul,show S.card = r-1 by
    rw [show S = _ from rfl,card_erase_of_mem (mem_univ _),card_univ,ZMod.card],
    mul_comm] at hh'
  exact g.rbig.not_ge hh'

end Independent
