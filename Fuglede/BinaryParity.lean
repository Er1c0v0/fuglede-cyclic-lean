module
public import Fuglede.BinaryCount

@[expose] public section
namespace Independent
open Finset FugledeCyclic

variable {q r h : ℕ} [NeZero h] [NeZero r] {F : ZMod r → Finset (ZMod h)}

omit [NeZero r] in
theorem order2q (g : BinaryRange q r) (he : h = (2*q)^2) {x y : ZMod h}
    (h2 : red 2 x = red 2 y) (h4 : red 4 x ≠ red 4 y) (hq : red q x ≠ red q y) :
    addOrderOf (x-y) = 2*q^2 := by
  have hd := (order_dvd_iff_modEq (Nat.mul_pos (by decide : 0 < 2) (pow_pos g.hq.pos 2))
    (show h = 2*q^2*2 by rw [he]; ring)).mpr ((red_eq_iff ..).mp h2)
  have hne1 : ¬ addOrderOf (x-y) ∣ q^2 := by
    rw [order_dvd_iff_modEq (pow_pos g.hq.pos 2) (show h = q^2*4 by rw [he]; ring)]
    exact mt (red_eq_iff ..).mpr h4
  have hne2 : ¬ addOrderOf (x-y) ∣ 2*q := by
    rw [order_dvd_iff_modEq (Nat.mul_pos (by decide : 0 < 2) g.hq.pos)
      (show h = 2*q*(2*q) by rw [he,pow_two])]
    exact fun h => hq ((red_eq_iff ..).mpr (h.of_dvd (dvd_mul_left ..)))
  obtain ⟨a,b,ha,hb,hv⟩ := Nat.dvd_mul.mp hd
  obtain ⟨i,hi,hb'⟩ := (Nat.dvd_prime_pow g.hq).mp hb
  rcases (Nat.dvd_prime Nat.prime_two).mp ha with h1|h1
  · exfalso; apply hne1; rw [← hv,h1,one_mul]; exact hb
  by_cases heq : i = 2
  · rw [← hv,h1,hb',heq]
  exfalso; apply hne2
  rw [← hv,h1,hb']
  exact Nat.mul_dvd_mul_left _ (by simpa using pow_dvd_pow q (show i ≤ 1 by omega))

omit [NeZero h] in
theorem parity_triple {x y z : ZMod h}
    (he : red 2 x = red 2 y) (hf : red 2 x = red 2 z) (hn : red 4 x ≠ red 4 y) :
    red 4 z = red 4 x ∨ red 4 z = red 4 y := by
  have facts : ∀ a b c : ZMod 4, red 2 a = red 2 b → red 2 a = red 2 c →
      a ≠ b → c = a ∨ c = b := by decide
  apply facts _ _ _ _ _ hn
  · simpa only [red_red (by decide : 2 ∣ 4)] using he
  · simpa only [red_red (by decide : 2 ∣ 4)] using hf

omit [NeZero r] in
theorem box4_bound (g : BinaryRange q r) (he : h = (2*q)^2)
    (S : Finset (ZMod h)) (x y : ZMod h) :
    (S.filter (fun z => red 4 z = red 4 x ∧ red q z = red q y)).card ≤ q := by
  let T := S.filter (fun z => red 4 z = red 4 x ∧ red q z = red q y)
  change T.card ≤ q
  by_cases hh : T.Nonempty
  case neg => simp [not_nonempty_iff_eq_empty.mp hh]
  obtain ⟨a,ha⟩ := hh
  have hcop : Nat.Coprime 4 q := g.odd.pow_left 2
  have ht : T.filter (fun z => red (4*q) z = red (4*q) a) = T := by
    apply filter_eq_self.mpr
    intro z hz
    obtain ⟨_,hz1,hz2⟩ := mem_filter.mp hz
    obtain ⟨_,ha1,ha2⟩ := mem_filter.mp ha
    exact (red_eq_iff ..).mpr ((Nat.modEq_and_modEq_iff_modEq_mul hcop).mp
      ⟨(red_eq_iff ..).mp (hz1.trans ha1.symm),(red_eq_iff ..).mp (hz2.trans ha2.symm)⟩)
  have h' := fiber_le (Nat.mul_pos (by decide : 0 < 4) g.hq.pos)
    (show h = q*(4*q) by rw [he]; ring) T (red (4*q) a)
  rwa [ht] at h'

theorem split_parity (g : BinaryRange q r) (he : h = (2*q)^2) (hm : Many F (2*q))
    (hn : ¬Hit F (2*q^2)) {S : Finset (ZMod h)} (hs : S ⊆ pool F)
    (heq : ∀ x ∈ S, ∀ y ∈ S, red 2 x = red 2 y)
    (hsize : 4*q < S.card) : ∀ x ∈ S, ∀ y ∈ S, red 4 x = red 4 y := by
  intro u hu v hv
  by_contra huv
  have haux : ∃ i, ∃ x ∈ S, ∃ y ∈ S, red 4 x ≠ red 4 y ∧
      ∀ z ∈ S, z ∉ F i → ∀ a ∈ ({x,y} : Finset _), red 4 z ≠ red 4 a →
        red q z = red q a := by
    by_cases h : ∃ i, ∃ x ∈ S, ∃ y ∈ S, red 4 x ≠ red 4 y ∧ x ∈ F i ∧ y ∈ F i
    · obtain ⟨i,x,hx,y,hy,hxy,hxi,hyi⟩ := h
      refine ⟨i,x,hx,y,hy,hxy,?_⟩
      intro z hz hz' a ha hza
      obtain ⟨l,hl⟩ := pool_mem.mp (hs hz)
      have hli : l ≠ i := fun ht => hz' (ht ▸ hl)
      have hh : a ∈ S ∧ a ∈ F i := by
        rcases mem_insert.mp ha with h'|h'
        · exact h'.symm ▸ And.intro hx hxi
        · exact (mem_singleton.mp h').symm ▸ And.intro hy hyi
      by_contra hq
      exact hn ⟨l,i,hli,z,hl,a,hh.2,order2q g he (heq z hz a hh.1) hza hq⟩
    · refine ⟨0,u,hu,v,hv,huv,?_⟩
      intro z hz _ a ha hza
      have ha' : a ∈ S := by
        rcases mem_insert.mp ha with h'|h'
        · exact h'.symm ▸ hu
        · exact (mem_singleton.mp h').symm ▸ hv
      obtain ⟨i,hi⟩ := pool_mem.mp (hs hz)
      obtain ⟨j,hj⟩ := pool_mem.mp (hs ha')
      have hij : i ≠ j := fun ht => h ⟨i,z,hz,a,ha',hza,hi,ht.symm ▸ hj⟩
      by_contra hq
      exact hn ⟨i,j,hij,z,hi,a,hj,order2q g he (heq z hz a ha') hza hq⟩
  obtain ⟨i,x,hx,y,hy,hxy,hz⟩ := haux
  let T := fun (x y : ZMod h) => S.filter (fun z => red 4 z = red 4 x ∧ red q z = red q y)
  have hsub : S ⊆ F i ∪ (T x y ∪ T y x) := by
    intro z hmem
    by_cases hzi : z ∈ F i
    · exact mem_union_left _ hzi
    apply mem_union_right
    rcases parity_triple (heq x hx y hy) (heq x hx z hmem) hxy with hzx|hzy
    · exact mem_union_left _ (mem_filter.mpr ⟨hmem,hzx,
        hz z hmem hzi y (by simp) (by rw [hzx]; exact hxy)⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hmem,hzy,
        hz z hmem hzi x (by simp) (by rw [hzy]; exact hxy.symm)⟩)
  have ht := (card_le_card hsub).trans ((card_union_le _ _).trans
    (Nat.add_le_add (hm.1 i) ((card_union_le _ _).trans
      (Nat.add_le_add (box4_bound g he S x y) (box4_bound g he S y x)))))
  omega

def MissingFour (F : ZMod r → Finset (ZMod h)) : Prop :=
  ∃ b : ZMod h, ∀ z ∈ pool F, red 4 z ≠ red 4 b

theorem parity_sizes (g : BinaryRange q r) (he : h = (2*q)^2) (hm : Many F (2*q))
    (hn : ¬Hit F (2*q^2)) :
    MissingFour F ∧ (pool F).card < 2*q*r := by
  let S := fun t => (pool F).filter (fun z => red 2 z = t)
  have hmono (t) (hl : 4*q < (S t).card) :=
    split_parity g he hm hn (S := S t) (filter_subset ..)
      (fun _ hx _ hy => (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm) hl
  have hbound (t) : (S t).card ≤ max (4*q) (q^2) := by
    by_cases ht : (S t).card ≤ 4*q
    · exact le_max_of_le_left ht
    have hh := hmono t (lt_of_not_ge ht)
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (S t).card by omega)
    have hs : (S t).filter (fun z => red 4 z = red 4 x) = S t :=
      filter_eq_self.mpr fun z hz => hh z hz x hx
    have hu := fiber_le (by decide : 0 < 4)
      (show h = q^2*4 by rw [he]; ring) (S t) (red 4 x)
    rw [hs] at hu
    exact le_max_of_le_right hu
  constructor
  · obtain ⟨t,ht⟩ : ∃ t, 4*q < (S t).card := by
      by_contra! hh
      have hb := (pool_many hm).trans (by_boxes (pool F) (red 2) hh)
      rw [ZMod.card] at hb
      have ht := g.eight
      omega
    obtain ⟨x,hx⟩ := card_pos.mp ((Nat.zero_le _).trans_lt ht)
    have hd : 4 ∣ h := by rw [he,mul_pow]; exact dvd_mul_right ..
    have h2 : 2 ∣ h := dvd_trans (by decide : 2 ∣ 4) hd
    refine ⟨x+2,?_⟩
    intro z hz hz4
    have hz2 := ((red_eq_iff ..).mpr (((red_eq_iff ..).mp hz4).of_dvd (by decide : 2 ∣ 4)))
    have hx' := (mem_filter.mp hx).2
    have hzz : z ∈ S t := by
      refine mem_filter.mpr ⟨hz,?_⟩
      rw [hz2,← hx',red_eq h2,red_eq h2,map_add,map_ofNat]
      have h0 : (2 : ZMod 2) = 0 := by decide
      rw [h0,add_zero]
    have hne := (hmono t ht z hzz x hx).symm.trans hz4
    rw [red_eq hd,red_eq hd,map_add,map_ofNat] at hne
    exact (show (2 : ZMod 4) ≠ 0 by decide) (add_left_cancel (hne.symm.trans (add_zero _).symm))
  · have hu := by_boxes (pool F) (red 2) hbound
    rw [ZMod.card] at hu
    apply hu.trans_lt
    rw [mul_assoc]
    apply Nat.mul_lt_mul_of_pos_left _ (by decide)
    apply max_lt
    · rw [mul_comm q r]
      exact Nat.mul_lt_mul_of_pos_right g.four g.hq.pos
    · rw [pow_two]; exact Nat.mul_lt_mul_of_pos_left g.hqr g.hq.pos

end Independent
