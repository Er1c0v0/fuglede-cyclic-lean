module
public import Fuglede.MultiResidual
public import Fuglede.Case210Bridge

/-! If the r labels use disjoint residues modulo p², an equation at
primitive frequencies forces at least one complete q-fibred layer. -/
@[expose] public section
namespace Independent.Case210
open Finset FugledeCyclic OddReduction Sizes
variable {p q r t h n : ℕ} [NeZero h] [NeZero r]
variable {F G : ZMod r → Finset (ZMod h)}

def Separate (p : ℕ) (F : ZMod r → Finset (ZMod h)) :=
  ∀ i j, ∀ x ∈ F i, ∀ y ∈ F j, red (p^2) x = red (p^2) y → i = j

theorem no_owner (g : Axes p q r t) (F : ZMod r → Finset (ZMod h)) :
    ∃ i, ∀ x ∈ F i, ∃ j, j ≠ i ∧ ∃ y ∈ F j, red p x = red p y := by
  have : NeZero p := ⟨g.hp.ne_zero⟩
  by_contra! hn
  choose x hx h using hn
  have hi : Function.Injective (fun i => red p (x i)) := by
    intro i j hij
    by_contra hn
    exact h i j (Ne.symm hn) _ (hx j) hij
  have hl := Fintype.card_le_of_injective _ hi
  rw [ZMod.card,ZMod.card] at hl
  exact g.hpr.not_ge hl

theorem Separate.missing (g : Axes p q r t) (hs : Separate p F) (x : ZMod h) :
    ∃ s, ∀ z ∈ F s, red p z ≠ red p x := by
  have : NeZero (p^2) := ⟨pow_ne_zero _ g.hp.ne_zero⟩
  by_contra! hn
  choose z hz h using hn
  have hi : Function.Injective (fun s => red (p^2) (z s)) :=
    fun i j hij => hs _ _ _ (hz i) _ (hz j) hij
  have hl : ((univ : Finset (ZMod r)).image (fun s => red (p^2) (z s))).card ≤ p := by
    apply capacity (pow_two p)
    intro a ha b hb
    obtain ⟨i,_,rfl⟩ := mem_image.mp ha
    obtain ⟨j,_,rfl⟩ := mem_image.mp hb
    have hd := dvd_pow_self p (by decide : 2 ≠ 0)
    rw [red_red hd,red_red hd,h,h]
  rw [card_image_of_injective _ hi,card_univ,ZMod.card] at hl
  exact g.hpr.not_ge hl

theorem Separate.whole (g : Axes p q r t) (hh : h = (p*q)^2)
    (hs : Separate p F) (hc : CrossEq G F) (hg : Hit G h) :
    ∃ i, Whole (p^2*q) (F i) := by
  obtain ⟨i,hi⟩ := no_owner g F
  refine ⟨i,?_⟩
  intro x hx x' hx'
  obtain ⟨j,hji,y,hy,hxy⟩ := hi x hx
  obtain ⟨s,hmiss⟩ := hs.missing g x
  have cp := (Nat.coprime_primes g.hp g.hq).mpr g.hpq
  have hp : p^2 ∣ h := by rw [hh,mul_pow]; exact dvd_mul_right ..
  have hq : q^2 ∣ h := by rw [hh,mul_pow]; exact dvd_mul_left ..
  obtain ⟨k,hk1,hk2⟩ := Nat.chineseRemainder ((cp.pow_left 2).pow_right 2) y.val x.val
  let z := (k : ZMod h)
  have hzy : red (p^2) z = red (p^2) y := by
    unfold z; rw [red_cast hp]; exact (ZMod.natCast_eq_natCast_iff ..).mpr hk1
  have hzx : red (q^2) z = red (q^2) x := by
    unfold z; rw [red_cast hq]; exact (ZMod.natCast_eq_natCast_iff ..).mpr hk2
  have hzp := (lesser hzy).trans hxy.symm
  have hzi : z ∉ F i := fun hz => hji (hs _ _ _ hy _ hz hzy.symm)
  have hzs : z ∉ F s := fun hz => hmiss z hz hzp
  have hxs : x ∉ F s := fun hx => hmiss x hx rfl
  let u := x'-x
  have hd : p^2*q ∣ h := by rw [hh,mul_pow,pow_two q,← mul_assoc]; exact dvd_mul_right ..
  have hu : red (p^2*q) u = 0 := (red_sub_eq hd _ _).mpr hx'
  have huz : red (p^2) (z+u) = red (p^2) z := by
    have hv : red (p^2) u = 0 := by
      rw [red_sub_eq hp]
      exact (red_mul_iff (cp.pow_left 2) ..).mp hx' |>.1
    rw [red_eq hp (z+u),map_add,← red_eq hp,← red_eq hp,hv,add_zero]
  have husi : z+u ∉ F i := fun hz => hji (hs _ _ _ hy _ hz (huz.trans hzy).symm)
  have huss : z+u ∉ F s := fun hz => hmiss _ hz ((lesser huz).trans hzp)
  have hx's : x' ∉ F s := fun hz =>
    hmiss _ hz (lesser ((red_mul_iff (cp.pow_left 2) ..).mp hx').1)
  have hv := cube_difference g.hp g.hq hh (show h = p*(p*q^2) by rw [hh]; ring)
    (show h = q*(p^2*q) by rw [hh]; ring) hc hg i s
    ((red_mul_iff (cp.pow_right 2) ..).mpr ⟨hzp,hzx⟩) hu
  by_contra hn
  have he : x+u = x' := add_sub_cancel _ _
  simp only [he,mark,hx,hxs,hzi,hzs,hn,hx's,husi,huss,↓reduceIte,sub_zero] at hv
  exact Nat.cast_ne_zero.mpr (NeZero.ne h) hv

theorem large_hit_or_fixed (g : Gap3 p q r) (he : h = (p*q)^2) (hm : ∀ i, p*q < (F i).card) :
    Hit F h ∨ FixedLow p F ∨ FixedLow q F := by
  by_cases hn : Hit F h
  · exact Or.inl hn
  have hh : (pool F).Nonempty :=
    card_pos.mp ((Nat.zero_le _).trans_lt ((hm 0).trans_le (card_le_card (show F 0 ⊆ pool F from fun _ hx => pool_mem.mpr ⟨0,hx⟩))))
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
  have hn' (v) : (F v).Nonempty := card_pos.mp ((Nat.zero_le _).trans_lt (hm v))
  obtain ⟨u,hu⟩ := hn' t
  apply (hm l).not_ge
  apply capacity (he.trans (pow_two _))
  intro z hz v hv
  exact (align l t hl ht.2 (Ne.symm ht.1) z u hz hu).trans
    (align t l ht.2 hl ht.1 u v hu hv)

end Independent.Case210
