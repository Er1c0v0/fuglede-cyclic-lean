module
public import Fuglede.Selected
public import Fuglede.Sparse
public import Fuglede.OddOrders

/-! The primes in this file are unordered.  The last coordinate is the
one singled out for a cut. -/
@[expose] public section
namespace Cofactor
open Independent FugledeCyclic Finset

variable {N p q r t d e : ℕ} [NeZero N] {A B : Finset (ZMod N)}

structure Data (N p q r t : ℕ) : Prop where
  hp : p.Prime
  hq : q.Prime
  hr : r.Prime
  op : 2 < p
  oq : 2 < q
  orm : 2 < r
  pq : p.Coprime q
  pr : p.Coprime r
  qr : q.Coprime r
  he : N = (p*q*r)^2
  ht : 1 < t
  hc : t.Coprime (p*q*r)

namespace Data
omit [NeZero N]
theorem swap (g : Data N p q r t) : Data N q p r t :=
  ⟨g.hq,g.hp,g.hr,g.oq,g.op,g.orm,g.pq.symm,g.qr,g.pr,by rw [mul_comm q p,g.he],g.ht,
    by rw [mul_comm q p]; exact g.hc⟩
theorem rot (g : Data N p q r t) : Data N q r p t :=
  ⟨g.hq,g.hr,g.hp,g.oq,g.orm,g.op,g.qr,g.pq.symm,g.pr.symm,by rw [g.he]; ring,g.ht,
    by rw [show q*r*p = p*q*r by ac_rfl]; exact g.hc⟩
theorem rev (g : Data N p q r t) : Data N r q p t := g.rot.swap
theorem eq (g : Data N p q r t) : N = (p*q)^2*r^2 := g.he.trans (mul_pow ..)
theorem rc (g : Data N p q r t) : r.Coprime (p*q) := (g.pr.mul_left g.qr).symm
theorem rd (g : Data N p q r t) : r^2 ∣ N := by rw [g.eq]; exact dvd_mul_left ..
theorem rd1 (g : Data N p q r t) : r ∣ N := (dvd_pow_self r (by decide : 2 ≠ 0)).trans g.rd
theorem pos (g : Data N p q r t) : 0 < p*q*r := Nat.mul_pos (Nat.mul_pos g.hp.pos g.hq.pos) g.hr.pos
theorem params (g : Data N p q r t) : Sizes.Parameters ((p*q)^2) (p*q*t) r :=
  ⟨g.hr,g.orm,g.rc.pow_right _,g.rc.mul_right (g.hc.symm.of_dvd_left (dvd_mul_left ..)),
    Nat.mul_pos (Nat.mul_pos g.hp.pos g.hq.pos) (Nat.zero_lt_of_lt g.ht)⟩
theorem ne (g : Data N p q r t) : p ≠ q := (Nat.coprime_primes g.hp g.hq).mp g.pq
theorem not_dvd (g : Data N p q r t) : ¬ p*q*r*t ∣ N := by
  rw [g.he,pow_two]
  intro hd
  have hu := Nat.dvd_of_mul_dvd_mul_left g.pos hd
  exact g.ht.ne' ((Nat.gcd_eq_left hu).symm.trans g.hc.gcd_eq_one)

end Data
theorem Data.crt {d e : ℕ} [NeZero d] [NeZero e] (hc : d.Coprime e) (hd : d ∣ N) (he : e ∣ N)
    (i : ZMod d) (j : ZMod e) : ∃ x : ZMod N, red d x = i ∧ red e x = j := by
  obtain ⟨k,hk,hl⟩ := Nat.chineseRemainder hc i.val j.val
  exact ⟨k,(red_cast hd k).trans (((ZMod.natCast_eq_natCast_iff ..).mpr hk).trans
    (ZMod.natCast_zmod_val i)), (red_cast he k).trans (((ZMod.natCast_eq_natCast_iff ..).mpr hl).trans
    (ZMod.natCast_zmod_val j))⟩

omit [NeZero N] in
theorem red_of {x y : ZMod N} (hd : d ∣ e) (h : red e x = red e y) : red d x = red d y :=
  (red_eq_iff ..).mpr (((red_eq_iff ..).mp h).of_dvd hd)

omit [NeZero N] in
theorem red_mult {x y : ZMod N} (hc : d.Coprime e) :
    red (d*e) x = red (d*e) y ↔ red d x = red d y ∧ red e x = red e y := by
  simp only [red_eq_iff, Nat.modEq_and_modEq_iff_modEq_mul hc]

theorem fix_drop [NeZero d] (he : N = r*d) (hs : IsSpectralPair N A B)
    {a} (ha : fiber A r a = A) :
    IsSpectralPair d (lower d r a A) (B.image (red d)) ∧ (lower d r a A).card = A.card := by
  have hk : (lower d r a A).card = A.card := by
    rw [lower,card_image_of_injOn (down_inj he a),ha]
  have hn : (lower d r a A).Nonempty := card_pos.mp (hk.symm ▸ card_pos.mpr hs.1)
  have hd : d ∣ N := by rw [he]; exact dvd_mul_left ..
  have hz (x) (hx : x ∈ B) (y) (hy : y ∈ B) (h : x ≠ y) :
      ∑ z ∈ lower d r a A, charPair d z (red d x - red d y) = 0 := by
    rw [← red_sub hd]
    exact (fixed_vanish he ha _).mpr (hs.2.2 _ hx _ hy h)
  have hi : Set.InjOn (red (N := N) d) ↑B := by
    intro x hx y hy heq
    by_contra hne
    have h := hz x hx y hy hne
    rw [heq,sub_self] at h
    exact (Nat.cast_ne_zero (R := ℂ)).mpr (card_pos.mpr hn).ne' (by simpa using h)
  refine ⟨⟨hn,by rw [hk,card_image_of_injOn hi,hs.2.1],?_⟩,hk⟩
  intro x hx y hy hne
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hx
  obtain ⟨c,hc,rfl⟩ := mem_image.mp hy
  exact hz b hb c hc (fun h => hne (congrArg _ h))

theorem no_fixed (g : Data N p q r t) (hs : IsSpectralPair N A B)
    (hk : A.card = p*q*r*t) : ¬ Fixed r A := by
  rintro ⟨a,ha⟩
  let M := p^2*r*q^2
  have he : N = r*M := by rw [g.he]; unfold M; ring
  have : NeZero M := ⟨right_ne_zero_of_mul (he ▸ NeZero.ne N : r*M ≠ 0)⟩
  obtain ⟨hs',hh⟩ := fix_drop he hs ha
  have ht : Common M (p*q*r*t) := by
    rcases g.ne.lt_or_gt with h|h
    · exact common_two_saturated g.hp g.hq h rfl g.pr g.qr ⟨t,by ac_rfl⟩
    · exact common_two_saturated g.hq g.hp h (by unfold M; ac_rfl) g.qr g.pr ⟨t,by ac_rfl⟩
  obtain ⟨T,hT⟩ := ht.tiles (hh.trans hk) hs'
  have hd := hT.card
  rw [hh,hk] at hd
  exact g.not_dvd ((show p*q*r*t ∣ M from ⟨_,hd.symm⟩).trans (by rw [he]; exact dvd_mul_left ..))

theorem not_two_low (g : Data N p q r t) (hs : IsSpectralPair N A B)
    (hk : A.card = p*q*r*t) (ha : Low r A) : ¬Low r B :=
  Sizes.low_unique g.params g.eq hs (hk.trans (mul_right_comm ..)) ha

theorem whole_excluded (g : Data N p q r t) (hs : IsSpectralPair N A B)
    (hk : A.card = p*q*r*t) (hw : Whole (r*(p*q)^2) A) : False := by
  have : NeZero r := ⟨g.hr.ne_zero⟩
  have : NeZero ((p*q)^2) := ⟨pow_ne_zero _ (Nat.mul_pos g.hp.pos g.hq.pos).ne'⟩
  have he : N = r*(r*(p*q)^2) := by rw [g.he]; ring
  have hd : (p*q)^2 ∣ N := ⟨_,g.eq⟩
  have hl : Low r B := by
    obtain ⟨x,hx⟩ := hs.1
    let y := (↑(r*(p*q)^2) : ZMod N) + x
    have hy : y ∈ A := by
      apply hw x hx
      have hd' : r*(p*q)^2 ∣ N := by rw [he]; exact dvd_mul_left ..
      simp only [y,red_eq hd',map_add,map_natCast,ZMod.natCast_self,zero_add]
    have ho : addOrderOf (y-x) = r^1 := by
      rw [show y-x = _ from add_sub_cancel_right _ _,pow_one,step_order he]
    have hne : y ≠ x := by
      rintro heq
      rw [heq,sub_self,addOrderOf_zero,pow_one] at ho
      exact g.hr.ne_one ho.symm
    exact (pureZero_iff g.rd (mem_Icc.mpr (by decide : 1 ≤ 1 ∧ 1 ≤ 2)) ho).mpr
      (hs.symm.2.2 _ hy _ hx hne)
  have sub (w : ZMod N) (s z : ZMod r) : cols ((p*q)^2) A w s ⊆ cols ((p*q)^2) A w z := by
    intro a ha
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    obtain ⟨y,hy,hy'⟩ := Data.crt (g.rc.pow_right 2 |>.pow_left 2) g.rd hd
      (red (r^2) (child r w z)) (red ((p*q)^2) x)
    have hxr := red_of (dvd_pow_self r (by decide : 2 ≠ 0)) (mem_filter.mp hx).2
    have hyr := red_of (dvd_pow_self r (by decide : 2 ≠ 0)) hy
    rw [child_red g.rd1] at hxr hyr
    exact mem_image.mpr ⟨y,mem_filter.mpr ⟨hw _ (mem_filter.mp hx).1 _
      ((red_mult (g.rc.pow_right _)).mpr ⟨hyr.trans hxr.symm,hy'⟩),hy⟩,hy'⟩
  have hc (w : ZMod N) (s z : ZMod r) : cols ((p*q)^2) A w s = cols ((p*q)^2) A w z :=
    Subset.antisymm (sub w s z) (sub w z s)
  have hh : High r A := by
    apply high_of_slices g.hr g.rd
    intro w s
    have ht := congrArg Finset.card (hc w s 0)
    unfold cols at ht
    rwa [card_image_of_injOn (exact_inj g.eq g.params.hc A _),
      card_image_of_injOn (exact_inj g.eq g.params.hc A _)] at ht
  have ht : Common ((p*q)^2) (p*q*t) := by
    rcases g.ne.lt_or_gt with h|h
    · exact common_pair_square g.hp g.hq h rfl
    · exact common_pair_square g.hq g.hp h (by rw [mul_comm])
  apply g.not_dvd
  rw [← hk]
  have hs' := hs.2.1.symm.trans (hk.trans (mul_right_comm ..))
  have hm : ∀ a w (s z : ZMod r), compress ((p*q)^2) B A a w s =
      compress ((p*q)^2) B A a w z := by
    intro a w s z
    ext i j
    rw [compress_entry g.eq g.params.hc,compress_entry g.eq g.params.hc,hc w s z]
  obtain ⟨hp,hcard,_⟩ := Sizes.layer_project_of_match g.params g.eq hs.symm hs'
    hl hh hm 0 (fun _ => 0)
  obtain ⟨T,hT⟩ := ht.tiles hcard hp.2.2
  rw [hk,mul_right_comm]
  have hc' := hT.card
  rw [hcard] at hc'
  rw [g.eq,←hc',pow_two r]
  exact ⟨T.card*r,by ac_rfl⟩
end Cofactor
