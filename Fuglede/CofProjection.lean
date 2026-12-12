module
public import Fuglede.MultiResidual
public import Fuglede.CofCapacity

@[expose] public section
namespace Cofactor
open Independent FugledeCyclic Finset

variable {N p q r t : ℕ} [NeZero N] {A B : Finset (ZMod N)} {w : ZMod N}

theorem heights_zero (g : Data N p q r t) (hs : IsSpectralPair N A B)
    (hk : A.card = p*q*r*t) (ha : Axes A p q r w)
    (hp : (arm A p w).card ≤ (arm A r w).card)
    (hq : (arm A q w).card ≤ (arm A r w).card) (s : ZMod N) :
    ZeroAt (fiber B q s) ((p*r)^2) := by
  have : NeZero q := ⟨g.hq.ne_zero⟩
  have : NeZero ((p*r)^2) := ⟨pow_ne_zero _ (Nat.mul_pos g.hp.pos g.hr.pos).ne'⟩
  have he := g.rot.rot.swap.eq
  have hc := g.rot.rot.swap.params.hc
  have hd : (p*r)^2 ∣ N := ⟨_,he⟩
  have cross {a b} (ha' : a ∈ arm A p w) (hb' : b ∈ arm A r w) :
      addOrderOf (q^2 • (a-b)) = (p*r)^2 := by
    have hp' := dvd_pow_self (p*r) (by decide : 2 ≠ 0)
    rw [Independent.scaled_order (he.trans (mul_comm ..)),red_sub hd]
    apply full_order g.hp g.hr rfl
    · rw [red_red ((dvd_mul_right ..).trans hp'),red_red ((dvd_mul_right ..).trans hp'),
        (ha.outside hb').1]
      exact (mem_filter.mp ha').2
    · rw [red_red ((dvd_mul_left ..).trans hp'),red_red ((dvd_mul_left ..).trans hp'),
        (ha.rot.outside ha').2]
      exact Ne.symm (mem_filter.mp hb').2
  obtain ⟨a,ha',b,hb',hab⟩ := same_height g hs hk ha hq
  obtain ⟨u,hu,v,hv,huv⟩ := diff_height g hs hk ha hp hq
  have hne : a ≠ b := by
    intro h
    exact (mem_filter.mp ha').2 (h ▸ (ha.outside hb').1)
  have ht := unphase_exact g.hq he hc hs (mem_filter.mp ha').1 (mem_filter.mp hb').1 hne hab
  have hz : ∑ z ∈ B, charPair N z (q^2 • (u-v)) = 0 := by
    rw [charSum_zero_iff,cross hu hv,← cross ha' hb',← charSum_zero_iff]
    exact ht
  have heq (x : ZMod N) :
      ∑ z ∈ fiber B q x, charPair N z (q^2 • (u-v)) =
      ∑ z ∈ fiber B q s, charPair N z (q^2 • (u-v)) := by
    simp only [charPair_red (he.trans (mul_comm ..)),red_sub hd]
    exact cross_same_low g.hq he hc hs (mem_filter.mp hu).1 (mem_filter.mp hv).1 huv
      ((ha.rot.outside hu).1.trans (ha.outside hv).2.symm) x s
  have heq' (i : ZMod q) :
      ∑ z ∈ B.filter (fun z => red q z = i), charPair N z (q^2 • (u-v)) =
      ∑ z ∈ fiber B q s, charPair N z (q^2 • (u-v)) := by
    simpa only [fiber,red_cast g.rot.rot.rd1,ZMod.natCast_zmod_val] using heq i.val
  rw [← sum_fiberwise B (red q)] at hz
  simp only [heq',sum_const,card_univ,ZMod.card] at hz
  rw [nsmul_eq_mul] at hz
  intro z ho
  unfold coeff
  rw [charSum_zero_iff,ho,← cross hu hv,← charSum_zero_iff]
  exact (mul_eq_zero.mp hz).resolve_left (Nat.cast_ne_zero.mpr g.hq.ne_zero)

theorem no_cross_count (g : Data N p q r t) (hs : IsSpectralPair N A B)
    (hk : A.card = p*q*r*t) (ha : Axes A p q r w)
    (hp : (arm A p w).card ≤ (arm A r w).card)
    (hq : (arm A q w).card ≤ (arm A r w).card) {x y s a : ZMod N}
    (hy : y ∈ B) (hl : red p x = red p y) (hyq : red q y = red q s)
    (hne : red (p^2) x ≠ red (p^2) y)
    (hap : red (p^2) a = red (p^2) x) (har : red (r^2) a = red (r^2) y) :
    (fiber (fiber B q s) ((p*r)^2) a).card = 0 := by
  rw [card_eq_zero]
  apply eq_empty_of_forall_notMem
  intro z hz
  obtain ⟨hz,hza⟩ := mem_filter.mp hz
  obtain ⟨hz,hzq⟩ := mem_filter.mp hz
  have hzp := (red_of (pow_dvd_pow_of_dvd (dvd_mul_right p r) 2) hza).trans hap
  have hzr := (red_of (pow_dvd_pow_of_dvd (dvd_mul_left r p) 2) hza).trans har
  have he : red (p*q*r) z = red (p*q*r) y :=
    (red_mult g.rc.symm).mpr ⟨(red_mult g.pq).mpr ⟨(OddReduction.lesser hzp).trans hl,
      hzq.trans hyq.symm⟩,OddReduction.lesser hzr⟩
  have he' := dominant_inj g hs hk ha hp hq hz hy he hzr
  exact hne (hzp.symm.trans (congrArg _ he'))

theorem one_high (g : Data N p q r t) (hs : IsSpectralPair N A B)
    (hk : A.card = p*q*r*t) (ha : Axes A p q r w)
    (hp : (arm A p w).card ≤ (arm A r w).card)
    (hq : (arm A q w).card ≤ (arm A r w).card) {x y : ZMod N}
    (hx : x ∈ B) (hy : y ∈ B) (hl : red (p*q*r) x = red (p*q*r) y) :
    red (p^2) x = red (p^2) y := by
  have : NeZero (p^2) := ⟨pow_ne_zero _ g.hp.ne_zero⟩
  have : NeZero (r^2) := ⟨pow_ne_zero _ g.hr.ne_zero⟩
  by_contra hne
  have hcop := (g.pr.pow_left 2).pow_right 2
  obtain ⟨a,hap,har⟩ := Data.crt hcop g.rot.rd g.rd (red (p^2) x) (red (r^2) y)
  obtain ⟨b,hbp,hbr⟩ := Data.crt hcop g.rot.rd g.rd (red (p^2) y) (red (r^2) x)
  obtain ⟨hlpq,hlr⟩ := (red_mult g.rc.symm).mp hl
  obtain ⟨hlp,hlq⟩ := (red_mult g.pq).mp hlpq
  have h1 := no_cross_count g hs hk ha hp hq hy hlp hlq.symm hne hap har
  have h2 := no_cross_count g hs hk ha hp hq hx hlp.symm rfl (Ne.symm hne) hbp hbr
  have hd : (p*r)^2 ∣ N := ⟨_,g.rot.rot.swap.eq⟩
  have he : (p*r)^2 = p*(p*r^2) := by ring
  have he' : (p*r)^2 = r*(r*p^2) := by ring
  have hd1 : p*r^2 ∣ N := (show p*r^2 ∣ (p*r)^2 by rw [he]; exact dvd_mul_left ..).trans hd
  have hd2 : r*p^2 ∣ N := (show r*p^2 ∣ (p*r)^2 by rw [he']; exact dvd_mul_left ..).trans hd
  have eq := rectangle_counts hd hd1 hd2 (proper_order g.hp g.hr rfl he he')
    (heights_zero g hs hk ha hp hq x) (x := a) (y := b) (z := y) (w := x)
    ((red_mult (g.pr.pow_right _)).mpr ⟨(OddReduction.lesser hap).trans hlp,har⟩)
    ((red_mult (g.pr.symm.pow_right _)).mpr ⟨(OddReduction.lesser hbr).trans hlr,hbp⟩)
    ((red_mult (g.pr.symm.pow_right _)).mpr ⟨(OddReduction.lesser har).trans hlr.symm,hap⟩)
    ((red_mult (g.pr.pow_right _)).mpr ⟨(OddReduction.lesser hbp).trans hlp.symm,hbr⟩)
  have hpos : 0 < (fiber (fiber B q x) ((p*r)^2) x).card :=
    card_pos.mpr ⟨x,mem_filter.mpr ⟨mem_filter.mpr ⟨hx,rfl⟩,rfl⟩⟩
  omega

end Cofactor
