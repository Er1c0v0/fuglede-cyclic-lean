module
public import Fuglede.MultiResidual

/-! Non-overlapping pure-prime constraints at a wide digit. -/
@[expose] public section
namespace Independent.Sizes
open Finset FugledeCyclic Matrix
open scoped MatrixOrder ComplexOrder
variable {N p q r h c d : ℕ} [NeZero h] [NeZero r] [NeZero N]
variable {F G : ZMod r → Finset (ZMod h)} {A B : Finset (ZMod N)}

theorem hit_if_large (hp : p.Prime) (hq : q.Prime) (hpq : p < q) (hr : r.Prime)
    (hr2 : 2 < r) (he : h = (p*q)^2) (hm : ∀ i, p*q < (F i).card) :
    Hit F h ∨ FixedLow p F ∨ FixedLow q F := by
  by_cases hn : Hit F h
  · exact Or.inl hn
  have hn' (v) : (F v).Nonempty := card_pos.mp ((Nat.zero_le _).trans_lt (hm v))
  obtain ⟨a,ha⟩ := hn' 0
  have hh : (pool F).Nonempty := ⟨a,pool_mem.mpr ⟨0,ha⟩⟩
  rcases fixed_or_cross p q hh with ⟨w,hw⟩|⟨w,hw⟩|⟨x,hx,y,hy,hxp,hxq⟩
  · exact Or.inr (Or.inl (fun _ ha _ hb =>
      (filter_eq_self.mp hw _ ha).trans (filter_eq_self.mp hw _ hb).symm))
  · exact Or.inr (Or.inr (fun _ ha _ hb =>
      (filter_eq_self.mp hw _ ha).trans (filter_eq_self.mp hw _ hb).symm))
  obtain ⟨i,hi⟩ := pool_mem.mp hx
  obtain ⟨j,hj⟩ := pool_mem.mp hy
  have hji : j = i := by
    by_contra hne
    exact hn ⟨i,j,Ne.symm hne,x,hi,y,hj,full_order hp hq he hxp hxq⟩
  subst j
  exfalso
  have hc (l t) (hlt : l ≠ t) (z u : ZMod h) (hz : z ∈ F l) (hu : u ∈ F t) :
      red p z = red p u ∨ red q z = red q u := by
    by_contra! h
    exact hn ⟨l,t,hlt,z,hz,u,hu,full_order hp hq he h.1 h.2⟩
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
      ((Nat.coprime_primes hp hq).mpr hpq.ne)).mp
        ⟨(red_eq_iff ..).mp hh'.1,(red_eq_iff ..).mp hh'.2⟩)
  have : Fact r.Prime := ⟨hr⟩
  obtain ⟨l,hl⟩ := exists_ne i
  obtain ⟨t,ht⟩ : ∃ t : ZMod r, t ∉ ({l,i} : Finset (ZMod r)) := by
    by_contra! h
    have hh' := card_le_card (show (univ : Finset (ZMod r)) ⊆ {l,i} from fun z _ => h z)
    rw [card_univ,ZMod.card,card_pair hl] at hh'
    exact (hr2).not_ge hh'
  rw [mem_insert,mem_singleton,not_or] at ht
  obtain ⟨u,hu⟩ := hn' t
  have hsub : F l ⊆ fiber univ (p*q) u := fun z hz =>
    mem_filter.mpr ⟨mem_univ _,align l t hl ht.2 (Ne.symm ht.1) z u hz hu⟩
  exact (hm l).not_ge ((card_le_card hsub).trans_eq (exact_box he _))

omit [NeZero r] in
theorem no_variation (hp : p.Prime) (hq : q.Prime) (hq2 : 2 < q) (hh : h = (p*q)^2)
    (hc : CrossEq G F) (ht : Hit G h) (h1 : Avoid F p) (h2 : Avoid F q) :
    ∀ i j, F i = F j := by
  have hs : h = p*(p*q^2) := by rw [hh]; ring
  have hd : h = q*(q*p^2) := by rw [hh]; ring
  have hwhole := whole_from_cube hp hq hq2 hh hs hd hc ht h2
  have hsub (i j) : F i ⊆ F j := by
    intro x hx
    by_contra hn
    let y := (↑(p*q^2) : ZMod h)+x
    have hdiv : p*q^2 ∣ h := by rw [hs]; exact dvd_mul_left ..
    have he : red (p*q^2) y = red (p*q^2) x := by
      simp only [y,red_eq hdiv,map_add,map_natCast,ZMod.natCast_self,zero_add]
    have hy := (mem_sdiff.mp (hwhole i j x (mem_sdiff.mpr ⟨hx,hn⟩) y he)).1
    exact h1 i y hy x hx (by rw [show y-x = (↑(p*q^2) : ZMod h) by unfold y; abel,step_order hs])
  exact fun i j => Subset.antisymm (hsub i j) (hsub j i)

omit [NeZero r] in
theorem cols_avoid_general (g : Parameters h c r) (he : N = h*r^2)
    (hs : IsSpectralPair N A B) (w : ZMod N) (hp : p.Prime) (hd : p^2 ∣ h)
    (hn : ¬Low p A) : Avoid (cols h B w (r := r)) p := by
  intro i x hx y hy ho
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
  obtain ⟨hu,hu'⟩ := mem_filter.mp hu
  obtain ⟨hv,hv'⟩ := mem_filter.mp hv
  have hne : u ≠ v := by
    rintro rfl
    rw [sub_self,addOrderOf_zero] at ho
    exact hp.ne_one ho.symm
  have hd' : h ∣ N := ⟨_,he⟩
  have ho' : addOrderOf (r^2 • (u-v)) = p^1 := by
    rw [scaled_order (he.trans (mul_comm ..)),red_sub hd',pow_one,ho]
  apply hn
  apply (pureZero_iff (hd.trans hd') (mem_Icc.mpr (by decide : 1 ≤ 1 ∧ 1 ≤ 2)) ho').mpr
  exact unphase_exact g.hr he g.hc hs.symm hu hv hne (hu'.trans hv'.symm)

theorem match_fixed (g : Parameters h c r) (he : N = h*r^2)
    (hs : IsSpectralPair N A B) (hb : ¬Low r B)
    (hp : p.Prime) (hh : h = p*d) (hbig : h < p*A.card)
    (hf : FixedLow p (rows h A (r := r)))
    (a w : ZMod N) (hav : Avoid (cols h B w (r := r)) p) :
    ∀ s t : ZMod r, compress h A B a w s = compress h A B a w t := by
  have hd := (dvd_pow_self r (by decide : 2 ≠ 0)).trans
    (show r^2 ∣ N by rw [he]; exact dvd_mul_left ..)
  have hi := low_inj g.hr he g.hc hs hb a
  apply local_matrix (by rw [ZMod.card]; exact g.hr2) (fun t => compress h A B a w t)
    (A.card : ℂ) (compress_pos he g.hc A B a w) (compress_le g.hr he g.hc hs a w) _
    (compress_difference g.hr he g.hc hs a w)
  intro t E heig
  by_contra hne
  apply not_fixed_of_witness hp hh hbig (fun z : fiber A r a => red h z.val)
    (fun x y h => Subtype.ext (hi x.property y.property h))
    (fun x y => hf _ (in_rows hd (mem_filter.mp x.property).1) _
      (in_rows hd (mem_filter.mp y.property).1)) _ (hav.inj hp hh t)
  refine ⟨E,hne,?_⟩
  rwa [←compress_sum he g.hc]

theorem match_avoiding (g : Parameters h c r) (hh : h = (p*q)^2) (he : N = h*r^2)
    (hp : p.Prime) (hq : q.Prime) (hpq : p < q) (hs : IsSpectralPair N A B)
    (hb : ¬Low r B) (hbig : h < p*A.card)
    (hsize : ∀ i : ZMod r, p*q < (rows h A i).card) (hnp : ¬Low p A) (hnq : ¬Low q A)
    (a w : ZMod N) : ∀ s t : ZMod r, compress h A B a w s = compress h A B a w t := by
  have hd : h = p^2*q^2 := hh.trans (mul_pow ..)
  have h1 := cols_avoid_general g he hs w hp (by rw [hd]; exact dvd_mul_right ..) hnp
  have h2 := cols_avoid_general g he hs w hq (by rw [hd]; exact dvd_mul_left ..) hnq
  rcases hit_if_large hp hq hpq g.hr g.hr2 hh hsize with ht|hf|hf
  · have heq := no_variation hp hq (hp.two_le.trans_lt hpq) hh
      (cross_families g.hr he g.hc hs hb w).1 ht h1 h2
    intro s t
    ext x y
    rw [compress_entry he g.hc,compress_entry he g.hc,heq s t]
  · exact match_fixed g he hs hb hp (show h = p*(p*q^2) by rw [hd,pow_two p,mul_assoc])
      hbig hf a w h1
  · exact match_fixed g he hs hb hq (show h = q*(q*p^2) by rw [hd,mul_comm (p^2),pow_two q,mul_assoc])
      (hbig.trans_le (Nat.mul_le_mul_right _ hpq.le)) hf a w h2

end Independent.Sizes
