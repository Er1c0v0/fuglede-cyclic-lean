module
public import Fuglede.MultiResidual
public import Fuglede.CofCube

@[expose] public section
namespace Cofactor
open Independent FugledeCyclic Finset

variable {N p q r t : ℕ} [NeZero N] {A B : Finset (ZMod N)} {w : ZMod N}

def Covers (A : Finset (ZMod N)) (p : ℕ) : Prop := ∀ a : ZMod N, (fiber A p a).Nonempty

theorem erase (g : Data N p q r t) (hm : ¬Covers A r)
    {z : ZMod N} (hl : red r z = 0) (hz : coeff A z = 0) : coeff A (r^2 • z) = 0 := by
  let h := (p*q)^2
  have : NeZero r := ⟨g.hr.ne_zero⟩
  have hc := g.params.hc
  by_cases heq : h • z = 0
  · unfold h at heq
    simpa only [heq,smul_zero,add_zero,coeff] using
      vanish_twist g.hr g.eq hc (by decide) g.hr.not_dvd_one hz
  have ho : addOrderOf (h • z) = r*1 := by
    have hu : r • (h • z) = 0 := by
      rw [← mul_smul,← addOrderOf_dvd_iff_nsmul_eq_zero]
      have hn : N = r*h*r := by unfold h; rw [g.he]; ring
      have he := (order_dvd_iff_modEq (x := z) (y := 0)
        (Nat.mul_pos g.hr.pos (pow_pos (Nat.mul_pos g.hp.pos g.hq.pos) 2)) hn).mpr
        ((red_eq_iff ..).mp (by rw [hl,red_eq g.rd1 (0 : ZMod N),map_zero]))
      rwa [sub_zero] at he
    rw [mul_one]
    exact ((Nat.dvd_prime g.hr).mp (addOrderOf_dvd_iff_nsmul_eq_zero.mpr hu)).resolve_left
      (fun he => heq (by simpa using addOrderOf_dvd_iff_nsmul_eq_zero.mp (dvd_of_eq he)))
  obtain ⟨a,ha⟩ := not_forall.mp hm
  rw [not_nonempty_iff_eq_empty] at ha
  unfold coeff
  rw [← sum_fiberwise A (red r)]
  apply sum_eq_zero
  intro i _
  have H := weighted_child g.hr g.eq hc (by decide) hz ho
    (show red 1 (i.val : ZMod N) = red 1 a from Subsingleton.elim _ _)
  rw [mul_one,ha,sum_empty] at H
  simpa only [fiber,red_cast g.rd1,ZMod.natCast_zmod_val] using H

omit [NeZero N] in
theorem collision (g : Data N p q r t) (hk : B.card = p*q*r*t) :
    ∃ x ∈ B, ∃ y ∈ B, x ≠ y ∧ red (p*q*r) x = red (p*q*r) y := by
  have : NeZero (p*q*r) := ⟨g.pos.ne'⟩
  apply exists_ne_map_eq_of_card_lt_of_maps_to (t := univ)
  · rw [card_univ,ZMod.card,hk]
    simpa only [mul_one] using Nat.mul_lt_mul_of_pos_left g.ht g.pos
  · exact fun _ _ => mem_univ _

theorem covers_one (g : Data N p q r t) (hs : IsSpectralPair N A B)
    (hk : A.card = p*q*r*t) : Covers A p ∨ Covers A q ∨ Covers A r := by
  by_contra! hn
  obtain ⟨hp,hq,hr⟩ := hn
  obtain ⟨x,hx,y,hy,hne,he⟩ := collision g (hs.2.1.symm.trans hk)
  obtain ⟨hpq,hr'⟩ := (red_mult g.rc.symm).mp he
  obtain ⟨hp',hq'⟩ := (red_mult g.pq).mp hpq
  have hl {s : ℕ} (hd : s ∣ N) (he : red s x = red s y) (l : ℕ) :
      red s (l • (x-y)) = 0 := by
    rw [red_eq hd,map_nsmul,← red_eq hd,red_sub hd,he,sub_self,smul_zero]
  have h₁ := erase g hr ((red_sub g.rd1 ..).trans (sub_eq_zero.mpr hr')) (hs.2.2 _ hx _ hy hne)
  have h₂ := erase g.rot hp (hl g.rot.rd1 hp' _) h₁
  rw [← mul_smul] at h₂
  have h₃ := erase g.rot.rot hq (hl g.rot.rot.rd1 hq' _) h₂
  rw [← mul_smul,show q^2*(p^2*r^2) = N by rw [g.he]; ring,
    addOrderOf_dvd_iff_nsmul_eq_zero.mp (order_dvd_N (x-y))] at h₃
  exact vanish_ne_zero A hs.1 h₃ rfl

def Axes (A : Finset (ZMod N)) (p q r : ℕ) (w : ZMod N) : Prop :=
  ∀ x ∈ A, (red p x = red p w ∨ red q x = red q w) ∧
    (red q x = red q w ∨ red r x = red r w) ∧
    (red r x = red r w ∨ red p x = red p w)

omit [NeZero N] in
theorem Axes.rot (ha : Axes A p q r w) : Axes A q r p w := by
  intro x hx
  obtain ⟨h1,h2,h3⟩ := ha x hx
  exact ⟨h2,h3,h1⟩

omit [NeZero N] in
theorem Axes.swap (ha : Axes A p q r w) : Axes A q p r w := by
  intro x hx
  obtain ⟨h1,h2,h3⟩ := ha x hx
  exact ⟨h1.symm,h3.symm,h2.symm⟩

omit [NeZero N] in
theorem Meets.rot (ha : Meets A p q r) : Meets A q r p := by
  obtain ⟨x,hx,y,hy,h1,h2,h3⟩ := ha
  exact ⟨x,hx,y,hy,h2,h3,h1⟩

theorem axes_aux (g : Data N p q r t) (hs : IsSpectralPair N A B)
    (hk : A.card = p*q*r*t) (hn : ¬Meets A p q r) (hc : Covers A r) :
    ∃ w, Axes A p q r w := by
  have : NeZero r := ⟨g.hr.ne_zero⟩
  have : NeZero (p*q) := ⟨(Nat.mul_pos g.hp.pos g.hq.pos).ne'⟩
  obtain ⟨x,hx,y,hy,hp,hq⟩ :=
    ((fixed_or_cross p q hs.1).resolve_left
      (no_fixed g.rot hs (by rw [hk]; ac_rfl))).resolve_left
      (no_fixed g.rot.rot hs (by rw [hk]; ac_rfl))
  have eq : red r x = red r y := by
    by_contra h; exact hn ⟨x,hx,y,hy,hp,hq,h⟩
  have meet (a) (ha : a ∈ A) (b) (hb : b ∈ A) (h : red r a ≠ red r b) :
      red p a = red p b ∨ red q a = red q b := by
    by_contra! he; exact hn ⟨a,ha,b,hb,he.1,he.2,h⟩
  have corner (z) (hz : z ∈ A) (ht : red r z ≠ red r x) :
      (red p z = red p x ∧ red q z = red q y) ∨
      (red p z = red p y ∧ red q z = red q x) := by
    rcases meet z hz x hx ht with h1|h1 <;>
      rcases meet z hz y hy (by rwa [← eq]) with h2|h2
    · exact (hp (h1.symm.trans h2)).elim
    · exact Or.inl ⟨h1,h2⟩
    · exact Or.inr ⟨h2,h1⟩
    · exact (hq (h1.symm.trans h2)).elim
  have align (a) (ha : a ∈ A) (ha' : red r a ≠ red r x)
      (b) (hb : b ∈ A) (hb' : red r b ≠ red r x) (he : red r a ≠ red r b) :
      red p a = red p b ∧ red q a = red q b := by
    have hm := meet a ha b hb he
    rcases corner a ha ha' with ⟨u,v⟩|⟨u,v⟩ <;>
      rcases corner b hb hb' with ⟨l,m⟩|⟨l,m⟩ <;>
      rw [u,v,l,m] at hm ⊢ <;> simp [hp,hq,hp.symm,hq.symm] at hm ⊢
  have two (z : ZMod N) : ∃ a ∈ A, red r a ≠ red r x ∧ red r a ≠ red r z := by
    have ht : ({red r x,red r z} : Finset _).card < (univ : Finset (ZMod r)).card := by
      rw [card_univ,ZMod.card]
      exact lt_of_le_of_lt ((card_insert_le ..).trans (by rw [card_singleton])) g.orm
    obtain ⟨j,_,h⟩ := exists_mem_notMem_of_card_lt_card ht
    obtain ⟨a,ha⟩ := hc j.val
    obtain ⟨ha,ha'⟩ := mem_filter.mp ha
    rw [red_cast g.rd1,ZMod.natCast_zmod_val] at ha'
    rw [mem_insert,mem_singleton,not_or] at h
    exact ⟨a,ha,by rw [ha']; exact h⟩
  obtain ⟨a,ha,ha',_⟩ := two x
  obtain ⟨b,hb,hb',hb''⟩ := two a
  obtain ⟨w,hw,hw'⟩ := Data.crt g.rc.symm (show p*q ∣ N by
    rw [g.eq]; exact dvd_mul_of_dvd_left (dvd_pow_self _ (by decide : 2 ≠ 0)) _) g.rd1 (red (p*q) a) (red r x)
  obtain ⟨hwp,hwq⟩ := (red_mult g.pq).mp hw
  refine ⟨w,fun z hz => ?_⟩
  rw [hwp,hwq,hw']
  by_cases h : red r z = red r x
  · exact ⟨meet z hz a ha (by rw [h]; exact ha'.symm),Or.inr h,Or.inl h⟩
  have pair : red p z = red p a ∧ red q z = red q a := by
    by_cases e : red r z = red r a
    · obtain ⟨u,v⟩ := align z hz h b hb hb' (by rw [e]; exact hb''.symm)
      obtain ⟨l,m⟩ := align b hb hb' a ha ha' hb''
      exact ⟨u.trans l,v.trans m⟩
    exact align z hz h a ha ha' e
  exact ⟨Or.inl pair.1,Or.inl pair.2,Or.inr pair.1⟩

theorem axes (g : Data N p q r t) (hs : IsSpectralPair N A B)
    (hk : A.card = p*q*r*t) (hn : ¬ Meets A p q r) :
    ∃ w, Axes A p q r w := by
  rcases covers_one g hs hk with h|h|h
  · obtain ⟨w,hw⟩ := axes_aux g.rot hs (by rw [hk]; ac_rfl) (fun h => hn h.rot.rot) h
    exact ⟨w,hw.rot.rot⟩
  · obtain ⟨w,hw⟩ := axes_aux g.rot.rot hs (by rw [hk]; ac_rfl) (fun h => hn h.rot) h
    exact ⟨w,hw.rot⟩
  exact axes_aux g hs hk hn h
end Cofactor
