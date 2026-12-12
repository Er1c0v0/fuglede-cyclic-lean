module
public import Fuglede.Exceptional

@[expose] public section
namespace Independent
open Finset FugledeCyclic Matrix
open scoped MatrixOrder ComplexOrder

variable {h p q r n : ℕ} [NeZero h] [NeZero r]

def CrossEq (X Y : ZMod r → Finset (ZMod h)) : Prop :=
  ∀ i j, i ≠ j → ∀ x ∈ X i, ∀ y ∈ X j, ∀ s t, coeff (Y s) (x-y) = coeff (Y t) (x-y)

omit [NeZero h] in
theorem sdiff_witness {X Y : Finset (ZMod h)} (hn : X ≠ Y) (hs : Y.card ≤ X.card) :
    ∃ z, z ∈ X \ Y := by
  by_contra! hh
  exact hn (eq_of_subset_of_card_le (fun x hx =>
    by_contra fun hy => hh x (mem_sdiff.mpr ⟨hx,hy⟩)) hs)

theorem crossed_boxes (g : Range3 p q r) (he : h = (p*q)^2)
    (X Y : ZMod r → Finset (ZMod h))
    (hx : ∀ i, (X i).card = p*q) (hy : ∀ i, (Y i).card ≤ p*q)
    (hY : ∀ i, r ≤ (exclusive Y i).card)
    (hc : CrossEq X Y) (hd : CrossEq Y X)
    (i s t : ZMod r) {x y : ZMod h} (hxi : x ∈ X i) (hyi : y ∈ X i)
    (hdif : coeff (Y s) (x-y) ≠ coeff (Y t) (x-y)) :
    ∃ u v j, X i = fiber univ (p*q) u ∧ Y j = fiber univ (p*q) v := by
  have hp (a b) : PeriodDiff (p*q) (X a) (X b) := by
    apply period_of_cross g he (exclusive Y) hY (exclusive_disjoint Y)
    intro k l hkl u hu v hv
    exact hd k l hkl u (mem_filter.mp hu).1 v (mem_filter.mp hv).1 a b
  have hbox (a b) (h : X a ≠ X b) : ∃ u, X a = fiber univ (p*q) u := by
    obtain ⟨u,hu⟩ := sdiff_witness h (by rw [hx,hx])
    exact ⟨u,(hp a b).coset he (hx a).le hu⟩
  have : Fact r.Prime := ⟨g.hr⟩
  obtain ⟨l,hl⟩ := exists_ne i
  have hil : X i ≠ X l := by
    intro hh
    exact hdif (hc i l hl.symm x hxi y (hh ▸ hyi) s t)
  obtain ⟨u,hu⟩ := hbox i l hil
  have boxes (a) : ∃ z, X a = fiber univ (p*q) z := by
    by_cases h : X a = X i
    · exact ⟨u,h.trans hu⟩
    exact hbox a i h
  have hn : p*q ∣ h := by rw [he,pow_two]; exact dvd_mul_right ..
  have hxy : red (p*q) (x-y) = 0 := by
    rw [hu] at hxi hyi
    rw [red_sub hn,(mem_filter.mp hxi).2,(mem_filter.mp hyi).2,sub_self]
  have hdis (a b) (hab : a ≠ b) : Disjoint (X a) (X b) := by
    apply disjoint_left.mpr
    intro z hza hzb
    obtain ⟨w,hw⟩ := boxes b
    have hw' : z - (x-y) ∈ X b := by
      rw [hw] at hzb ⊢
      exact mem_filter.mpr ⟨mem_univ _,by rw [red_sub hn,hxy,sub_zero,(mem_filter.mp hzb).2]⟩
    have hh := hc a b hab z hza _ hw' s t
    rw [sub_sub_cancel] at hh
    exact hdif hh
  have hper : PeriodDiff (p*q) (Y s) (Y t) :=
    period_of_cross g he X (fun a => (hx a).symm ▸ g.hrn.le) hdis
      (fun a b hab x hx y hy => hc a b hab x hx y hy s t)
  have hst : Y s ≠ Y t := fun e => hdif (by rw [e])
  rcases le_total (Y t).card (Y s).card with h|h
  · obtain ⟨v,hv⟩ := sdiff_witness hst h
    exact ⟨u,v,s,hu,hper.coset he (hy s) hv⟩
  · obtain ⟨v,hv⟩ := sdiff_witness hst.symm h
    exact ⟨u,v,t,hu,hper.symm.coset he (hy t) hv⟩

omit [NeZero r] in
theorem box_coeff (he : h = n^2) (u v : ZMod h)
    {x y : ZMod h} (hx : x ∈ fiber univ n u) (hy : y ∈ fiber univ n u) :
    coeff (fiber univ n v) (x-y) = (n : ℂ)*charPair h v (x-y) := by
  have hn : 0 < n := Nat.pos_of_ne_zero (by
    rintro rfl; simp at he; exact NeZero.ne h he)
  have hd := (order_dvd_iff_modEq hn (he.trans (pow_two n)) (x := x) (y := y)).mpr
    ((red_eq_iff ..).mp ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm))
  unfold coeff
  rw [sum_congr (s₁ := fiber univ n v) (f := fun z => charPair h z (x-y)) rfl (g := fun _ => charPair h v (x-y))
      (fun z hz => eq_char_of_red hd (mem_filter.mp hz).2),
    sum_const,exact_box he,nsmul_eq_mul]

omit [NeZero r] in
theorem no_box_matrix {ι : Type} [Fintype ι] [DecidableEq ι]
    {k : ℕ} (he : h = n^2) (hsize : Fintype.card ι = n)
    (f : ι → ZMod h) (u v : ZMod h) (hf : ∀ i, f i ∈ fiber univ n u)
    (D : Matrix ι ι ℂ) (hd : ∀ i j, D i j = coeff (fiber univ n v) (f i - f j))
    (hle : D ≤ (k : ℂ) • 1) (hlt : k < n^2) : False := by
  have hn : n ≠ 0 := fun e => NeZero.ne h (he.trans (by simp [e]))
  have ha (i j) : D i j = (n : ℂ)*charPair h v (f i - f j) :=
    (hd i j).trans (box_coeff he u v (hf i) (hf j))
  have hb (i j l) : D i l * D l j = (n : ℂ) * D i j := by
    rw [ha i l,ha l j,ha i j,mul_mul_mul_comm,← charPair_add,sub_add_sub_cancel,mul_assoc]
  have hz : D = 0 := by
    apply strict_test D D hlt hle
    intro i j _
    rw [Matrix.mul_apply]
    simp only [hb,sum_const,card_univ,hsize,nsmul_eq_mul,Nat.cast_mul,pow_two,mul_assoc]
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp (hsize.symm ▸ Nat.pos_of_ne_zero hn)
  have hh := ha i i
  rw [hz,Matrix.zero_apply,sub_self,charPair_zero,mul_one] at hh
  exact (Nat.cast_ne_zero.mpr hn) hh.symm

end Independent
