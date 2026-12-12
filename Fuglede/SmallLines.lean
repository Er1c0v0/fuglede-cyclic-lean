module
public import Fuglede.Subsection

/-! Project onto a single q-low block before applying the p-line projections.
Only the differences of the frequency classes need to be small. -/
@[expose] public section
namespace Independent.Sizes
open Finset FugledeCyclic Matrix
open scoped MatrixOrder ComplexOrder
variable {p q r h s d b : ℕ} [NeZero h] [NeZero r] {U : Finset (ZMod h)}
variable {F G : ZMod r → Finset (ZMod h)}

def AvoidDiff (F : ZMod r → Finset (ZMod h)) (p : ℕ) : Prop :=
  ∀ i j, ∀ x ∈ F i \ F j, ∀ y ∈ F i \ F j, addOrderOf (x-y) ≠ p

omit [NeZero r] in
theorem variation_bound (g : Axes p q r b) (hh : h = (p*q)^2)
    (ha : AvoidDiff F p) (a : ZMod h) (i j : ZMod r) :
    (sectionAt p (F i) a \ sectionAt p (F j) a).card < q*r := by
  have heq : sectionAt p (F i) a \ sectionAt p (F j) a = sectionAt p (F i \ F j) a := by
    ext z
    simp only [sectionAt,mem_sdiff,mem_filter]
    tauto
  rw [heq]
  exact (section_limit g.hq g.hp g.cop.symm (hh.trans (by rw [mul_comm])) (ha i j) a).trans_lt
    (by rw [pow_two]; exact Nat.mul_lt_mul_of_pos_left g.hqr g.hq.pos)

theorem tiny_support (g : Axes p q r b) (hsize : U.card ≤ p^2)
    (hcol : ∀ i, (F i).card ≤ q*b)
    (hD : Defect (p*q*b*r) (fun t => kernel U (F t))) (i j : ZMod r) :
    kernel U (F i) = kernel U (F j) := by
  apply local_matrix (by rw [ZMod.card]; exact g.hq2.trans g.hqr)
    (fun s => kernel U (F s)) ((p*q*b*r : ℕ) : ℂ)
    (fun _ => kernel_pos _ _) hD.1 _ hD.2 i j
  intro t Z hZ
  by_contra hne
  have hl := support_bound (fun x : U => x.val) (F t) (p*q*b*r) Z hne hZ
  rw [Fintype.card_coe,mul_comm (F t).card] at hl
  have hlt : p^2*(q*b) < p*q*b*r := by
    rw [show p^2*(q*b) = p*q*b*p by ring]
    exact Nat.mul_lt_mul_of_pos_left g.hpr (Nat.mul_pos (Nat.mul_pos g.hp.pos g.hq.pos) g.positive)
  exact hlt.not_ge (hl.trans (Nat.mul_le_mul hsize (hcol t)))

theorem small_section (g : Axes p q r b) (hh : h = (p*q)^2)
    (he : h = p*s) (he' : h = q*d) (hd : p ∣ d)
    (hu : Whole s U) (hne : U.Nonempty) (hsize : U.card ≤ p^2)
    (ha : AvoidDiff F p) (hwhole : ∀ i j, Whole d (F i \ F j))
    (hD : Defect (p*q*b*r) (fun t => kernel U (F t))) (a : ZMod h) :
    ∀ i j, kernel U (sectionAt p (F i) a) = kernel U (sectionAt p (F j) a) := by
  let k := p*q*b*r
  let V := fun t => sectionAt p (F t) a
  let D := fun t => kernel U (V t)
  have hτ : 2 < Fintype.card (ZMod r) := by rw [ZMod.card]; exact g.hq2.trans g.hqr
  have hk : k ≠ 0 := (Nat.mul_pos (g.params hh).cp g.hr.pos).ne'
  have hpos : ∀ i, (D i).PosSemidef := fun _ => kernel_pos _ _
  have hs : (∑ t, D t) ≤ (k : ℂ) • 1 := by
    apply le_trans _ hD.1
    apply sum_le_sum
    intro t _
    exact sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun z _ _ => (atom_psd _ z).nonneg)
  have hz (i j) : (k : ℂ) • D i - D i * D i = (k : ℂ) • D j - D j * D j :=
    line_defect he hu a _ (hD.2 i j)
  have hcop : r.Coprime U.card := by
    obtain ⟨l,hl⟩ := hu.dvd he
    have h1 : 0 < l := Nat.pos_of_mul_pos_left (hl ▸ card_pos.mpr hne : 0 < p*l)
    have h2 : l ≤ p := Nat.le_of_mul_le_mul_left (hl.ge.trans (by rwa [←pow_two])) g.hp.pos
    rw [hl]
    exact ((Nat.coprime_primes g.hr g.hp).mpr g.hpr.ne').mul_right
      (g.hr.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt h1 (h2.trans_lt g.hpr)))
  have hsame (i j) : (V i).card = (V j).card := by
    have ht := defect_congr hτ D hk hpos hs hz i j
      (kernel_trace U (V i)) (kernel_trace U (V j))
    have hm := Nat.ModEq.cancel_left_of_coprime hcop.gcd_eq_one
      (ht.of_dvd (show r ∣ k from dvd_mul_left ..))
    have hq' : (V i).card ≡ (V j).card [MOD q] := class_congr he' hd hwhole i j a
    have hr' := (Nat.modEq_and_modEq_iff_modEq_mul
      ((Nat.coprime_primes g.hq g.hr).mpr g.hqr.ne)).mp ⟨hq',hm⟩
    have hsub : (V i \ V j).card ≡ (V j \ V i).card [MOD q*r] := by
      apply Nat.ModEq.add_right_cancel' (V i ∩ V j).card
      rw [card_sdiff_add_card_inter,inter_comm,card_sdiff_add_card_inter]
      exact hr'
    have heq := Nat.ModEq.eq_of_lt_of_lt hsub (variation_bound g hh ha a i j)
      (variation_bound g hh ha a j i)
    have hu := congrArg (· + (V i ∩ V j).card) heq
    rwa [card_sdiff_add_card_inter,inter_comm,card_sdiff_add_card_inter] at hu
  have hbnd (i) : (V i).card ≤ q*b := by
    have ht := line_budget he hu a hne hD.1
    change p * ∑ j, (V j).card ≤ p*q*b*r at ht
    simp only [fun t => hsame t i, sum_const, card_univ, ZMod.card, smul_eq_mul] at ht
    rw [show p*q*b*r = p*(r*(q*b)) by ac_rfl] at ht
    exact Nat.le_of_mul_le_mul_left (Nat.le_of_mul_le_mul_left ht g.hp.pos) g.hr.pos
  exact tiny_support g hsize hbnd ⟨hs,hz⟩

theorem small_lines (g : Axes p q r b) (hh : h = (p*q)^2)
    (ha : Avoid F q) (hw : ∀ i j, Whole (p^2*q) (G i \ G j))
    (hcase : (∀ i, (G i).card ≤ q*b) ∨
      ((∀ i j, Whole (p*q^2) (F i \ F j)) ∧ AvoidDiff G p))
    (hexc : Case210.Exceptional (p*q*b*r) F G) : False := by
  have : NeZero p := ⟨g.hp.ne_zero⟩
  have he : h = p*(p*q^2) := by rw [hh]; ring
  have he' : h = q*(p^2*q) := by rw [hh]; ring
  obtain ⟨i,a,hne,hsize,hD,hm⟩ := exceptional_section g.hq he' hw ha g.hp g.cop hh hexc
  let U := sectionAt q (exclusive F i) a
  rcases hcase with hc|⟨hx,hy⟩
  · exact hm (tiny_support g hsize hc hD)
  have hdp : p ∣ h := ⟨_,he⟩
  have hu : Whole (p*q^2) U := (period_exclusive g.hr hx i).restrict
    (dvd_mul_of_dvd_right (dvd_pow_self q (by decide : 2 ≠ 0)) _) _
  have eq := small_section g hh he he' (dvd_mul_of_dvd_left (dvd_pow_self p (by decide : 2 ≠ 0)) _)
    hu hne hsize hy hw hD
  have hsum (z) :
      (∑ t : ZMod p, kernel U (sectionAt p (G z) (t.val : ZMod h))) = kernel U (G z) := by
    simp only [kernel,sectionAt,red_cast hdp,ZMod.natCast_zmod_val]
    exact sum_fiberwise _ (red p) _
  apply hm
  intro j l
  rw [← hsum j,← hsum l]
  exact sum_congr rfl fun t _ => eq _ j l

end Independent.Sizes
