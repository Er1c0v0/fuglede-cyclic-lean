module
public import Fuglede.MultiResidual
public import Fuglede.Case210Balance

/-! Localize a defect family to a single low q digit before projecting
along the p-lines. Only the links to the other blocks need to agree. -/
@[expose] public section
namespace Independent.Case210
open Finset FugledeCyclic Matrix OddReduction
open scoped MatrixOrder ComplexOrder

variable {ι κ τ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype τ]
variable {k : ℕ} {D : τ → Matrix ι ι ℂ}

theorem restrict_links (hd : Defect k D) (e : κ → ι) (he : Function.Injective e)
    (hout : ∀ i j x z, z ∉ Set.range e → D i (e x) z = D j (e x) z)
    (hin : ∀ i j x z, z ∉ Set.range e → D i z (e x) = D j z (e x)) :
    Defect k (fun t => (D t).submatrix e e) := by
  constructor
  · have hh := (Matrix.le_iff.mp hd.1).submatrix e
    change ((k : ℂ) • ((1 : Matrix ι ι ℂ).submatrix e e) - (∑ t, D t).submatrix e e).PosSemidef at hh
    rw [Matrix.submatrix_one e he] at hh
    have hsum : (∑ t, D t).submatrix e e = ∑ t, (D t).submatrix e e := by
      ext x y
      simp only [Matrix.sum_apply,Matrix.submatrix_apply]
    rw [hsum] at hh
    exact Matrix.le_iff.mpr hh
  intro i j
  ext x y
  have ht := congrFun (congrFun (hd.2 i j) (e x)) (e y)
  simp only [Matrix.sub_apply,Matrix.smul_apply,Matrix.mul_apply,Matrix.submatrix_apply] at ht ⊢
  have hsum :
      (∑ z, D i (e x) (e z) * D i (e z) (e y)) -
      (∑ z, D j (e x) (e z) * D j (e z) (e y)) =
      (∑ z, D i (e x) z * D i z (e y)) - (∑ z, D j (e x) z * D j z (e y)) := by
    rw [← sum_sub_distrib,← sum_sub_distrib]
    apply Fintype.sum_of_injective e he
    · intro z hz
      rw [hout i j _ _ hz,hin i j _ _ hz,sub_self]
    · exact fun _ => rfl
  linear_combination ht - hsum

variable {p q r t h : ℕ} [NeZero h] [NeZero r]
variable {U : Finset (ZMod h)} {F G : ZMod r → Finset (ZMod h)}

structure Axes (p q r t : ℕ) : Prop where
  hp : p.Prime
  hq : q.Prime
  hr : r.Prime
  hpq : p ≠ q
  hpr : p < r
  hqr : q < r
  ht : 0 < t

def Thin (p q : ℕ) (F : ZMod r → Finset (ZMod h)) :=
  ∀ i, ∀ S ⊆ F i, (∀ x ∈ S, ∀ y ∈ S, red (p^2) x = red (p^2) y) → S.card ≤ q

omit [NeZero h] [NeZero r] in
theorem Thin.section (g : Axes p q r t) (ht : Thin p q G) (s) (a : ZMod h) :
    (sectionAt p (G s) a).card ≤ p*q := by
  let S := sectionAt p (G s) a
  have hi : (S.image (red (p^2))).card ≤ p :=
    p_image_bound g.hp (fun _ hx _ hy => (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)
  rw [mul_comm]
  refine (card_le_mul_card_image (f := red (p^2)) S q ?_).trans (Nat.mul_le_mul_left q hi)
  intro b _
  exact ht s _ ((filter_subset ..).trans (filter_subset ..))
    (fun _ hx _ hy => (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)

omit [NeZero r] in
theorem avoid_section (g : Axes p q r t) (hh : h = (p*q)^2) (ha : Avoid F q)
    (i : ZMod r) (a : ZMod h) : (sectionAt q (F i) a).card ≤ p^2 := by
  have : NeZero (p^2) := ⟨pow_ne_zero _ g.hp.ne_zero⟩
  let S := sectionAt q (F i) a
  have hi : Set.InjOn (red (N := h) (p^2)) ↑S := by
    intro x hx y hy hxy
    exact ha.inj g.hq (show h = q*(p^2*q) by rw [hh]; ring) i
      (mem_filter.mp hx).1 (mem_filter.mp hy).1
      ((red_mul_iff (((Nat.coprime_primes g.hp g.hq).mpr g.hpq).pow_left 2) ..).mpr
        ⟨hxy,(mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm⟩)
  change S.card ≤ p^2
  rw [← card_image_of_injOn hi]
  simpa only [ZMod.card] using card_le_univ (S.image (red (p^2)))

/-- If fewer than q p-lines are present, the trace congruence alone
forces equality of all fibre counts. After frequency separation the
weaker bound of fewer than r p-lines suffices. -/
theorem local_lines (g : Axes p q r t) (hh : h = (p*q)^2) (ht : Thin p q G)
    (hu : Whole (p*q^2) U) (hne : U.Nonempty) (hsize : U.card < p*r)
    (hcases : U.card < p*q ∨ ∀ i j, Whole (p^2*q) (G i \ G j))
    (hD : Defect (p*q*t*r) (fun s => kernel U (G s))) (i j : ZMod r) :
    kernel U (G i) = kernel U (G j) := by
  have : NeZero p := ⟨g.hp.ne_zero⟩
  have he : h = p*(p*q^2) := by rw [hh]; ring
  have hd : p ∣ h := ⟨_,he⟩
  have hsum (z) :
      (∑ l : ZMod p, kernel U (sectionAt p (G z) (l.val : ZMod h))) = kernel U (G z) := by
    simp only [kernel,sectionAt,red_cast hd,ZMod.natCast_zmod_val]
    exact sum_fiberwise _ (red p) _
  rw [← hsum i,← hsum j]
  apply sum_congr rfl
  intro l _
  let a := (l.val : ZMod h)
  let V := fun s => sectionAt p (G s) a
  let D := fun s => kernel U (V s)
  let m := p*q*t*r
  have hτ : 2 < Fintype.card (ZMod r) := by rw [ZMod.card]; exact g.hp.two_le.trans_lt g.hpr
  have hk : m ≠ 0 := (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos g.hp.pos g.hq.pos) g.ht) g.hr.pos).ne'
  have hpos : ∀ s, (D s).PosSemidef := fun _ => kernel_pos _ _
  have hs : (∑ s, D s) ≤ (m : ℂ) • 1 := by
    apply le_trans _ hD.1
    apply sum_le_sum
    intro s _
    exact sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun z _ _ => (atom_psd _ z).nonneg)
  have hz (b d) : (m : ℂ) • D b - D b * D b = (m : ℂ) • D d - D d * D d :=
    line_defect he hu a _ (hD.2 b d)
  have hcop {v : ℕ} (hv : v.Prime) (hpv : p ≠ v) (hl : U.card < p*v) : v.Coprime U.card := by
    obtain ⟨n,hn⟩ := hu.dvd he
    have h1 : 0 < n := Nat.pos_of_mul_pos_left (hn ▸ card_pos.mpr hne : 0 < p*n)
    have h2 : n < v := Nat.lt_of_mul_lt_mul_left (hn.ge.trans_lt hl)
    rw [hn]
    exact ((Nat.coprime_primes hv g.hp).mpr hpv.symm).mul_right
      (hv.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt h1 h2))
  have hsmall (s) : (V s).card < q*r :=
    (ht.section g s a).trans_lt (by rw [mul_comm p q]; exact Nat.mul_lt_mul_of_pos_left g.hpr g.hq.pos)
  have hsame (b d) : (V b).card = (V d).card := by
    have hcon := defect_congr hτ D hk hpos hs hz b d
      (kernel_trace U (V b)) (kernel_trace U (V d))
    have hr' := Nat.ModEq.cancel_left_of_coprime (hcop g.hr g.hpr.ne hsize).gcd_eq_one
      (hcon.of_dvd (show r ∣ m from dvd_mul_left ..))
    have hq' : (V b).card ≡ (V d).card [MOD q] := by
      rcases hcases with hsm|hw
      · exact Nat.ModEq.cancel_left_of_coprime (hcop g.hq g.hpq hsm).gcd_eq_one
          (hcon.of_dvd (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left ..) _) _))
      exact class_congr (show h = q*(p^2*q) by rw [hh]; ring)
        (dvd_mul_of_dvd_left (dvd_pow_self p (by decide : 2 ≠ 0)) _) hw b d a
    exact Nat.ModEq.eq_of_lt_of_lt ((Nat.modEq_and_modEq_iff_modEq_mul
      ((Nat.coprime_primes g.hq g.hr).mpr g.hqr.ne)).mp ⟨hq',hr'⟩) (hsmall b) (hsmall d)
  have hbnd (s) : (V s).card ≤ q*t := by
    have hl := line_budget he hu a hne hD.1
    change p*(∑ b, (V b).card) ≤ p*q*t*r at hl
    simp only [fun b => hsame b s,sum_const,card_univ,ZMod.card,smul_eq_mul] at hl
    rw [show p*q*t*r = p*(r*(q*t)) by ac_rfl] at hl
    exact Nat.le_of_mul_le_mul_left (Nat.le_of_mul_le_mul_left hl g.hp.pos) g.hr.pos
  apply local_matrix hτ D m hpos hs _ hz i j
  intro b Z hZ
  by_contra hne'
  have hl := support_bound (fun x : U => x.val) (V b) m Z hne' hZ
  rw [Fintype.card_coe,mul_comm] at hl
  have hlt : U.card * (V b).card < m := by
    rw [show m = p*r*(q*t) by unfold m; ac_rfl]
    exact (Nat.mul_le_mul_left _ (hbnd b)).trans_lt (Nat.mul_lt_mul_of_pos_right hsize
      (Nat.mul_pos g.hq.pos g.ht))
  exact hlt.not_ge hl

end Independent.Case210
