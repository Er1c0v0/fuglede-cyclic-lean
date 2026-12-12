module
public import Fuglede.MultiResidual
public import Fuglede.Case210Hit

/-! On the q-lines, the opposite family has at most p² points
per fixed low q digit. We only need pt < r. -/
@[expose] public section
namespace Independent.Case210
open Finset FugledeCyclic Matrix Sizes
open scoped MatrixOrder ComplexOrder

variable {p q r t h k : ℕ} [NeZero h] [NeZero r]
variable {U : Finset (ZMod h)} {F G : ZMod r → Finset (ZMod h)}

/-- For an exceptional rectangle restricted to whole q-lines,
equal section sizes suffice. In the small case even that is unnecessary. -/
theorem line_match (g : Multi p q r t) (hh : h = (p*q)^2) (hpt : p*t < r)
    (ha : Avoid F q) (hu : Whole (p^2*q) U) (hne : U.Nonempty)
    (hsize : U.card ≤ p*q*t)
    (hcases : U.card ≤ q*t ∨ ∀ i j, Whole (p*q^2) (F i \ F j))
    (hD : Defect (p*q*t*r) (fun s => kernel U (F s))) (i j : ZMod r) :
    kernel U (F i) = kernel U (F j) := by
  have : NeZero q := ⟨g.hq.ne_zero⟩
  have he : h = q*(p^2*q) := by rw [hh]; ring
  have hd : q ∣ h := ⟨_,he⟩
  have hsum (z) :
      (∑ l : ZMod q, kernel U (sectionAt q (F z) (l.val : ZMod h))) = kernel U (F z) := by
    simp only [kernel,sectionAt,red_cast hd,ZMod.natCast_zmod_val]
    exact sum_fiberwise _ (red q) _
  rw [← hsum i,← hsum j]
  apply sum_congr rfl
  intro l _
  let a := (l.val : ZMod h)
  let V := fun s => sectionAt q (F s) a
  let D := fun s => kernel U (V s)
  let m := p*q*t*r
  have u := g.params hh
  have hτ : 2 < Fintype.card (ZMod r) := by rw [ZMod.card]; exact u.hr2
  have hk : m ≠ 0 := (Nat.mul_pos u.cp g.hr.pos).ne'
  have hpos : ∀ s, (D s).PosSemidef := fun _ => kernel_pos _ _
  have hs : (∑ s, D s) ≤ (m : ℂ) • 1 := by
    apply le_trans _ hD.1
    apply sum_le_sum
    intro s _
    exact sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun z _ _ => (atom_psd _ z).nonneg)
  have hz (b d) : (m : ℂ) • D b - D b * D b = (m : ℂ) • D d - D d * D d :=
    line_defect he hu a _ (hD.2 b d)
  have hcap (s) : (V s).card ≤ p^2 := section_cap g.toGap3 hh ha s a
  have hlt (s) : U.card * (V s).card < m := by
    rcases hcases with hsmall|hw
    · refine (Nat.mul_le_mul hsmall (hcap s)).trans_lt ?_
      rw [show q*t*p^2 = p*q*t*p by ring]
      exact Nat.mul_lt_mul_of_pos_left g.hpr u.cp
    have hcop : r.Coprime U.card := by
      obtain ⟨n,hn⟩ := hu.dvd he
      have h1 : 0 < n := Nat.pos_of_mul_pos_left (hn ▸ card_pos.mpr hne : 0 < q*n)
      have h2 : n ≤ p*t := Nat.le_of_mul_le_mul_left (hn.ge.trans (by
        rw [← mul_assoc,mul_comm q p]; exact hsize)) g.hq.pos
      rw [hn]
      exact ((Nat.coprime_primes g.hr g.hq).mpr g.hqr.ne').mul_right
        (g.hr.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt h1 (h2.trans_lt hpt)))
    have hsmall (b) : (V b).card < p*r :=
      (hcap b).trans_lt (by rw [pow_two]; exact Nat.mul_lt_mul_of_pos_left g.hpr g.hp.pos)
    have hsame (b d) : (V b).card = (V d).card := by
      have hcon := defect_congr hτ D hk hpos hs hz b d
        (kernel_trace U (V b)) (kernel_trace U (V d))
      have hr' := Nat.ModEq.cancel_left_of_coprime hcop.gcd_eq_one
        (hcon.of_dvd (show r ∣ m from dvd_mul_left ..))
      have hp' : (V b).card ≡ (V d).card [MOD p] :=
        class_congr (show h = p*(p*q^2) by rw [hh]; ring)
          (dvd_mul_of_dvd_right (dvd_pow_self q (by decide : 2 ≠ 0)) _) hw b d a
      exact Nat.ModEq.eq_of_lt_of_lt ((Nat.modEq_and_modEq_iff_modEq_mul
        ((Nat.coprime_primes g.hp g.hr).mpr g.hpr.ne)).mp ⟨hp',hr'⟩) (hsmall b) (hsmall d)
    have hbnd : (V s).card ≤ p*t := by
      have ht := line_budget he hu a hne hD.1
      change q*(∑ b, (V b).card) ≤ p*q*t*r at ht
      simp only [fun b => hsame b s,sum_const,card_univ,ZMod.card,smul_eq_mul] at ht
      rw [show p*q*t*r = q*(r*(p*t)) by ac_rfl] at ht
      exact Nat.le_of_mul_le_mul_left (Nat.le_of_mul_le_mul_left ht g.hq.pos) g.hr.pos
    exact (Nat.mul_le_mul hsize hbnd).trans_lt (Nat.mul_lt_mul_of_pos_left hpt u.cp)
  apply local_matrix hτ D m hpos hs _ hz i j
  intro b Z hZ
  by_contra hne'
  have hl := support_bound (fun x : U => x.val) (V b) m Z hne' hZ
  rw [Fintype.card_coe,mul_comm] at hl
  exact (hlt b).not_ge hl

def Exceptional (m : ℕ) (F G : ZMod r → Finset (ZMod h)) : Prop :=
  ∃ i, Defect m (fun s => kernel (exclusive F i) (G s)) ∧
    ¬ ∀ s t, kernel (exclusive F i) (G s) = kernel (exclusive F i) (G t)

theorem hit_eliminate (g : Multi p q r t) (hp : 2 < p) (hh : h = (p*q)^2)
    (hpt : p*t < r) (hbig : p^2*q < r^2)
    (hf : Many F (p*q*t)) (hg : Many G (p*q*t))
    (hc : CrossEq F G) (hd : CrossEq G F)
    (hf' : Hit F h) (hg' : Hit G h) (ha : Avoid F q)
    (he : Exceptional (p*q*t*r) G F) : False := by
  obtain ⟨i,hD,hn⟩ := he
  obtain ⟨hw,hw'⟩ := opposite_whole g.toGap3 hp hh hbig hf ha hf' hg' hc hd
  exact hn (line_match g hh hpt ha (period_exclusive g.hr hw' i)
    (card_pos.mp (g.hr.pos.trans_le (hg.2 i)))
    ((card_le_card (filter_subset ..)).trans (hg.1 i)) (Or.inr hw) hD)

/-- A small family avoiding p can be eliminated even if it does not
itself realize a primitive cross-frequency. -/
theorem short_eliminate (g : Multi p q r t) (hp : 2 < p) (hh : h = (p*q)^2)
    (hpt : p*t < r) (hg : Many G (p*q*t)) (hc : CrossEq F G)
    (hf' : Hit F h) (hqa : Avoid F q ∨ Avoid G q) (hpa : Avoid G p)
    (hsmall : (G 0).card ≤ q*t) (he : Exceptional (p*q*t*r) G F)
    (heq : ∀ i, (G i).card = (G 0).card) : False := by
  obtain ⟨i,hD,hn⟩ := he
  have hu : h = q*(p^2*q) := by rw [hh]; ring
  have hw := period_exclusive g.hr (whole_from_cube g.hq g.hp hp
    (hh.trans (by rw [mul_comm])) hu (show h = p*(p*q^2) by rw [hh]; ring) hc hf' hpa) i
  have hne := card_pos.mp (g.hr.pos.trans_le (hg.2 i))
  have hq := hqa.resolve_right (fun h => whole_ne_avoid g.hq hu h hne hw)
  exact hn (line_match g hh hpt hq hw hne ((card_le_card (filter_subset ..)).trans (hg.1 i))
    (Or.inl ((card_le_card (filter_subset ..)).trans ((heq i).le.trans hsmall))) hD)

end Independent.Case210
