module
public import Fuglede.Compress
public import Fuglede.BinaryFourier

/-! A primitive Fourier zero implies a rectangular identity. For differences
of indicators with at most one point per q-line this gives p-periodicity. -/
@[expose] public section
namespace Independent
open Finset FugledeCyclic

variable {h p q r s d : ℕ} [NeZero h] [NeZero r] {X Y : ZMod r → Finset (ZMod h)}

def Avoid (F : ZMod r → Finset (ZMod h)) (q : ℕ) : Prop :=
  ∀ i, ∀ x ∈ F i, ∀ y ∈ F i, addOrderOf (x-y) ≠ q

omit [NeZero r] in
theorem Avoid.inj (hq : q.Prime) (he : h = q*d) (ha : Avoid X q) (i : ZMod r) :
    Set.InjOn (red (N := h) d) ↑(X i) := by
  intro x hx y hy hxy
  have hd := (order_dvd_iff_modEq hq.pos he (x := x) (y := y)).mpr ((red_eq_iff ..).mp hxy)
  have ho := ((Nat.dvd_prime hq).mp hd).resolve_right (ha i x hx y hy)
  have hu := addOrderOf_dvd_iff_nsmul_eq_zero.mp (dvd_of_eq ho)
  rwa [one_smul,sub_eq_zero] at hu

theorem whole_ne_avoid (_hp : p.Prime) (he : h = p*s) (ha : Avoid X p)
    {i} (hne : (exclusive X i).Nonempty) (hw : Whole s (exclusive X i)) : False := by
  obtain ⟨x,hx⟩ := hne
  have hd : s ∣ h := by rw [he]; exact dvd_mul_left ..
  have hv : red s ((s : ZMod h)+x) = red s x := by
    simp only [red_eq hd,map_add,map_natCast,ZMod.natCast_self,zero_add]
  have hy := (mem_filter.mp (hw x hx _ hv)).1
  exact ha i _ hy x (mem_filter.mp hx).1 (by rw [add_sub_cancel_right,step_order he])

omit [NeZero h] in
theorem period_exclusive (hr : r.Prime) (hp : ∀ i j, Whole s (X i \ X j))
    (i : ZMod r) : Whole s (exclusive X i) := by
  have : Fact r.Prime := ⟨hr⟩
  intro x hx y hxy
  obtain ⟨hx,hh⟩ := mem_filter.mp hx
  have hd (j) (hj : j ≠ i) : y ∈ X i \ X j :=
    hp i j x (mem_sdiff.mpr ⟨hx,hh j hj⟩) _ hxy
  obtain ⟨j,hj⟩ := exists_ne i
  exact mem_filter.mpr ⟨(mem_sdiff.mp (hd j hj)).1,fun l hl => (mem_sdiff.mp (hd l hl)).2⟩

omit [NeZero h] in
theorem proper_order {l : ℕ} (hp : p.Prime) (hq : q.Prime) (he : h = (p*q)^2)
    (hs : h = p*s) (hd : h = q*d) (hl : l ∣ h) (hne : l ≠ h) :
    l ∣ s ∨ l ∣ d := by
  obtain ⟨w,hw⟩ := hl
  obtain ⟨z,hz,hzw⟩ := Nat.exists_prime_and_dvd (show w ≠ 1 by
    rintro rfl; rw [mul_one] at hw; exact hne hw.symm)
  have hzh : z ∣ (p*q)^2 := by rw [← he,hw]; exact dvd_mul_of_dvd_right hzw _
  have ht : z*l ∣ h := by rw [hw,mul_comm z l]; exact Nat.mul_dvd_mul_left _ hzw
  rcases hz.dvd_mul.mp (hz.dvd_of_dvd_pow hzh) with h|h
  · have heq := (Nat.prime_dvd_prime_iff_eq hz hp).mp h
    rw [heq,hs] at ht
    exact Or.inl (Nat.dvd_of_mul_dvd_mul_left hp.pos ht)
  · have heq := (Nat.prime_dvd_prime_iff_eq hz hq).mp h
    rw [heq,hd] at ht
    exact Or.inr (Nat.dvd_of_mul_dvd_mul_left hq.pos ht)

noncomputable def mark (U : Finset (ZMod h)) (x : ZMod h) : ℂ :=
  if x ∈ U then (h : ℂ) else 0

omit [NeZero r] in
theorem cube_difference (hp : p.Prime) (hq : q.Prime) (he : h = (p*q)^2)
    (hs : h = p*s) (hd : h = q*d)
    (hc : CrossEq Y X) (ht : Hit Y h) (i j : ZMod r)
    {x y u : ZMod h} (hxy : red s y = red s x) (hu : red d u = 0) :
    (mark (X i) x - mark (X j) x) - (mark (X i) y - mark (X j) y) =
      (mark (X i) (x+u) - mark (X j) (x+u)) -
      (mark (X i) (y+u) - mark (X j) (y+u)) := by
  have hsd : s ∣ h := by rw [hs]; exact dvd_mul_left ..
  have hdd : d ∣ h := by rw [hd]; exact dvd_mul_left ..
  let M := fun z => coeff (X i) z - coeff (X j) z
  have inv (a : ZMod h) : mark (X i) a - mark (X j) a =
      ∑ z, charPair h (-a) z * M z := by
    simp only [M,mul_sub,sum_sub_distrib,coeff_inverse,mark]
  rw [inv,inv,inv,inv,← sum_sub_distrib,← sum_sub_distrib]
  apply sum_congr rfl
  intro z _
  have heq (a) : charPair h (-(a+u)) z = charPair h (-a) z * charPair h (-u) z := by
    rw [neg_add,charPair_comm ( -a + -u),charPair_add,charPair_comm z (-a),charPair_comm z (-u)]
  rw [heq,heq]
  by_cases hfull : addOrderOf z = h
  · simp [M,hit_coeff hc ht hfull i j]
  rcases proper_order hp hq he hs hd (order_dvd_N z) hfull with h1|h2
  · have hv : red s (-y) = red s (-x) := by
      simpa only [red_eq hsd,map_neg] using congrArg Neg.neg hxy
    rw [eq_char_of_red h1 hv,sub_self,sub_self]
  · have hv : red d (-u) = red d (0 : ZMod h) := by
      rw [red_eq hdd,map_neg,← red_eq hdd,hu,neg_zero,red_eq hdd,map_zero]
    rw [eq_char_of_red h2 hv,charPair_comm 0,charPair_zero,mul_one,mul_one]

omit [NeZero r] in
theorem spare_shift (hq : q.Prime) (hq2 : 2 < q) (hd : h = q*d)
    (ha : Avoid X q) (j : ZMod r) (y : ZMod h) :
    ∃ u : ZMod h, u ≠ 0 ∧ red d u = 0 ∧ y + u ∉ X j := by
  let U := fiber univ d (0 : ZMod h)
  have hvc : U.card = q := box_size hd _
  let S := U.filter (fun u => y+u ∈ X j)
  have hdd : d ∣ h := by rw [hd]; exact dvd_mul_left ..
  have hS : S.card ≤ 1 := by
    apply card_le_one.mpr
    intro a ha' b hb'
    obtain ⟨ha',ha''⟩ := mem_filter.mp ha'
    obtain ⟨hb',hb''⟩ := mem_filter.mp hb'
    have hh := (mem_filter.mp ha').2.trans (mem_filter.mp hb').2.symm
    apply add_left_cancel (a := y)
    apply ha.inj hq hd j ha'' hb''
    simp only [red_eq hdd,map_add] at hh ⊢
    rw [hh]
  have hle : (insert (0 : ZMod h) S).card < U.card := by
    have := card_insert_le (0 : ZMod h) S
    omega
  obtain ⟨u,hu,hu'⟩ := exists_mem_notMem_of_card_lt_card hle
  have hu0 := (mem_filter.mp hu).2
  rw [red_eq hdd (0 : ZMod h),map_zero] at hu0
  exact ⟨u,fun h => hu' (mem_insert.mpr (Or.inl h)),hu0,
    fun h => hu' (mem_insert_of_mem (mem_filter.mpr ⟨hu,h⟩))⟩

omit [NeZero r] in
theorem whole_from_cube (hp : p.Prime) (hq : q.Prime) (hq2 : 2 < q)
    (he : h = (p*q)^2) (hs : h = p*s) (hd : h = q*d)
    (hc : CrossEq Y X) (ht : Hit Y h) (ha : Avoid X q) (i j : ZMod r) :
    Whole s (X i \ X j) := by
  intro x hx y hxy
  obtain ⟨hx,hx'⟩ := mem_sdiff.mp hx
  obtain ⟨u,hu,hu',huy⟩ := spare_shift hq hq2 hd ha j y
  have hux : x+u ∉ X i := by
    intro hu''
    apply hu
    have hdd : d ∣ h := by rw [hd]; exact dvd_mul_left ..
    have hh : red d (x+u) = red d x := by
      rw [red_eq hdd,map_add,← red_eq hdd,← red_eq hdd,hu',add_zero]
    exact add_left_cancel ((ha.inj hq hd i hu'' hx hh).trans (add_zero x).symm)
  have hv := cube_difference hp hq he hs hd hc ht i j hxy hu'
  have hh := congrArg Complex.re hv
  have hpos : 0 < (h : ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  simp only [mark,hx,hx',hux,huy,↓reduceIte,Complex.sub_re,Complex.natCast_re,Complex.zero_re] at hh
  by_contra hn
  rw [mem_sdiff] at hn
  split_ifs at hh <;> simp_all only [Complex.natCast_re,Complex.zero_re] <;>
    first | contradiction | linarith

end Independent
