module
public import Fuglede.MultiResidual
public import Fuglede.Case210Short

/-! The structural route: low and high digit balance followed by
two applications of low-class localization to the exceptional blocks. -/
@[expose] public section
namespace Independent.Case210
open Finset FugledeCyclic Matrix Sizes
open scoped MatrixOrder ComplexOrder
variable {N h p q a b r t : ℕ} [NeZero h] [NeZero r] [NeZero N]
variable {A B : Finset (ZMod N)}

theorem no_fixed_general (g : Multi p q r t) (hh : h = (p*q)^2) (he : N = h*r^2)
    (hs : IsSpectralPair N A B) (hk : A.card = p*q*t*r) (hb : High r B)
    (ha : Low r A) (ht : t < p) (v : Axes a b r t) (hab : p*q = a*b)
    (hta : t < a) (ha2 : 2 < a) (hb2 : 2 < b)
    (hgood : Good h r a A B ∨ Good h r b A B)
    (w : ZMod N) (hf : FixedLow a (cols h B w (r := r)))
    (hm : Many (cols h B w (r := r)) (p*q*t))
    (hw : Witness A.card (fun x : fiber B (r^2) w => red h x.val) (rows h A (0 : ZMod r)))
    (hX : Hit (rows h A (r := r)) h)
    (hE : AllExceptional (p*q*t*r) (cols h B w (r := r)) (rows h A)) : False := by
  let u := g.params hh
  let X := rows h A (r := r)
  let Y := cols h B w (r := r)
  let U := exclusive Y 0
  have hne : U.Nonempty := card_pos.mp (g.hr.pos.trans_le (hm.2 0))
  have hc := (cross_families g.hr he u.hc hs (low_unique u he hs hk ha) w).1
  obtain ⟨hsmall,hcase⟩ := fixed_bounds g hh he hs hk hb ha ht v hab w hf hm hw
  obtain ⟨hD,hn⟩ := hE 0
  have hv : Axes b a r t := ⟨v.hq,v.hp,g.hr,v.hpq.symm,v.hqr,v.hpr,g.ht⟩
  have he1 : h = (a*b)^2 := by rwa [← hab]
  have he2 : h = (b*a)^2 := by rw [mul_comm b a]; exact he1
  have hs' : h = a*(a*b^2) := by rw [he1]; ring
  have ht' : h = b*(a^2*b) := by rw [he1]; ring
  have hW (ha' : Avoid Y a) : Whole (a^2*b) U :=
    period_exclusive g.hr (whole_from_cube v.hq v.hp ha2 he2 ht' hs' hc hX ha') 0
  have hd : Defect (a*b*t*r) (fun s => kernel U (X s)) := by rwa [← hab]
  apply hn
  rcases hcase with ha'|⟨hgood',hlarge⟩
  · have hwh := hW ha'
    rcases hgood with h|h
    · have hx := (thin_axis g hh he hs hk hv (hab.trans (mul_comm ..)) h w).1
      rw [mul_comm (a^2)] at hwh
      rw [mul_comm a b] at hd
      have hle := hsmall.trans_lt (Nat.mul_lt_mul_of_pos_left hta v.hq.pos)
      exact local_lines hv he2 hx hwh hne (hle.trans (Nat.mul_lt_mul_of_pos_left v.hpr v.hq.pos))
        (Or.inl hle) hd
    · have hq := (thin_axis g hh he hs hk v hab h w).2.2.resolve_right
        (fun hy => whole_ne_avoid v.hq ht' hy hne hwh)
      exact short_lines v he1 hq hwh hsmall hd
  · obtain ⟨hx,_,hav⟩ := thin_axis g hh he hs hk v hab hgood' w
    rcases hav with hav|hav
    · have hper (i j) : PeriodDiff (a^2*b) (Y i) (Y j) :=
        fun _ hz => hit_coeff hc (large_hits v he1 hav hlarge hX hz) rfl i j
      have hw' : Whole (a^2*b) U := period_exclusive g.hr
        (fun i j _ hz _ heq => (hper i j).sdiff_dvd ⟨b,ht'.trans (mul_comm ..)⟩ hz heq) 0
      exact short_lines v he1 hav hw' hsmall hd
    · have hw' := period_exclusive g.hr (whole_from_cube v.hp v.hq hb2 he1 hs' ht' hc hX hav) 0
      have hr' := hsmall.trans_lt (Nat.mul_lt_mul_of_pos_left hta v.hq.pos)
      rw [mul_comm b a] at hr'
      exact local_lines v he1 hx hw' hne (hr'.trans (Nat.mul_lt_mul_of_pos_left v.hqr v.hp.pos))
        (Or.inl hr') hd

theorem all_match (g : Multi p q r t) (hp : 2 < p) (ht : t < p)
    (hh : h = (p*q)^2) (he : N = h*r^2)
    (hs : IsSpectralPair N A B) (hk : A.card = p*q*t*r)
    (ha : Low r A) (hb : High r B) (x w : ZMod N) :
    ∀ s t : ZMod r, compress h A B x w s = compress h A B x w t := by
  by_contra hm
  let u := g.params hh
  obtain ⟨hx,hy,hwit⟩ := Sizes.reciprocal u he hs hk ha hb x w hm
  have hY := all_cols u he hs hk ha x w hwit
  obtain ⟨E,hE,heig,_⟩ := hwit 0
  have hwX : Witness A.card (fun z : fiber A r x => red h z.val) (cols h B w (0 : ZMod r)) := by
    refine ⟨E,hE,?_⟩
    rw [compress_sum he u.hc] at heig
    exact heig
  unfold compress at heig
  rw [child_zero] at heig
  have hwY := Sizes.dual_witness u he hs hk ha x w hE heig
  have hX := all_rows u he hs hk ha x w hE heig
  have hl := low_unique u he hs hk ha
  have v := axes_of g g.hp g.hq g.hpq.ne g.hpr g.hqr
  have v' := axes_of g g.hq g.hp g.hpq.ne' g.hqr g.hpr
  have hf := (hit_or_fixed g.toGap3 hh hx).resolve_right (not_or.mpr
    ⟨rows_moving g hh he hs hk hl v rfl x w hwX,
      rows_moving g hh he hs hk hl v' (mul_comm ..) x w hwX⟩)
  have hgood := one_good g hh he hs hk ha (ht.trans g.hpr)
  rcases hit_or_fixed g.toGap3 hh hy with hg|hg|hg
  · exact no_both_axes g hp hh he hs hk ha ht w hx hy hf hg hX hY
  · exact no_fixed_general g hh he hs hk hb ha ht v rfl ht
      hp (hp.trans g.hpq) hgood w hg hy hwY hf hY
  · exact no_fixed_general g hh he hs hk hb ha ht v' (mul_comm ..) (ht.trans g.hpq)
      (hp.trans g.hpq) hp hgood.symm w hg hy hwY hf hY

omit [NeZero r] in
theorem structural_all (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p < q) (hqr : q < r) (he : N = (p*q*r)^2) (hs : IsSpectralPair N A B) :
    Tiles N A := by
  by_contra hn
  obtain ⟨hp2,t,ht,hlt,hc,hk⟩ := remaining_size hp hq hr hpq hqr he hs hn
  have hsmall := (Nat.le_mul_of_pos_left r (by omega : 0 < t)).trans_lt hlt
  have g : Multi p q r t := ⟨⟨hp,hq,hr,hpq,hqr,hsmall⟩,by omega,hc⟩
  have ht' : t < p := Nat.lt_of_mul_lt_mul_right
    ((Nat.mul_lt_mul_of_pos_left hqr g.ht).trans hlt)
  have : NeZero r := ⟨hr.ne_zero⟩
  have : NeZero ((p*q)^2) := ⟨pow_ne_zero _ (Nat.mul_pos hp.pos hq.pos).ne'⟩
  rw [mul_right_comm (p*q) r t] at hk
  rw [mul_pow (p*q)] at he
  have u := g.params (rfl : (p*q)^2 = (p*q)^2)
  have ht0 : Common ((p*q)^2) (p*q*t) := common_pair_square hp hq hpq rfl
  have aux {X Y : Finset (ZMod N)} (hs : IsSpectralPair N X Y)
      (hk : X.card = p*q*t*r) (ha : Low r X) : Tiles N X ∧ Tiles N Y := by
    have hb := high_general g rfl he ht ht' hs hk ha
    exact Sizes.mixed_of_match u ht0 he hs hk ha hb
      (all_match g hp2 ht' rfl he hs hk ha hb)
  apply hn
  rcases low_general g rfl he hs hk (ht'.trans g.hpr) with ha|hb
  · exact (aux hs hk ha).1
  · exact (aux hs.symm (hs.2.1.symm.trans hk) hb).2

omit [NeZero r] in
theorem structural_unitary (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p < q) (hqr : q < r) (he : N = (p*q*r)^2)
    (X Y : Finset (ZMod N)) (ha : X.Nonempty) (hb : X.card = Y.card)
    (hu : let U : Matrix X Y ℂ := Matrix.of fun x y =>
        Complex.exp (2 * Real.pi * Complex.I *
          ((x.val.val : ℂ) * (y.val.val : ℂ)) / (N : ℂ)) / (Real.sqrt (X.card : ℝ) : ℂ)
      Uᴴ * U = 1) :
    ∃ T : Finset (ZMod N), Function.Bijective (fun z : X × T => z.1.val + z.2.val) := by
  obtain ⟨T,hT⟩ := structural_all hp hq hr hpq hqr he (normalized_pair ha hb hu)
  exact ⟨T,hT.bijective⟩

end Independent.Case210
