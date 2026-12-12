module
public import Fuglede.MultiResidual
public import Fuglede.Case210Each

@[expose] public section
namespace Independent.Case210
open Finset FugledeCyclic Sizes Matrix
open scoped MatrixOrder ComplexOrder
variable {N h p q r a b t c : ℕ} [NeZero N] [NeZero h] [NeZero r]
variable {A B : Finset (ZMod N)}

omit [NeZero r] in
theorem axes_of (g : Multi p q r t) (ha : a.Prime) (hb : b.Prime) (hab : a ≠ b)
    (har : a < r) (hbr : b < r) : Axes a b r t := ⟨ha,hb,g.hr,hab,har,hbr,g.ht⟩

omit [NeZero h] [NeZero r] in
theorem low_exclusion (g : Multi p q r t) (hh : h = (p*q)^2) (he : N = h*r^2)
    (hs : IsSpectralPair N A B) (hk : A.card = p*q*t*r)
    (v : Axes a b r t) (hab : p*q = a*b) (hl : Low b A) : ¬Low b B := by
  have hc := ((Nat.coprime_primes v.hq v.hp).mpr v.hpq.symm).mul_right
    ((Nat.coprime_primes v.hq g.hr).mpr v.hqr.ne)
  have hN : N = (a*r)^2*b^2 := by rw [he,hh,hab]; ring
  exact no_double v.hq hN (hc.pow_right _) (show A.card = a*t*r*b by rw [hk,hab]; ac_rfl)
    (Nat.mul_pos (Nat.mul_pos v.hp.pos g.ht) g.hr.pos)
    ((g.factor (hab.trans (mul_comm ..)) v.hq v.hp v.hpq.symm).mul_right
      ((Nat.coprime_primes v.hq g.hr).mpr v.hqr.ne)) hs hl

omit [NeZero r] in
theorem thin_axis (g : Multi p q r t) (hh : h = (p*q)^2) (he : N = h*r^2)
    (hs : IsSpectralPair N A B) (hk : A.card = p*q*t*r)
    (v : Axes a b r t) (hab : p*q = a*b) (hgood : Good h r b A B) (w : ZMod N) :
    Thin a b (rows h A (r := r)) ∧ Thin a b (cols h B w (r := r)) ∧
    (Avoid (rows h A (r := r)) b ∨ Avoid (cols h B w (r := r)) b) := by
  have huh := g.params hh
  have hd : b^2 ∣ N := by rw [he,hh,hab,mul_pow]; exact dvd_mul_of_dvd_left (dvd_mul_left ..) _
  have hn : ¬b^2 ∣ A.card := by
    rw [hk]; exact g.unsat (hab.trans (mul_comm ..)) v.hq v.hp v.hpq.symm v.hqr
  have hh' : h = b^2*a^2 := by rw [hh,hab,mul_pow,mul_comm]
  have hc := (Nat.coprime_primes v.hq v.hp).mpr v.hpq.symm
  have hcol (i : ZMod r) : Covered b A (cols h B w i) :=
    covered_exact huh he hs.symm v.hq hd _
  refine ⟨fun i _ hs' => Covered.cap v.hq hd hh' hc (hs.2.1 ▸ hn) ((hgood i).mono hs'),
    fun i _ hs' => Covered.cap v.hq hd hh' hc hn ((hcol i).mono hs'),?_⟩
  by_cases hl : Low b A
  · left
    intro i x hx y hy ho
    exact low_exclusion g hh he hs hk v hab hl
      (hgood i x hx y hy 1 (by decide) (ho.trans (pow_one _).symm))
  right
  intro i x hx y hy ho
  exact hl (hcol i x hx y hy 1 (by decide) (ho.trans (pow_one _).symm))

theorem no_both_axes (g : Multi p q r t) (hp : 2 < p) (hh : h = (p*q)^2)
    (he : N = h*r^2) (hs : IsSpectralPair N A B) (hk : A.card = p*q*t*r)
    (ha : Low r A) (ht : t < p) (w : ZMod N)
    (hx : Many (rows h A (r := r)) (p*q*t)) (hy : Many (cols h B w (r := r)) (p*q*t))
    (hf : Hit (rows h A (r := r)) h) (hg : Hit (cols h B w (r := r)) h)
    (hX : AllExceptional (p*q*t*r) (rows h A (r := r)) (cols h B w))
    (hY : AllExceptional (p*q*t*r) (cols h B w (r := r)) (rows h A)) : False := by
  have u := g.params hh
  obtain ⟨hc,hd⟩ := cross_families g.hr he u.hc hs (low_unique u he hs hk ha) w
  have aux {a b} (v : Axes a b r t) (hb : 2 < b) (hab : p*q = a*b)
      (hgood : Good h r b A B) : False := by
    obtain ⟨tx,ty,hav⟩ := thin_axis g hh he hs hk v hab hgood w
    rw [hab] at hh hx hy hX hY
    rcases hav with hav|hav
    · exact both_hit v hb hh ty hav hc hd hf hg hx hX
    · exact both_hit v hb hh tx hav hd hc hg hf hy hY
  rcases one_good g hh he hs hk ha (ht.trans g.hpr) with h|h
  · exact aux (axes_of g g.hq g.hp g.hpq.ne' g.hqr g.hpr) hp (mul_comm ..) h
  · exact aux (axes_of g g.hp g.hq g.hpq.ne g.hpr g.hqr) (hp.trans g.hpq) rfl h

omit [NeZero r] in
/-- Obtain a row witness from a dual witness, even for unequal row counts. -/
theorem transfer_top (u : Parameters h c r) (he : N = h*r^2)
    (hs : IsSpectralPair N A B) (w : ZMod N) (i : ZMod r)
    {E : Matrix (fiber B (r^2) w) (fiber B (r^2) w) ℂ} (hne : E ≠ 0)
    (heig : dualBlock h A B w i * E = (B.card : ℂ) • E) :
    Witness A.card (fun x : fiber A r (i.val : ZMod N) => red h x.val) (cols h B w (0 : ZMod r)) := by
  let a : ZMod N := i.val
  let U := fiber A r a
  let V := fiber B (r^2) w
  let W := strip h U V
  obtain ⟨h1,h2⟩ := dual_factor u.hr he A B a w
  change rectangle V A r 2 h 1 a * E = (B.card : ℂ) • E at heig
  rw [h2,← hs.2.1] at heig
  have he' : (Wᴴ * W) * Eᵀᴴ = (A.card : ℂ) • Eᵀᴴ := by
    simpa only [Matrix.transpose_mul,Matrix.transpose_transpose,Matrix.transpose_smul,
      Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,Matrix.conjTranspose_smul,
      star_natCast] using! congrArg (fun Z => Zᵀᴴ) heig
  have hne' : W * Eᵀᴴ ≠ 0 := by
    intro h
    rw [Matrix.mul_assoc,h,Matrix.mul_zero] at he'
    have hz := (smul_eq_zero.mp he'.symm).resolve_left
      (Nat.cast_ne_zero.mpr (card_pos.mpr hs.1).ne')
    exact hne (by simpa using congrArg (fun Z => Zᴴᵀ) hz)
  let Z := W * Eᵀᴴ
  let X := Z * Zᴴ
  have hn : X ≠ 0 := fun h => hne' (Matrix.self_mul_conjTranspose_eq_zero.mp h)
  have hx : (W * Wᴴ) * X = (A.card : ℂ) • X := by
    have hz : (W * Wᴴ) * Z = (A.card : ℂ) • Z := by
      unfold Z
      rw [Matrix.mul_assoc W Wᴴ,← Matrix.mul_assoc Wᴴ,he',Matrix.mul_smul]
    unfold X
    rw [← Matrix.mul_assoc,hz,Matrix.smul_mul]
  refine ⟨X,hn,?_⟩
  rw [← compress_sum he u.hc,compress,child_zero,h1]
  exact hx

theorem rows_moving (g : Multi p q r t) (hh : h = (p*q)^2) (he : N = h*r^2)
    (hs : IsSpectralPair N A B) (hk : A.card = p*q*t*r) (hb : ¬Low r B)
    (v : Axes a b r t) (hab : p*q = a*b) (x w : ZMod N)
    (hw : Witness A.card (fun z : fiber A r x => red h z.val) (cols h B w (0 : ZMod r))) :
    ¬FixedLow a (rows h A (r := r)) := by
  intro hf
  have hd : a ∣ p*q := by rw [hab]; exact dvd_mul_right ..
  have hdh : a ∣ h := hd.trans (by rw [hh,pow_two]; exact dvd_mul_right ..)
  have hdr : r ∣ N := (dvd_pow_self r (by decide : 2 ≠ 0)).trans
    (show r^2 ∣ N by rw [he]; exact dvd_mul_left ..)
  have hc := ((Nat.coprime_primes v.hp v.hq).mpr v.hpq).mul_right
    ((Nat.coprime_primes v.hp g.hr).mpr v.hpr.ne)
  have hN : N = (b*r)^2*a^2 := by rw [he,hh,hab]; ring
  have hsize : A.card = b*t*r*a := by rw [hk,hab]; ac_rfl
  have low (x) (hx : x ∈ A) (y) (hy : y ∈ A) :=
    hf _ (in_rows hdr hx) _ (in_rows hdr hy)
  have hn : ¬ Low a A := by
    apply Sizes.no_heavy v.hp hN hc hsize (Subset.refl A)
    · rw [hsize]; simpa only [mul_one] using Nat.mul_lt_mul_of_pos_left v.hp.one_lt
        (Nat.mul_pos (Nat.mul_pos v.hq.pos g.ht) g.hr.pos)
    · intro x hx y hy; simpa only [red_red hdh] using low _ hx _ hy
  have u := g.params hh
  have hin := low_inj g.hr he u.hc hs hb x
  have hfac : h = a*(a*b^2) := by rw [hh,hab]; ring
  have hlt : h < a*A.card := by
    rw [hk,hfac]
    exact Nat.mul_lt_mul_of_pos_left (g.big hab v.hqr) v.hp.pos
  exact not_fixed_of_witness v.hp hfac hlt _ (fun x y h => Subtype.ext
    (hin x.property y.property h))
    (fun x y => low _ (mem_filter.mp x.property).1 _ (mem_filter.mp y.property).1) _
    ((cols_avoid g.toGap3 hh he hs w v.hp hd hn).inj v.hp hfac 0) hw

end Independent.Case210
