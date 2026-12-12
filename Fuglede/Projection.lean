module
public import Fuglede.Multiplicity

/-!
# Projection in the presence of small multiplicities

The digit pieces, their products, and their Fourier coefficient comparison
are from Uyar. The proof tests the sum of the child pieces against its
off-block part and never assumes the prime is absent from the cardinality.
-/

@[expose] public section

namespace Independent
open Matrix Finset FugledeCyclic
open scoped MatrixOrder ComplexOrder

variable {N h P n j a b : ℕ} [NeZero N] [NeZero h] {A B : Finset (ZMod N)}

theorem gap_step_bound {d : ℕ} [NeZero P] (hp : P.Prime)
    (he : N = h*P^n) (hc : P.Coprime h) (hj : j < n) (hsp : IsSpectralPair N A B)
    (hle : lowerGram h (fiber A (P^j) w) B ≤ (d : ℂ) • (1 : Matrix B B ℂ))
    (hlt : d < (P-1)*B.card) (x y : B) :
    ∑ t : ZMod P, piece A P n h (j+1) (child (P^j) w t) (x.val-y.val) =
      piece A P n h j w (x.val-y.val) := by
  let Q := fun t : ZMod P => rectangle B A P n h (j+1) (child (P^j) w t)
  let S := rectangle B A P n h j w
  let G := lowerGram h (fiber A (P^j) w) B
  let u := fun x : B => P^j • (h • x.val)
  let v := fun x : B => P^(j+1) • (h • x.val)
  have hu (x y : B) : u x = u y ↔ P^j • (h • (x.val-y.val)) = 0 := by
    rw [smul_sub,smul_sub,sub_eq_zero]
  have hv (x y : B) : v x = v y ↔ P^(j+1) • (h • (x.val-y.val)) = 0 := by
    rw [smul_sub,smul_sub,sub_eq_zero]
  have hs (t) : Q t * Q t = (B.card : ℂ) • Q t := by
    ext i l
    simpa only [Q,rectangle,Matrix.mul_apply,Matrix.of_apply,Matrix.smul_apply,
      smul_eq_mul,max_self] using piece_mul hp he hc (by omega) hsp
        (child (P^j) w t) (j+1) (j+1) i l
  have ht (t) : Q t * S = (B.card : ℂ) • Q t := by
    have hd : P^j ∣ N := by rw [he]; exact dvd_mul_of_dvd_right (pow_dvd_pow _ hj.le) _
    have hs' : S = rectangle B A P n h j (child (P^j) w t) := by
      simp only [S,rectangle,piece,fiber,child_red hd]
    rw [hs']
    ext i l
    simpa only [Q,rectangle,Matrix.mul_apply,Matrix.of_apply,Matrix.smul_apply,
      smul_eq_mul,max_eq_left (Nat.le_succ j)] using piece_mul hp he hc (by omega)
        hsp (child (P^j) w t) (j+1) j i l
  have hoff (t s) (i l : B) (hh : u i ≠ u l) : Q t i l = Q s i l := by
    have hne : i.val ≠ l.val := fun e => hh (congrArg u (Subtype.ext e))
    have hz := hsp.2.2 _ i.property _ l.property hne
    have eq := piece_off hp he hc hj w _ (mt (hu i l).mpr hh) hz
    exact (eq t).trans (eq s).symm
  have hdiag (i l : B) (hh : u i = u l) : (∑ t, Q t) i l = S i l := by
    rw [Matrix.sum_apply]
    exact piece_diag he hp hj w _ ((hu i l).mp hh)
  have hs0 (i l : B) (hh : u i ≠ u l) : S i l = 0 := by
    simp only [S,rectangle,Matrix.of_apply,piece,mt (hu i l).mpr hh,↓reduceIte]
  have hv0 (i l : B) (hh : v i ≠ v l) : (∑ t, Q t) i l = 0 := by
    simp only [Q,Matrix.sum_apply,rectangle,Matrix.of_apply,piece,mt (hv i l).mpr hh,
      ↓reduceIte,sum_const_zero]
  have hg (i l : B) (hh : v i = v l) : (∑ t, Q t) i l = G i l := by
    have hd : P^j * P ∣ N := by
      rw [← pow_succ,he]; exact dvd_mul_of_dvd_right (pow_dvd_pow _ hj) _
    have hz := (hv i l).mp hh
    simp only [Q,Matrix.sum_apply,rectangle,Matrix.of_apply,piece,hz,↓reduceIte,
      G,lowerGram,← red_sub (show h ∣ N from ⟨_,he⟩),← charPair_red (he.trans (mul_comm ..))]
    rw [pow_succ P j]
    exact fiber_children hd (pow_pos hp.pos _) w _
  have heq := gram_gap v u Q S G hs ht hoff hdiag hs0 hv0 hg hle (by rwa [ZMod.card])
  simpa only [Matrix.sum_apply, Q, S, rectangle, Matrix.of_apply] using
    congrFun (congrFun heq x) y

theorem gap_step [NeZero P] (hp : P.Prime)
    (he : N = h*P^n) (hc : P.Coprime h) (hj : j < n) (hsp : IsSpectralPair N A B)
    (ha : Mult h (fiber A (P^j) w) a) (hb : Mult h B b) (hb' : 0 < b)
    (hlt : a*b*h < (P-1)*B.card) (x y : B) :
    ∑ t : ZMod P, piece A P n h (j+1) (child (P^j) w t) (x.val-y.val) =
      piece A P n h j w (x.val-y.val) := by
  exact gap_step_bound hp he hc hj hsp (lowerGram_bound ha hb hb' (Subset.refl _)) hlt x y

theorem orth_red (hp : P.Prime) (he : N = h*P^n) (hc : P.Coprime h) (hn : 0 < n)
    (hsp : IsSpectralPair N A B) (ha : Mult h A a) (hb : Mult h B b) (hb' : 0 < b)
    (hlt : a*b*h < (P-1)*B.card) : OrthRed h A B := by
  have : NeZero P := ⟨hp.ne_zero⟩
  intro x hx y hy hne
  have hd : h ∣ N := ⟨_,he⟩
  let z := x-y
  let f := fun s => charPair N s (P^n • z)
  have main (l : ℕ) (hl : l ≤ n) (w : ZMod N) :
      ∑ s ∈ fiber A (P^l) w, f s = piece A P n h l w z := by
    induction hl using Nat.decreasingInduction generalizing w with
    | self =>
      have hz : P^n • (h • z) = 0 := by
        rw [← mul_smul, mul_comm, ← he, ← addOrderOf_dvd_iff_nsmul_eq_zero]
        exact order_dvd_N _
      simp only [piece,hz,↓reduceIte,f]
    | of_succ l hl ih =>
      have hd' : P^l * P ∣ N := by
        rw [← pow_succ,he]; exact dvd_mul_of_dvd_right (pow_dvd_pow _ hl) _
      have ha' : Mult h (fiber A (P^l) w) a := fun t =>
        le_trans (card_le_card (filter_subset_filter _ (filter_subset ..))) (ha t)
      rw [← fiber_children hd' (pow_pos hp.pos _) w f,← pow_succ]
      simp only [ih]
      exact gap_step hp he hc hl hsp ha' hb hb' hlt ⟨x,hx⟩ ⟨y,hy⟩
  simp only [← red_sub hd,← charPair_red (he.trans (mul_comm ..))]
  have hw := main 0 (Nat.zero_le n) 0
  rw [pow_zero,fiber_one] at hw
  refine hw.trans ?_
  rw [piece,pow_zero,one_smul]
  split
  next hh =>
    rw [fiber_one]
    simpa only [one_smul,hh,add_zero,z] using
      vanish_twist hp he hc hn hp.not_dvd_one (hsp.2.2 x hx y hy hne)
  next => rfl

theorem project_of_gap (hp : P.Prime) (he : N = h*P^n) (hc : P.Coprime h) (hn : 0 < n)
    (hsp : IsSpectralPair N A B) (ha : Mult h A a) (hb : Mult h B b)
    (hlt : a*b*h < (P-1)*A.card) : Projects h A B := by
  have pos {U : Finset (ZMod N)} {d : ℕ} (hu : U.Nonempty) (hd : Mult h U d) : 0 < d := by
    obtain ⟨x,hx⟩ := hu
    apply lt_of_lt_of_le _ (hd (red h x))
    exact card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,rfl⟩⟩
  exact Projects.of_orth hsp (orth_red hp he hc hn hsp ha hb (pos hsp.symm.1 hb)
    (by rwa [← hsp.2.1])) (orth_red hp he hc hn hsp.symm hb ha (pos hsp.1 ha)
      (by rwa [mul_comm b a]))

end Independent
