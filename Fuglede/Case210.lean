module
public import Fuglede.MultiResidual
public import Fuglede.Case210High
public import Fuglede.Case210Match

/-! Nonexistence at size 210, and all sizes when p = 3 or p² < r. -/
@[expose] public section
namespace Independent.Case210
open Finset FugledeCyclic Sizes
open scoped Matrix
variable {N p q r t : ℕ} [NeZero N] {A B : Finset (ZMod N)}

/-- Combine the exceptional-rectangle argument with any proof of high digit balance. -/
theorem tiles_of_high (g : Multi p q r t) (hp : 2 < p)
    (hpt : p*t < r) (hbig : p^2*q < r^2)
    (he : N = (p*q*r)^2) (hs : IsSpectralPair N A B) (hk : A.card = p*q*r*t)
    (hh : ∀ {X Y : Finset (ZMod N)}, IsSpectralPair N X Y → X.card = p*q*t*r →
      Low r X → High r Y) : Tiles N A ∧ Tiles N B := by
  have : NeZero r := ⟨g.hr.ne_zero⟩
  have : NeZero ((p*q)^2) := ⟨pow_ne_zero _ (Nat.mul_pos g.hp.pos g.hq.pos).ne'⟩
  rw [mul_right_comm (p*q) r t] at hk
  rw [mul_pow (p*q)] at he
  have u := g.params (rfl : (p*q)^2 = (p*q)^2)
  have ht : Common ((p*q)^2) (p*q*t) := common_pair_square g.hp g.hq g.hpq rfl
  have aux {X Y : Finset (ZMod N)} (hs : IsSpectralPair N X Y) (hk : X.card = p*q*t*r)
      (ha : Low r X) : Tiles N X ∧ Tiles N Y := by
    have hb := hh hs hk ha
    exact Sizes.mixed_of_match u ht he hs hk ha hb
      (match_of_low_high g hp rfl he hs hk ha hb hpt hbig)
  rcases low_double g rfl he hs hk (small_coeff g hpt) with ha|hb
  · exact aux hs hk ha
  · exact (aux hs.symm (hs.2.1.symm.trans hk) hb).symm

/-- There is no 210-point spectral pair in the cyclic group of order 11025. -/
theorem no_210 {X Y : Finset (ZMod 11025)} (hs : IsSpectralPair 11025 X Y) :
    X.card ≠ 210 := by
  intro hk
  have g : Multi 3 5 7 2 := ⟨⟨by decide,by decide,by decide,by decide,by decide,by decide⟩,
    by decide,by decide⟩
  obtain ⟨T,hT⟩ := (tiles_of_high g (by decide) (by decide) (by decide) rfl hs hk
    (fun h k => high_210 h k)).1
  have hd : X.card ∣ 11025 := ⟨_,hT.card.symm⟩
  rw [hk] at hd
  exact absurd hd (by decide)

theorem all_11025 {X Y : Finset (ZMod 11025)} (hs : IsSpectralPair 11025 X Y) :
    Tiles 11025 X := by
  by_contra hn
  obtain ⟨_,t,ht,_,hlt,_,hk⟩ := remaining_narrow (p := 3) (q := 5) (r := 7)
    (by decide) (by decide) (by decide) (by decide) (by decide) rfl hs hn
  exact no_210 hs (by omega)

/-- The new range uses the square of the smallest prime as a threshold. -/
theorem all_of_square_lt (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p < q) (hqr : q < r) (he : N = (p*q*r)^2) (hpr : p^2 < r)
    (hs : IsSpectralPair N A B) : Tiles N A := by
  by_contra hn
  obtain ⟨hp2,t,ht,_,hlt,hc,hk⟩ := remaining_narrow hp hq hr hpq hqr he hs hn
  have hsmall := (Nat.le_mul_of_pos_left r (by omega : 0 < t)).trans_lt hlt
  have g : Multi p q r t := ⟨⟨hp,hq,hr,hpq,hqr,hsmall⟩,by omega,hc⟩
  have ht' : t < p := Nat.lt_of_mul_lt_mul_right
    ((Nat.mul_lt_mul_of_pos_left hqr g.ht).trans hlt)
  have hpt := (Nat.mul_lt_mul_of_pos_left ht' hp.pos).trans (by rwa [← pow_two] : p*p < r)
  have hbig : p^2*q < r^2 := by rw [pow_two r]; exact Nat.mul_lt_mul_of_lt_of_lt hpr hqr
  apply hn
  apply (tiles_of_high g hp2 hpt hbig he hs hk ?_).1
  intro X Y h k a
  have : NeZero r := ⟨hr.ne_zero⟩
  have : NeZero ((p*q)^2) := ⟨pow_ne_zero _ (Nat.mul_pos hp.pos hq.pos).ne'⟩
  rw [mul_pow (p*q)] at he
  exact high_single (g.params rfl) he h k a hq
    ((mul_pow p q 2).trans (mul_comm ..))
    (((Nat.coprime_primes hq hp).mpr hpq.ne').pow_right _) hqr.ne
    (g.unsat (mul_comm p q) hq hp hpq.ne' hqr) hpr

/-- Every nonempty spectral set in Z/(3qr)² tiles, for arbitrary primes 3 < q < r. -/
theorem all_three (hq : q.Prime) (hr : r.Prime) (h3q : 3 < q) (hqr : q < r)
    (he : N = (3*q*r)^2) (hs : IsSpectralPair N A B) : Tiles N A := by
  by_cases h : 3^2 < r
  · exact all_of_square_lt (by decide) hq hr h3q hqr he h hs
  have h4 : q ≠ 4 := fun e => absurd (e ▸ hq : Nat.Prime 4) (by decide)
  have h6 : q ≠ 6 := fun e => absurd (e ▸ hq : Nat.Prime 6) (by decide)
  have h6' : r ≠ 6 := fun e => absurd (e ▸ hr : Nat.Prime 6) (by decide)
  have h8 : r ≠ 8 := fun e => absurd (e ▸ hr : Nat.Prime 8) (by decide)
  have h9 : r ≠ 9 := fun e => absurd (e ▸ hr : Nat.Prime 9) (by decide)
  have hq' : q = 5 := by omega
  have hr' : r = 7 := by omega
  subst q r N
  exact all_11025 hs

theorem three_unitary (hq : q.Prime) (hr : r.Prime) (h3q : 3 < q) (hqr : q < r)
    (he : N = (3*q*r)^2)
    (X Y : Finset (ZMod N)) (ha : X.Nonempty) (hb : X.card = Y.card)
    (hu : let U : Matrix X Y ℂ := Matrix.of fun x y =>
        Complex.exp (2 * Real.pi * Complex.I *
          ((x.val.val : ℂ) * (y.val.val : ℂ)) / (N : ℂ)) / (Real.sqrt (X.card : ℝ) : ℂ)
      Uᴴ * U = 1) :
    ∃ T : Finset (ZMod N), Function.Bijective (fun z : X × T => z.1.val + z.2.val) := by
  obtain ⟨T,hT⟩ := all_three hq hr h3q hqr he (normalized_pair ha hb hu)
  exact ⟨T,hT.bijective⟩

theorem no_210_unitary (X Y : Finset (ZMod 11025)) (ha : X.card = 210) (hb : Y.card = 210) :
    ¬(let U : Matrix X Y ℂ := Matrix.of fun x y =>
        Complex.exp (2 * Real.pi * Complex.I *
          ((x.val.val : ℂ) * (y.val.val : ℂ)) / (11025 : ℂ)) / (Real.sqrt (210 : ℝ) : ℂ)
      Uᴴ * U = 1) := by
  intro hu
  apply no_210 (X := X) (Y := Y) _ ha
  apply normalized_pair (card_pos.mp (by omega)) (ha.trans hb.symm)
  simpa only [normalized,ha,Nat.cast_ofNat] using hu

end Independent.Case210
