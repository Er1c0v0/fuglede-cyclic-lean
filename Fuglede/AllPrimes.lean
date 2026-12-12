module
public import Fuglede.Binary
public import Fuglede.OddMatch

/-!
# A spectral pair of size p q r in the cyclic group of order (p q r)²

The only restrictions on the primes are primality and p < q < r.
The first proof below handles the three-odd-prime case with r < p q.
-/

@[expose] public section
namespace Independent
open Finset Matrix FugledeCyclic
open scoped Matrix
variable {N p q r : ℕ} [NeZero N] {A B : Finset (ZMod N)}

theorem odd_short (g : Gap3 p q r) (hp2 : 2 < p) (he : N = (p*q*r)^2)
    (hk : A.card = p*q*r) (hs : IsSpectralPair N A B) : Tiles N A ∧ Tiles N B := by
  have : NeZero r := ⟨g.hr.ne_zero⟩
  have : NeZero ((p*q)^2) := ⟨pow_ne_zero _ (Nat.mul_pos g.hp.pos g.hq.pos).ne'⟩
  have hd := largest_digit g.hp g.hq g.hr g.hpq g.hqr g.hrn he hs hk
  rw [mul_pow (p*q)] at he
  rcases hd with ⟨ha,hb⟩|⟨ha,hb⟩
  · exact mixed_of_match g rfl he hs hk ha hb (match_odd g hp2 rfl he hs hk ha hb)
  · have hk' := hs.2.1.symm.trans hk
    exact (mixed_of_match g rfl he hs.symm hk' hb ha
      (match_odd g hp2 rfl he hs.symm hk' hb ha)).symm

theorem three_prime_tiles (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p < q) (hqr : q < r) (he : N = (p*q*r)^2)
    (hk : A.card = p*q*r) (hs : IsSpectralPair N A B) : Tiles N A ∧ Tiles N B := by
  rcases hp.two_le.eq_or_lt with heq|hp2
  · subst p
    exact binary_tiles hq hr hpq hqr he hk hs
  rcases lt_trichotomy r (p*q) with hl|heq|hg
  · exact odd_short ⟨hp,hq,hr,hpq,hqr,hl⟩ hp2 he hk hs
  · have hd : p ∣ r := ⟨q,heq⟩
    exact ((hpq.trans hqr).ne ((Nat.prime_dvd_prime_iff_eq hp hr).mp hd)).elim
  · have hbig := big_prime_common hp hq hr hpq hqr hg he
    obtain ⟨T,hT⟩ := hbig B
    obtain ⟨S,hS⟩ := hbig A
    exact ⟨⟨T,hT A hk hs⟩,⟨S,hS B (hs.2.1.symm.trans hk) hs.symm⟩⟩

/-- The unnormalized Fourier sum version, with no auxiliary assumptions. -/
theorem three_prime_fourier (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p < q) (hqr : q < r) (he : N = (p*q*r)^2)
    (A B : Finset (ZMod N)) (ha : A.card = p*q*r) (hb : B.card = p*q*r)
    (hf : ∀ u ∈ B, ∀ v ∈ B, u ≠ v →
      ∑ x ∈ A, Complex.exp (2 * Real.pi * Complex.I *
        ((x * (u-v)).val : ℂ) / (N : ℂ)) = 0) :
    ∃ T : Finset (ZMod N), Function.Bijective (fun z : A × T => z.1.val + z.2.val) := by
  have hs : IsSpectralPair N A B :=
    ⟨card_pos.mp (ha.symm ▸ Nat.mul_pos (Nat.mul_pos hp.pos hq.pos) hr.pos),
      ha.trans hb.symm,hf⟩
  obtain ⟨T,hT⟩ := (three_prime_tiles hp hq hr hpq hqr he ha hs).1
  exact ⟨T,hT.bijective⟩

theorem character_formula (x y : ZMod N) :
    charPair N x y =
      Complex.exp (2 * Real.pi * Complex.I * ((x.val : ℂ) * (y.val : ℂ)) / (N : ℂ)) := by
  have hh := ZMod.toCircle_natCast (N := N) (x.val*y.val)
  rw [Nat.cast_mul,ZMod.natCast_zmod_val,ZMod.natCast_zmod_val,Nat.cast_mul] at hh
  rw [charPair_std,ZMod.stdAddChar_apply]
  exact hh

/-- The normalized complex Fourier matrix on the two subtype index sets. -/
noncomputable def normalized (A B : Finset (ZMod N)) : Matrix A B ℂ :=
  Matrix.of fun x y =>
    Complex.exp (2 * Real.pi * Complex.I *
      ((x.val.val : ℂ) * (y.val.val : ℂ)) / (N : ℂ)) / (Real.sqrt (A.card : ℝ) : ℂ)

theorem normalized_pair (ha : A.Nonempty) (he : A.card = B.card)
    (hu : (normalized A B)ᴴ * normalized A B = 1) : IsSpectralPair N A B := by
  let c := (Real.sqrt (A.card : ℝ) : ℂ)
  have hc : c ≠ 0 := by
    have hp : (0 : ℝ) < A.card := Nat.cast_pos.mpr (card_pos.mpr ha)
    exact Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hp).ne'
  have hmat : fourierMatrix A B = c • normalized A B := by
    ext i j
    simp only [fourierMatrix,Matrix.smul_apply,normalized,Matrix.of_apply,character_formula,
      smul_eq_mul]
    exact (mul_div_cancel₀ _ hc).symm
  refine ⟨ha,he,?_⟩
  intro u hu' v hv hne
  have hvu : (⟨v,hv⟩ : B) ≠ ⟨u,hu'⟩ := fun e => hne (congrArg Subtype.val e.symm)
  rw [← colGram A B ⟨v,hv⟩ ⟨u,hu'⟩,hmat,Matrix.conjTranspose_smul,Matrix.smul_mul,
    Matrix.mul_smul,hu,Matrix.smul_apply,Matrix.smul_apply,Matrix.one_apply,ite_eq_right hvu,
    smul_zero,smul_zero]

/-- The normalized input is spelled out. Orthonormal columns alone suffice
since the cardinalities agree. The conclusion is a bijection by addition. -/
theorem three_prime_unitary (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p < q) (hqr : q < r) (he : N = (p*q*r)^2)
    (A B : Finset (ZMod N)) (ha : A.card = p*q*r) (hb : B.card = p*q*r)
    (hu : let U : Matrix A B ℂ := Matrix.of fun x y =>
        Complex.exp (2 * Real.pi * Complex.I *
          ((x.val.val : ℂ) * (y.val.val : ℂ)) / (N : ℂ)) / (Real.sqrt (A.card : ℝ) : ℂ)
      Uᴴ * U = 1) :
    ∃ T : Finset (ZMod N), Function.Bijective (fun z : A × T => z.1.val + z.2.val) := by
  have hn : A.Nonempty := card_pos.mp
    (ha.symm ▸ Nat.mul_pos (Nat.mul_pos hp.pos hq.pos) hr.pos)
  have hs := normalized_pair hn (ha.trans hb.symm) hu
  obtain ⟨T,hT⟩ := (three_prime_tiles hp hq hr hpq hqr he ha hs).1
  exact ⟨T,hT.bijective⟩

theorem sample_3_5_7 {X Y : Finset (ZMod 11025)} (hk : X.card = 105)
    (hs : IsSpectralPair 11025 X Y) :
    ∃ T : Finset (ZMod 11025), Function.Bijective (fun z : X × T => z.1.val + z.2.val) := by
  obtain ⟨T,hT⟩ := (three_prime_tiles (p := 3) (q := 5) (r := 7)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hk hs).1
  exact ⟨T,hT.bijective⟩

end Independent
