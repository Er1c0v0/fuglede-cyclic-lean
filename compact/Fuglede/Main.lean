module
public import Fuglede.Classify

/-! Spectral sets in the cyclic group of order (p q r)².
The complement is chosen after the spectrum and before the row set.
The transfer results at the end are stated separately from the square-order theorem. -/

@[expose] public section
namespace Fuglede
open Finset Independent FugledeCyclic
open scoped Matrix

variable {N p q r h a b c n : ℕ} [NeZero N] {A B : Finset (ZMod N)}

/-- No restriction on the size, including no divisibility assumption. -/
theorem common (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p < q) (hqr : q < r) (he : N = (p*q*r)^2) (m : ℕ) :
    Independent.Common N m :=
  Short.classify hp hq hr hpq hqr he m

/-- A single translation set for all sets with the prescribed spectrum. -/
theorem common_complement (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p < q) (hqr : q < r) (he : N = (p*q*r)^2) (B : Finset (ZMod N)) :
    ∃ T : Finset (ZMod N), ∀ A : Finset (ZMod N), IsSpectralPair N A B → TilesWith N A T := by
  obtain ⟨T,hT⟩ := common hp hq hr hpq hqr he B.card B
  exact ⟨T,fun A hs => hT A hs.2.1 hs⟩

/-- Common complement with the raw normalized complex Fourier matrix. -/
theorem common_unitary (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p < q) (hqr : q < r) (he : N = (p*q*r)^2) (B : Finset (ZMod N)) :
    ∃ T : Finset (ZMod N), ∀ A : Finset (ZMod N), A.Nonempty → A.card = B.card →
      (let U : Matrix A B ℂ := Matrix.of fun x y =>
        Complex.exp (2 * Real.pi * Complex.I *
          ((x.val.val : ℂ) * (y.val.val : ℂ)) / (N : ℂ)) / (Real.sqrt (A.card : ℝ) : ℂ)
       Uᴴ * U = 1) →
      Function.Bijective (fun z : A × T => z.1.val + z.2.val) := by
  obtain ⟨T,hT⟩ := common_complement hp hq hr hpq hqr he B
  exact ⟨T,fun A ha hb hu => (hT A (normalized_pair ha hb hu)).bijective⟩

/-- The equivalent unnormalized column orthogonality formulation. -/
theorem common_fourier (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p < q) (hqr : q < r) (he : N = (p*q*r)^2) (B : Finset (ZMod N)) :
    ∃ T : Finset (ZMod N), ∀ A : Finset (ZMod N), A.Nonempty → A.card = B.card →
      (∀ u ∈ B, ∀ v ∈ B, u ≠ v →
        ∑ x ∈ A, Complex.exp (2 * Real.pi * Complex.I *
          ((x * (u-v)).val : ℂ) / (N : ℂ)) = 0) →
      Function.Bijective (fun z : A × T => z.1.val + z.2.val) := by
  obtain ⟨T,hT⟩ := common_complement hp hq hr hpq hqr he B
  exact ⟨T,fun A ha hb hf => (hT A ⟨ha,hb,hf⟩).bijective⟩

theorem pair_tiles (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p < q) (hqr : q < r) (he : N = (p*q*r)^2)
    (hs : IsSpectralPair N A B) : Tiles N A ∧ Tiles N B :=
  ⟨(common hp hq hr hpq hqr he A.card).tiles rfl hs,
    (common hp hq hr hpq hqr he B.card).tiles rfl hs.symm⟩

theorem spectral_tiles (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p < q) (hqr : q < r) (he : N = (p*q*r)^2)
    (hs : IsSpectral N A) : Tiles N A := by
  obtain ⟨B,hB⟩ := hs
  exact (pair_tiles hp hq hr hpq hqr he hB).1

theorem spectral_bijective (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p < q) (hqr : q < r) (he : N = (p*q*r)^2)
    (hs : IsSpectral N A) :
    ∃ T : Finset (ZMod N), Function.Bijective (fun z : A × T => z.1.val + z.2.val) := by
  obtain ⟨T,hT⟩ := spectral_tiles hp hq hr hpq hqr he hs
  exact ⟨T,hT.bijective⟩

theorem spectral_divides (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p < q) (hqr : q < r) (he : N = (p*q*r)^2)
    (hs : IsSpectral N A) : A.card ∣ N := by
  obtain ⟨T,hT⟩ := spectral_tiles hp hq hr hpq hqr he hs
  exact ⟨T.card,hT.card.symm⟩

/-- Fourier matrix input and unique additive representation, without custom predicates. -/
theorem unitary_tiles (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p < q) (hqr : q < r) (he : N = (p*q*r)^2)
    (A B : Finset (ZMod N)) (ha : A.Nonempty) (hb : A.card = B.card)
    (hu : let U : Matrix A B ℂ := Matrix.of fun x y =>
        Complex.exp (2 * Real.pi * Complex.I *
          ((x.val.val : ℂ) * (y.val.val : ℂ)) / (N : ℂ)) / (Real.sqrt (A.card : ℝ) : ℂ)
      Uᴴ * U = 1) :
    ∃ T : Finset (ZMod N), Function.Bijective (fun z : A × T => z.1.val + z.2.val) := by
  obtain ⟨T,hT⟩ := common_unitary hp hq hr hpq hqr he B
  exact ⟨T,hT A ha hb hu⟩

/-- Transfer a common complement while retaining one prime digit. -/
theorem transfer [NeZero h] [NeZero (h*r)]
    (hr : r.Prime) (hr2 : 2 < r) (hn : 0 < n) (hc : 0 < c)
    (he : N = h*r^n) (hh : r.Coprime h)
    (htest : ∀ u : ℕ, 0 < u → u ≤ c → r ∣ u → c.Coprime u)
    (small : Independent.Common (h*r) (c*r)) : Independent.Common N (c*r) := by
  have : NeZero r := ⟨hr.ne_zero⟩
  have hrc : r.Coprime c := by
    apply hr.coprime_iff_not_dvd.mpr
    intro hd
    exact hr.coprime_iff_not_dvd.mp
      (htest r hr.pos (Nat.le_of_dvd hc hd) dvd_rfl).symm hd
  exact Cofactor.Cubic.transfer_test hr hr2 (fun h0 h1 hd => htest _ h0 h1 hd)
    he hh hn hrc small

/-- Arbitrary powers on the two larger coordinates, with fixed cardinality p q r. -/
theorem powers_unitary (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p < q) (hqr : q < r) (ha : p^a < p*q) (hn : 0 < n)
    (he : N = p^a*q^b*r^n) (B : Finset (ZMod N)) :
    ∃ T : Finset (ZMod N), ∀ A : Finset (ZMod N), A.card = p*q*r → B.card = p*q*r →
      (let U : Matrix A B ℂ := Matrix.of fun x y =>
        Complex.exp (2 * Real.pi * Complex.I *
          ((x.val.val : ℂ) * (y.val.val : ℂ)) / (N : ℂ)) / (Real.sqrt (A.card : ℝ) : ℂ)
       Uᴴ * U = 1) →
      Function.Bijective (fun z : A × T => z.1.val + z.2.val) := by
  obtain ⟨T,hT⟩ := Cofactor.Cubic.flexible_common hp hq hr hpq hqr ha hn he B
  refine ⟨T,fun A hA hB hu => ?_⟩
  have hnA : A.Nonempty :=
    card_pos.mp (hA.symm ▸ Nat.mul_pos (Nat.mul_pos hp.pos hq.pos) hr.pos)
  exact (hT A hA (normalized_pair hnA (hA.trans hB.symm) hu)).bijective

end Fuglede
