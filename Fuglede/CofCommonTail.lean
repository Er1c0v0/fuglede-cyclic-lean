module
public import Fuglede.MultiResidual
public import Fuglede.CofCommonTower

/-! Each appended squarefree prime costs no increase in the reduction bound. -/
@[expose] public section
namespace Cofactor.Shared
open Independent FugledeCyclic Finset
open scoped Matrix
variable {N H K p q r L a s : ℕ} [NeZero N]

theorem ReductionBound.squarefree_tail (g : ReductionBound H K) (hs : Squarefree s)
    (hprime : ∀ l : ℕ, l.Prime → l ∣ s → 2 < l ∧ K < l ∧ l.Coprime H) :
    ReductionBound (H*s) K := by
  induction s using Nat.recOnMul generalizing H with
  | zero => simp at hs
  | one => rwa [mul_one]
  | prime l hl =>
    obtain ⟨h2,hb,hc⟩ := hprime l hl dvd_rfl
    have h := g.grow hl h2 hc hb (a := 1) (by decide) rfl
    simpa only [pow_one,Nat.sub_self,pow_zero,mul_one] using h
  | mul x y hx hy =>
    have hc := Nat.coprime_of_squarefree_mul hs
    obtain ⟨hsx,hsy⟩ := (Nat.squarefree_mul hc).mp hs
    have h1 := hx g hsx (fun l hl hd => hprime l hl (dvd_mul_of_dvd_left hd _))
    rw [← mul_assoc]
    apply hy h1 hsy
    intro l hl hd
    obtain ⟨h2,hb,hc'⟩ := hprime l hl (dvd_mul_of_dvd_right hd _)
    exact ⟨h2,hb,hc'.mul_right (hc.symm.of_dvd_left hd)⟩

/-- Arbitrarily many additional distinct primes, each larger than the same bound. -/
theorem tail_bound (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p < q) (hqr : q < r)
    (hs : Squarefree s) (hbig : ∀ l : ℕ, l.Prime → l ∣ s → weight p*q*r < l) :
    ReductionBound ((p*q*r)^2*s) (weight p*q*r) := by
  apply (three_prime_bound hp hq hr hpq hqr).squarefree_tail hs
  intro l hl hd
  have hlarge := hbig l hl hd
  have hlt := (Nat.mul_le_mul_right r (Nat.mul_le_mul_right q (weight_ge p))).trans_lt hlarge
  have h2 := (hp.two_le.trans ((Nat.le_mul_of_pos_right _ hq.pos).trans
      (Nat.le_mul_of_pos_right _ hr.pos))).trans_lt hlt
  have hc := hl.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt
    (Nat.mul_pos (Nat.mul_pos hp.pos hq.pos) hr.pos) hlt)
  exact ⟨h2,hlarge,hc.pow_right _⟩

theorem tail_common (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p < q) (hqr : q < r)
    (hs : Squarefree s) (hbig : ∀ l : ℕ, l.Prime → l ∣ s → weight p*q*r < l)
    (he : N = (p*q*r)^2*s) (m : ℕ) : Common N m :=
  (show ReductionBound N (weight p*q*r) by
    rw [he]; exact tail_bound hp hq hr hpq hqr hs hbig).common m

/-- After adjoining the squarefree part one may still append a fresh
prime power using the original bound, even when its prime is smaller. -/
theorem tail_power_common (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p < q) (hqr : q < r)
    (hs : Squarefree s) (hbig : ∀ l : ℕ, l.Prime → l ∣ s → weight p*q*r < l)
    (hL : L.Prime) (hLK : weight p*q*r < L) (hfresh : ¬L ∣ s)
    (ha : 0 < a) (he : N = (p*q*r)^2*s*L^a) (m : ℕ) : Common N m := by
  have hlt := (Nat.mul_le_mul_right r (Nat.mul_le_mul_right q (weight_ge p))).trans_lt hLK
  have h2 := (hp.two_le.trans ((Nat.le_mul_of_pos_right _ hq.pos).trans
      (Nat.le_mul_of_pos_right _ hr.pos))).trans_lt hlt
  have hc := hL.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt
    (Nat.mul_pos (Nat.mul_pos hp.pos hq.pos) hr.pos) hlt)
  exact ((tail_bound hp hq hr hpq hqr hs hbig).grow hL h2
    ((hc.pow_right _).mul_right (hL.coprime_iff_not_dvd.mpr hfresh)) hLK ha he).common m

theorem four_prime_fourier (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p < q) (hqr : q < r) (hL : L.Prime) (hbig : weight p*q*r < L)
    (ha : 0 < a) (he : N = (p*q*r)^2*L^a) (B : Finset (ZMod N)) :
    ∃ T : Finset (ZMod N), ∀ A : Finset (ZMod N), A.Nonempty → A.card = B.card →
      (∀ u ∈ B, ∀ v ∈ B, u ≠ v →
        ∑ x ∈ A, Complex.exp (2 * Real.pi * Complex.I *
          ((x * (u-v)).val : ℂ) / (N : ℂ)) = 0) →
      Function.Bijective (fun z : A × T => z.1.val + z.2.val) := by
  obtain ⟨T,hT⟩ := for_spectrum (four_prime_common hp hq hr hpq hqr hL hbig ha he) B
  exact ⟨T,fun A h₁ h₂ hf => (hT A ⟨h₁,h₂,hf⟩).bijective⟩

theorem tail_unitary (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p < q) (hqr : q < r)
    (hs : Squarefree s) (hbig : ∀ l : ℕ, l.Prime → l ∣ s → weight p*q*r < l)
    (he : N = (p*q*r)^2*s) (B : Finset (ZMod N)) :
    ∃ T : Finset (ZMod N), ∀ A : Finset (ZMod N), A.Nonempty → A.card = B.card →
      (let U : Matrix A B ℂ := Matrix.of fun x y =>
        Complex.exp (2 * Real.pi * Complex.I *
          ((x.val.val : ℂ) * (y.val.val : ℂ)) / (N : ℂ)) / (Real.sqrt (A.card : ℝ) : ℂ)
       Uᴴ * U = 1) →
      Function.Bijective (fun z : A × T => z.1.val + z.2.val) := by
  obtain ⟨T,hT⟩ := for_spectrum (tail_common hp hq hr hpq hqr hs hbig he) B
  exact ⟨T,fun A h₁ h₂ hu => (hT A (normalized_pair h₁ h₂ hu)).bijective⟩

end Cofactor.Shared
