module
public import Fuglede.Projection

@[expose] public section

namespace Independent
open Finset FugledeCyclic

variable {p q r N h n : ℕ} [NeZero N] [NeZero h] {A B : Finset (ZMod N)}

/-- A two-prime square cannot support this size. The proof uses Uyar transfer
with q as the prime to eliminate. Only p < q and p < r are needed. -/
theorem no_two_prime {X Y : Finset (ZMod h)}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p < q) (hpr : p < r) (hqr : q ≠ r)
    (he : h = (p*q)^2) (hk : X.card = p*q*r) (hs : IsSpectralPair h X Y) : False := by
  have : NeZero (p^2) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have hqp := (Nat.coprime_primes hq hp).mpr hpq.ne'
  have hqc := hqp.mul_right ((Nat.coprime_primes hq hr).mpr hqr)
  have hlt : p^2 < q*(p*r) := by
    rw [pow_two]
    exact (Nat.mul_lt_mul_of_pos_right hpq hp.pos).trans_le
      (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ hr.pos))
  have hk' : Y.card = q^1 * (p*r) := by rw [← hs.2.1,hk,pow_one]; ac_rfl
  rw [mul_pow] at he
  have hl := level_count_small hq he (hqp.pow_right 2) hqc hlt hk' hs
  obtain ⟨Y₀,ht⟩ := transfer hq (hp.two_le.trans_lt hpq) he (hqp.pow_right 2) hqc hlt hk' hl
  obtain ⟨x,hx⟩ := hs.1
  obtain ⟨X₀,_,hx₀,_⟩ := ht X hs x hx x hx (fun _ _ _ => rfl)
  have hle := card_le_univ X₀
  rw [hx₀,ZMod.card,pow_two] at hle
  exact (Nat.mul_lt_mul_of_pos_left hpr hp.pos).not_ge hle

/-- The cost of concentrating both sets into small fibers. No comparison of
r with pq occurs here. -/
theorem multiplicity_obstruction {a b : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hpq : p < q)
    (hpr : p < r) (hqr : q ≠ r)
    (hn : 0 < n) (he : N = (p*q)^2 * r^n)
    (hk : A.card = p*q*r) (hs : IsSpectralPair N A B)
    (ha : Mult ((p*q)^2) A a) (hb : Mult ((p*q)^2) B b) :
    (r-1)*r ≤ a*b*(p*q) := by
  have hpos := Nat.mul_pos hp.pos hq.pos
  have : NeZero ((p*q)^2) := ⟨pow_ne_zero _ hpos.ne'⟩
  have hc := ((Nat.coprime_primes hr hp).mpr hpr.ne').mul_right
    ((Nat.coprime_primes hr hq).mpr hqr.symm)
  by_contra! hlt
  have hg : a*b*(p*q)^2 < (r-1)*A.card := by
    rw [hk,pow_two, ← mul_assoc (a*b),mul_comm (p*q) r, ← mul_assoc (r-1)]
    exact Nat.mul_lt_mul_of_pos_right hlt hpos
  have hproj := project_of_gap hr he (hc.pow_right _) hn hs ha hb hg
  exact no_two_prime hp hq hr hpq hpr hqr rfl
    ((card_image_of_injOn hproj.1).trans hk) hproj.2.2

omit [NeZero h] in
theorem inj_of_empty (hr : r.Prime) (he : N = h * r^n)
    (hs : IsSpectralPair N A B) (hzero : pureZeroLevels N r n B = ∅) :
    Set.InjOn (red (N := N) h) ↑A := by
  intro x hx y hy hxy
  by_contra hne
  obtain ⟨i,hi,_⟩ := hs.sameFiber hr (he.trans (mul_comm ..)) hx hy hne ((red_eq_iff ..).mp hxy)
  simp [hzero] at hi

/-- If a prime power is completely missing on one side then the opposite
projection is injective. A large fiber is forced on the missing side. -/
theorem missing_forces_fiber (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p < q) (hpr : p < r) (hqr : q ≠ r)
    (hn : 0 < n) (he : N = (p*q)^2 * r^n)
    (hk : A.card = p*q*r) (hs : IsSpectralPair N A B)
    (hz : pureZeroLevels N r n B = ∅) :
    ∃ x : ZMod ((p*q)^2), (r-1)*r ≤ (B.filter (fun z => red ((p*q)^2) z = x)).card * (p*q) := by
  have : NeZero ((p*q)^2) := ⟨pow_ne_zero _ (Nat.mul_pos hp.pos hq.pos).ne'⟩
  let f := fun x => (B.filter (fun z => red ((p*q)^2) z = x)).card
  obtain ⟨x,_,hx⟩ := exists_max_image univ f univ_nonempty
  have hb : Mult ((p*q)^2) B (f x) := fun y => hx y (mem_univ _)
  refine ⟨x,?_⟩
  simpa only [one_mul,f] using multiplicity_obstruction hp hq hr hpq hpr hqr hn he hk hs
    (mult_one (inj_of_empty hr he hs hz)) hb

/-- In particular r has at least one pure zero on at least one side.
Here r is the largest of the three primes. -/
theorem third_prime_zero (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p < q) (hqr : q < r) (he : N = (p*q*r)^2)
    (hk : A.card = p*q*r) (hs : IsSpectralPair N A B) :
    (pureZeroLevels N r 2 A).Nonempty ∨ (pureZeroLevels N r 2 B).Nonempty := by
  rw [mul_pow (p*q)] at he
  by_contra! hmiss
  obtain ⟨ha,hb⟩ := hmiss
  have hi := mult_one (inj_of_empty hr he hs hb)
  have hj := mult_one (inj_of_empty hr he hs.symm ha)
  have ht := multiplicity_obstruction hp hq hr hpq (hpq.trans hqr) hqr.ne
    (by decide) he hk hs hi hj
  rw [one_mul,one_mul] at ht
  have hlo : p ≤ r - 1 := by omega
  exact ((Nat.mul_lt_mul_of_pos_left hqr hp.pos).trans_le
    (Nat.mul_le_mul_right r hlo)).not_ge ht

end Independent
