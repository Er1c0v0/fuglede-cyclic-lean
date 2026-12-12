import Fuglede.MultiResidual
import RefereeCheck

/-! An explicitly conditional audit of sufficiency. No cofactor result is assumed
outside a theorem argument. The reduction uses only M6c's remaining_size statement. -/

namespace FugledeReferee.Interface
open FugledeCyclic
open scoped Matrix

variable {N p q r : ℕ} [NeZero N]

def Exclusion (N p q r : ℕ) [NeZero N] : Prop :=
  2 < p → ∀ (t : ℕ), 1 < t → t.Coprime (p*q*r) →
    ∀ A B : Finset (ZMod N), IsSpectralPair N A B → A.card = p*q*r*t → False

def Forward (N : ℕ) [NeZero N] : Prop :=
  ∀ A B : Finset (ZMod N), A.Nonempty → A.card = B.card → (U A B)ᴴ * U A B = 1 →
    ∃ T : Finset (ZMod N), Function.Bijective (fun z : A × T => z.1.val + z.2.val)

theorem exact_reduction (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p < q) (hqr : q < r) (he : N = (p*q*r)^2) :
    Exclusion N p q r ↔ Forward N := by
  constructor
  · intro h A B ha hab hu
    have hs := (column_iff ha hab).mp hu
    change Paves A
    rw [paves_iff]
    by_contra hn
    obtain ⟨h2, t, ht, _, hc, hm⟩ :=
      Independent.remaining_size hp hq hr hpq hqr he hs hn
    exact h h2 t ht hc A B hs hm
  · intro h _ t ht hc A B hs hm
    obtain ⟨T,hT⟩ := paves_iff.mp (h A B hs.1 hs.2.1 ((column_iff hs.1 hs.2.1).mpr hs))
    have hd : A.card ∣ N := ⟨_, hT.card.symm⟩
    rw [hm,he,pow_two] at hd
    have hv : t ∣ p*q*r := Nat.dvd_of_mul_dvd_mul_left
      (Nat.mul_pos (Nat.mul_pos hp.pos hq.pos) hr.pos) hd
    exact ht.ne' ((Nat.gcd_eq_left hv).symm.trans hc.gcd_eq_one)

#check @exact_reduction
#print Exclusion
#print Forward
#print axioms exact_reduction
end FugledeReferee.Interface
