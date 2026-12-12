module
public import Fuglede.MultiResidual
public import Fuglede.CofCommon

/-! Size-dependent projection before adjoining a prime power. -/
@[expose] public section
namespace Cofactor.Shared
open Independent FugledeCyclic Finset

variable {N H K L a m p q r : ℕ} [NeZero N] [NeZero H]

/-- Projecting away an odd component coprime to the cardinality may leave
a smaller ambient order d. Only the ratio d/m matters in the next transfer. -/
def ReductionBound (H K : ℕ) : Prop :=
  ∀ m : ℕ, 0 < m → ∃ d u : ℕ, ∃ _hd : NeZero d,
    H = d*u ∧ d.Coprime u ∧ ¬2 ∣ u ∧ u.Coprime m ∧ d ≤ K*m ∧ Common d m

theorem common_zero : Common N 0 := by
  intro B
  exact ⟨∅,fun A hk hs => False.elim ((card_pos.mpr hs.1).ne' hk)⟩

omit [NeZero H] in
theorem ReductionBound.common (g : ReductionBound N K) (m : ℕ) : Common N m := by
  by_cases h : m = 0
  · subst m; exact common_zero
  obtain ⟨d,u,hd,he,hdu,ho,hu,_,ht⟩ := g m (Nat.pos_of_ne_zero h)
  exact common_from_projection (he.trans (mul_comm ..)) hdu.symm
    (fun A B hk hs => project_odd he hdu ho (by rw [hk]; exact hu) hs) ht

/-- A coarse bound that does not require any proper subgroup input. -/
theorem untrimmed (ht : ∀ m, Common H m) : ReductionBound H H := by
  intro m hm
  exact ⟨H,1,inferInstance,by simp,by simp,by decide,by simp,Nat.le_mul_of_pos_right _ hm,ht m⟩

omit [NeZero N] [NeZero H] in
/-- Dropping an odd factor that is missing from the given size. -/
theorem drop_odd {s C : ℕ} (hb : ReductionBound H C) (he : N = H*s)
    (hc : H.Coprime s) (ho : ¬2 ∣ s) (hs : s.Coprime m)
    (hl : C ≤ K) (hm : 0 < m) :
    ∃ d u : ℕ, ∃ _hd : NeZero d,
      N = d*u ∧ d.Coprime u ∧ ¬2 ∣ u ∧ u.Coprime m ∧ d ≤ K*m ∧ Common d m := by
  obtain ⟨d,u,hd,hdu,hc',ho',hu,hb',ht⟩ := hb m hm
  have hds := hc.of_dvd_left (show d ∣ H from ⟨u,hdu⟩)
  exact ⟨d,u*s,hd,by rw [he,hdu,mul_assoc],hc'.mul_right hds,
    fun h => (Nat.prime_two.dvd_mul.mp h).elim ho' ho,hu.mul_left hs,
    hb'.trans (Nat.mul_le_mul_right _ hl),ht⟩

omit [NeZero N] [NeZero H] in
theorem ReductionBound.grow (g : ReductionBound H K)
    (hL : L.Prime) (h2 : 2 < L) (hc : L.Coprime H)
    (hbig : K < L) (ha : 0 < a) (he : N = H*L^a) :
    ReductionBound N (K*L^(a-1)) := by
  intro m hm
  by_cases hl : L ∣ m
  case neg =>
    have ho := (Nat.coprime_primes Nat.prime_two hL).mpr h2.ne
    exact drop_odd g he (hc.symm.pow_right _) (Nat.prime_two.coprime_iff_not_dvd.mp
      (ho.pow_right _)) ((hL.coprime_iff_not_dvd.mpr hl).pow_left _)
      (Nat.le_mul_of_pos_right _ (pow_pos hL.pos _)) hm
  let b := padicValNat L m
  let c := m.divMaxPow L
  have hk : L^b*c = m := Nat.pow_padicValNat_mul_divMaxPow ..
  have hcp : 0 < c := Nat.pos_of_mul_pos_left (hk.symm ▸ hm : 0 < L^b*c)
  have hLc : L.Coprime c := hL.coprime_iff_not_dvd.mpr (Nat.not_dvd_divMaxPow hL.one_lt hm.ne')
  have hbl : 1 ≤ b := by
    by_contra! hn
    rw [Nat.eq_zero_of_le_zero (by omega : b ≤ 0),pow_zero,one_mul] at hk
    exact hL.coprime_iff_not_dvd.mp hLc (hk.symm ▸ hl)
  obtain ⟨d,u,hd,hdu,hdu',ho,hu,hb,ht⟩ := g c hcp
  have hLd := hc.of_dvd_right (show d ∣ H from ⟨u,hdu⟩)
  have hLu := hc.of_dvd_right (show u ∣ H by rw [hdu]; exact dvd_mul_left ..)
  have hbound := hb.trans_lt (Nat.mul_lt_mul_of_pos_right hbig hcp)
  have hnew : d*L^a ≤ K*L^(a-1)*m := by
    have hlb : L ≤ L^b := by simpa only [pow_one] using Nat.pow_le_pow_right hL.pos hbl
    calc
      d*L^a ≤ (K*c)*L^a := Nat.mul_le_mul_right _ hb
      _ = K*L^(a-1)*(L*c) := by
        rw [show L^a = L^(a-1)*L by rw [← pow_succ,Nat.sub_add_cancel ha]]
        ac_rfl
      _ ≤ K*L^(a-1)*m := Nat.mul_le_mul_left _ ((Nat.mul_le_mul_right c hlb).trans_eq hk)
  have : NeZero (d*L^a) := ⟨(Nat.mul_pos (NeZero.pos d) (pow_pos hL.pos a)).ne'⟩
  refine ⟨d*L^a,u,inferInstance,by rw [he,hdu]; ac_rfl,hdu'.mul_left (hLu.pow_left _),ho,?_,hnew,?_⟩
  · rw [← hk]; exact (hLu.symm.pow_right b).mul_right hu
  · rw [← hk]; exact lift_common hL h2 rfl hLd hLc hbound ht

theorem common_large_power (ht : ∀ m, Common H m) (hL : L.Prime) (h2 : 2 < L)
    (hbig : H < L) (ha : 0 < a) (he : N = H*L^a) (m : ℕ) : Common N m := by
  have hc := hL.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (NeZero.pos H) hbig)
  exact ((untrimmed ht).grow hL h2 hc hbig ha he).common m

end Cofactor.Shared
