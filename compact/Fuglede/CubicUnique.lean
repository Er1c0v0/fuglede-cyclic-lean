module
public import Fuglede.CubicCut

@[expose] public section
namespace Cofactor.Cubic
open Independent FugledeCyclic Finset
variable {N h p q c r n i j k l : ℕ} [NeZero N] [NeZero h] [NeZero r]
variable {A B : Finset (ZMod N)}

/-- In a child of positive size at most c, a multiple of r is coprime to c. -/
def SmallTest (c r : ℕ) : Prop := ∀ {u : ℕ}, 0 < u → u ≤ c → r ∣ u → c.Coprime u

omit [NeZero h] [NeZero N] [NeZero r] in
theorem SmallTest.lt (h : c < r) : SmallTest c r :=
  fun hu hs hd => ((Nat.not_dvd_of_pos_of_lt hu (hs.trans_lt h)) hd).elim

omit [NeZero h] [NeZero N] [NeZero r] in
theorem small_coprime {u : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p < q) (hqr : q < r) (h0 : 0 < u) (hu : u ≤ p*q) (hd : r ∣ u) :
    (p*q).Coprime u := by
  obtain ⟨k,rfl⟩ := hd
  have hk := Nat.pos_of_mul_pos_left h0
  have hkp : k < p := by
    by_contra! h
    exact ((Nat.mul_lt_mul_of_pos_left hqr hp.pos).trans_le
      ((Nat.mul_le_mul_right _ h).trans_eq (mul_comm _ _))).not_ge hu
  have h1 := hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hk hkp)
  have h2 := hq.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hk (hkp.trans hpq))
  exact (((Nat.coprime_primes hp hr).mpr (hpq.trans hqr).ne).mul_right h1).mul_left
    (((Nat.coprime_primes hq hr).mpr hqr.ne).mul_right h2)

omit [NeZero h] in
theorem prefix_dvd_of_children (_hr : r.Prime) (he : N = h*r^n) (hj : j ≤ n)
    (hk : k ≤ j) (hd : ∀ b, r ∣ (fiber B (r^j) b).card) :
    ∀ b, r ∣ (fiber B (r^k) b).card := by
  induction hk using Nat.decreasingInduction with
  | self => exact hd
  | of_succ k hk ih =>
    intro b
    have hdiv : r^k*r ∣ N := by rw [←pow_succ]; exact pow_dvd he (by omega)
    rw [← fiber_counts hdiv]
    exact dvd_sum fun _ _ => ih _

theorem Link.packed (hr : r.Prime) (hr2 : 2 < r) (g : SmallTest c r) (he : N = h*r^n) (hc : r.Coprime h)
    (hij : i+j+1=n) (hs : IsSpectralPair N A B) (hk : A.card = c*r)
    (hl : Link h r i j A B) (hd : ∀ a, r ∣ (fiber A (r^(i+1)) a).card) :
    Fixed (r^j) B := by
  obtain ⟨a,ha⟩ := (hl.flip hr he hc hij hs).full hr he hc (by omega) hs.symm
  obtain ⟨b,hb⟩ := hl.full hr he hc hij hs
  let f := fun t : ZMod r => (fiber A (r^(i+1)) (child (r^i) a t)).card
  have hi : r^i*r ∣ N := by rw [←pow_succ]; exact pow_dvd he (by omega)
  have hj : r^j*r ∣ N := by rw [←pow_succ]; exact pow_dvd he (by omega)
  obtain ⟨t,_,ht⟩ := exists_min_image univ f univ_nonempty
  have hu : f t ≤ c := by
    have hv := sum_le_sum (s := univ) (fun z hz => ht z hz)
    have hsum : ∑ z, f z = (fiber A (r^i) a).card := fiber_counts hi a
    rw [hsum,sum_const,card_univ,ZMod.card,smul_eq_mul,mul_comm] at hv
    exact Nat.le_of_mul_le_mul_right
      (hv.trans ((card_le_card (filter_subset ..)).trans_eq hk)) hr.pos
  have cop := g (ha t) hu (hd _)
  have hb' (z : ZMod r) : c ≤ (fiber B (r^(j+1)) (child (r^j) b z)).card := by
    apply Nat.le_of_dvd (hb z)
    exact cop.dvd_of_dvd_mul_left (child_cut hr hr2 he hc hij hs hk _ _)
  have sum := sum_le_sum (s := univ) (fun z _ => hb' z)
  rw [fiber_counts hj,sum_const,card_univ,ZMod.card,smul_eq_mul,mul_comm r,← hk,hs.2.1] at sum
  exact ⟨b,eq_of_subset_of_card_le (filter_subset ..) sum⟩

omit [NeZero N] [NeZero h] [NeZero r] in
theorem Link.not_fixed (hl : Link h r i j A B) (hi : i < k) : ¬ Fixed (r^k) A := by
  obtain ⟨x,hx,y,hy,_,hxy,_⟩ := hl
  rintro ⟨a,ha⟩
  have hv := filter_eq_self.mp ha
  exact hxy (subred (pow_dvd_pow _ hi) ((hv x hx).trans (hv y hy).symm))

theorem Link.no_later (hr : r.Prime) (hr2 : 2 < r) (g : SmallTest c r) (he : N = h*r^n) (hc : r.Coprime h)
    (hij : i+j+1=n) (hkl : k+l+1=n) (hs : IsSpectralPair N A B) (hk : A.card = c*r)
    (hi : Link h r i j A B) (hlt : i < k) (hk' : Link h r k l A B) : False := by
  by_cases hd : ∀ a, r ∣ (fiber A (r^(i+1)) a).card
  · exact (hk'.flip hr he hc hkl hs).not_fixed (show l < j by omega)
      (hi.packed hr hr2 g he hc hij hs hk hd)
  push Not at hd
  obtain ⟨a,ha⟩ := hd
  have hb (b) : r ∣ (fiber B (r^j) b).card := by
    have huv := parent_cut hr he hc (by omega) (show i+1+j=n by omega) hs a b
    apply (hr.coprime_iff_not_dvd.mpr ha).dvd_of_dvd_mul_left
    exact (hk.symm ▸ (dvd_mul_left r c) : r ∣ A.card).trans huv
  have hl := prefix_dvd_of_children hr he (by omega : j ≤ n) (by omega : l+1 ≤ j) hb
  exact hi.not_fixed hlt ((hk'.flip hr he hc hkl hs).packed hr hr2 g he hc (by omega)
    hs.symm (hs.2.1.symm.trans hk) hl)

theorem single_cut (hr : r.Prime) (hr2 : 2 < r) (g : SmallTest c r) (he : N = h*r^n) (hc : r.Coprime h)
    (hn : 0 < n) (hs : IsSpectralPair N A B) (hk : A.card = c*r) :
    ∃ i j, i+j+1=n ∧ ∀ k l, k+l+1=n → Link h r k l A B → k=i := by
  by_cases hw : ∃ i j, i+j+1=n ∧ Link h r i j A B
  · obtain ⟨i,j,hij,hi⟩ := hw
    refine ⟨i,j,hij,fun k l hkl hl => ?_⟩
    exact le_antisymm (le_of_not_gt (hi.no_later hr hr2 g he hc hij hkl hs hk
      · hl)) (le_of_not_gt (hl.no_later hr hr2 g he hc hkl hij hs hk · hi))
  exact ⟨0,n-1,by omega,fun k l hkl hl => (hw ⟨k,l,hkl,hl⟩).elim⟩

end Cofactor.Cubic
