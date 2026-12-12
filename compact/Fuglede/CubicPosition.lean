module
public import Fuglede.CubicLift

/-! The position at which prefix sizes first lose a factor r is determined
by the set alone. Thus the column-side encoding may be chosen before A. -/
@[expose] public section
namespace Cofactor.Cubic
open Independent FugledeCyclic Finset
variable {N M h r n i j k l c p q : ℕ} [NeZero N] [NeZero M] [NeZero h] [NeZero r]
variable {A B : Finset (ZMod N)}

def DivisibleCounts (r i : ℕ) (X : Finset (ZMod N)) : Prop :=
  ∀ a, r ∣ (fiber X (r^i) a).card

omit [NeZero N] [NeZero M] [NeZero h] [NeZero r] in
theorem filter_dvd {f : ZMod N → ZMod M} (hd : DivisibleCounts r (j+1) B)
    (hf : ∀ x y, red (r^(j+1)) x = red (r^(j+1)) y → red r (f x) = red r (f y))
    (z : ZMod M) :
    r ∣ (B.filter fun b => red r (f b) = red r z).card := by
  let S := B.filter fun b => red r (f b) = red r z
  change r ∣ S.card
  rw [card_eq_sum_card_fiberwise (t := S.image (red (r^(j+1)))) (f := red (r^(j+1)))
    (fun _ h => mem_image_of_mem _ h)]
  apply dvd_sum
  intro a ha
  obtain ⟨b,hb,rfl⟩ := mem_image.mp ha
  have eq : S.filter (fun x => red (r^(j+1)) x = red (r^(j+1)) b) = fiber B (r^(j+1)) b := by
    ext x
    simp only [S,fiber,mem_filter]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,
      fun h => ⟨⟨h.1,(hf _ _ h.2).trans (mem_filter.mp hb).2⟩,h.2⟩⟩
  rw [eq]; exact hd b

omit [NeZero N] [NeZero h] [NeZero r] in
theorem tile_low (hr : r.Prime) (hm : M = h*r) (hc : r.Coprime h)
    {X : Finset (ZMod M)} (ht : Tiles M X) (hk : X.card = c*r) :
    (fiber X r 0).card = c := by
  obtain ⟨T,hT⟩ := ht
  have he : M = h*r^1 := by rwa [pow_one]
  have hdiv : r^1 ∣ M := by rw [he]; exact dvd_mul_left ..
  have hu : 1 ∈ pureZeroLevels M r 1 X := by
    have hu : 1 ∈ pureZeroLevels M r 1 X ∪ pureZeroLevels M r 1 T := by
      rw [hT.cover hr hdiv]; exact mem_Icc.mpr ⟨le_rfl,le_rfl⟩
    refine (mem_union.mp hu).resolve_right ?_
    intro hh
    have hle := card_pos.mpr (show (pureZeroLevels M r 1 T).Nonempty from ⟨1,hh⟩)
    have hv := (dvd_pow_self r hle.ne').trans (pureZeroLevels_dvd hr hdiv T)
    have ht' : c*T.card = h := Nat.eq_of_mul_eq_mul_right hr.pos
      (by rw [mul_right_comm,← hk,hT.card,hm])
    exact hr.coprime_iff_not_dvd.mp hc (ht' ▸ dvd_mul_of_dvd_right hv c)
  have hv := balanced_card (j := 0) hr he hc hu 0
  rw [pow_zero,fiber_one,hk,pow_one,mul_comm c r] at hv
  exact (Nat.eq_of_mul_eq_mul_left hr.pos hv).symm

omit [NeZero M] in
theorem lost (hr : r.Prime) (he : N = h*r^n) (hc : r.Coprime h)
    (hrc : r.Coprime c) (hij : i+j+1=n) (hs : IsSpectralPair N A B)
    (hk : A.card = c*r) [NeZero (h*r)] (ht : Common (h*r) (c*r))
    (honly : ∀ k l, k+l+1=n → Link h r k l A B → k=i) :
    ¬ DivisibleCounts r (j+1) B := by
  obtain ⟨F,hF⟩ := encoder (N := N) (rfl : h*r = h*r) hc i
  obtain ⟨_,hi,hp⟩ := collapse hr he hc rfl hij hs honly hF 0
  have hcard := (card_image_of_injOn hi).trans (hs.2.1.symm.trans hk)
  have hz := tile_low hr rfl hc (ht.tiles hcard hp.symm) hcard
  intro hd
  apply hr.coprime_iff_not_dvd.mp hrc
  rw [← hz,fiber,filter_image,card_image_of_injOn (hi.mono (filter_subset ..))]
  apply filter_dvd hd
  intro x y hxy
  have hd' : r ∣ h*r := dvd_mul_left ..
  simp only [colCode,red_eq hd',map_add,map_nsmul,map_natCast,
    digit_eq hxy]
  simp [nsmul_eq_mul]

omit [NeZero M] in
theorem position (hr : r.Prime) (he : N = h*r^n) (hc : r.Coprime h)
    (hrc : r.Coprime c) (hij : i+j+1=n) (hs : IsSpectralPair N A B)
    (hk : A.card = c*r) [NeZero (h*r)] (ht : Common (h*r) (c*r))
    (honly : ∀ k l, k+l+1=n → Link h r k l A B → k=i) :
    DivisibleCounts r j B ∧ ¬ DivisibleCounts r (j+1) B := by
  refine ⟨?_,lost hr he hc hrc hij hs hk ht honly⟩
  have hl := lost hr he hc hrc (show j+i+1=n by omega) hs.symm (hs.2.1.symm.trans hk) ht
    (fun k l hkl h => by
      have hli := honly l k (by omega) (h.flip hr he hc hkl hs.symm)
      omega)
  unfold DivisibleCounts at hl
  push Not at hl
  obtain ⟨a,ha⟩ := hl
  intro b
  have hcut := parent_cut hr he hc (by omega) (show i+1+j=n by omega) hs a b
  exact (hr.coprime_iff_not_dvd.mpr ha).dvd_of_dvd_mul_left
    ((show r ∣ A.card by rw [hk]; exact dvd_mul_left ..).trans hcut)

omit [NeZero M] in
theorem transfer_test (hr : r.Prime) (hr2 : 2 < r) (g : SmallTest c r) (he : N = h*r^n) (hc : r.Coprime h)
    (hn : 0 < n) (hrc : r.Coprime c) [NeZero (h*r)] (ht : Common (h*r) (c*r)) : Common N (c*r) := by
  intro B
  by_cases h : ∃ A, A.card = c*r ∧ IsSpectralPair N A B
  case neg => exact ⟨∅,fun A hk hs => (h ⟨A,hk,hs⟩).elim⟩
  obtain ⟨X,hX,hsX⟩ := h
  obtain ⟨i,j,hij,hi⟩ := single_cut hr hr2 g he hc hn hsX hX
  obtain ⟨hj,hj'⟩ := position hr he hc hrc hij hsX hX ht hi
  obtain ⟨T,hT⟩ := at_cut hr he hc hij ht B
  refine ⟨T,fun A hk hs => hT A hk hs ?_⟩
  obtain ⟨k,l,hkl,hl⟩ := single_cut hr hr2 g he hc hn hs hk
  obtain ⟨hu,hv⟩ := position hr he hc hrc hkl hs hk ht hl
  have e : l = j := by
    rcases lt_trichotomy l j with h|h|h
    · exact (hv (prefix_dvd_of_children hr he (by omega : j ≤ n) h hj)).elim
    · exact h
    exact (hj' (prefix_dvd_of_children hr he (by omega : l ≤ n) h hu)).elim
  exact fun a b hab h => (hl a b hab h).trans (by omega)

omit [NeZero M] in
theorem transfer_small (hr : r.Prime) (hr2 : 2 < r) (hc0 : 0 < c) (hlt : c < r)
    (he : N = h*r^n) (hc : r.Coprime h) (hn : 0 < n)
    [NeZero (h*r)] (ht : Common (h*r) (c*r)) : Common N (c*r) :=
  transfer_test hr hr2 (SmallTest.lt hlt) he hc hn
    (hr.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hc0 hlt)) ht

omit [NeZero M] in
theorem transfer_common (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p < q) (hqr : q < r) (he : N = h*r^n) (hc : r.Coprime h)
    (hn : 0 < n) [NeZero (h*r)] (ht : Common (h*r) (p*q*r)) : Common N (p*q*r) := by
  have hrc := ((Nat.coprime_primes hr hp).mpr (hpq.trans hqr).ne').mul_right
    ((Nat.coprime_primes hr hq).mpr hqr.ne')
  exact transfer_test hr (hq.two_le.trans_lt hqr)
    (fun h0 hu hd => small_coprime hp hq hr hpq hqr h0 hu hd) he hc hn hrc ht

end Cofactor.Cubic
