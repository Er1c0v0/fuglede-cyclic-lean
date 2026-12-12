module
public import Fuglede.MiddleCap

/-! Extremal active positions turn the one-sided bound into uniqueness.
The transfer at q only needs the group order p^a * r * q^b. -/
@[expose] public section
namespace Fuglede.Middle
open Finset Independent Cofactor.Cubic FugledeCyclic
variable {N h p q r a b : ℕ} [NeZero N] [NeZero h] [NeZero q]
variable {A B : Finset (ZMod N)}

theorem unique_place (g : Setup N h p q r a b) (hb : 0 < b)
    (hs : IsSpectralPair N A B) (hm : A.card = p*r*q) :
    ∃ i j, i+j+1=b ∧ ∀ k l, k+l+1=b → Link h q k l A B → k=i := by
  classical
  let W := (range b).filter (fun i => ∃ j, i+j+1=b ∧ Link h q i j A B)
  have mem {i j} (hij : i+j+1=b) (hi : Link h q i j A B) : i ∈ W :=
    mem_filter.mpr ⟨mem_range.mpr (by omega),j,hij,hi⟩
  by_cases hw : W.Nonempty
  case neg =>
    exact ⟨0,b-1,by omega,fun _ _ hkl hl => (hw ⟨_,mem hkl hl⟩).elim⟩
  let i := W.min' hw
  let k := W.max' hw
  obtain ⟨j,hij,hi⟩ := (mem_filter.mp (show i ∈ W from W.min'_mem hw)).2
  obtain ⟨l,hkl,hk⟩ := (mem_filter.mp (show k ∈ W from W.max'_mem hw)).2
  have bounds (s d) (hsd : s+d+1=b) (hlink : Link h q s d A B) :
      i ≤ s ∧ s ≤ k := ⟨W.min'_le _ (mem hsd hlink),W.le_max' _ (mem hsd hlink)⟩
  refine ⟨i,j,hij,?_⟩
  intro u v huv hu
  obtain ⟨hiu,huk⟩ := bounds u v huv hu
  by_contra hne
  have hlj : l < j := by omega
  by_cases ha : ∀ x, q ∣ (fiber A (q^(i+1)) x).card
  · exact first_forbidden g hs hm hij hkl hi hk ha bounds
  push Not at ha
  obtain ⟨x,hx⟩ := ha
  have hbj (y) : q ∣ (fiber B (q^j) y).card := by
    have hd := parent_cut g.hq g.he g.qh hb (show i+1+j=b by omega) hs x y
    exact (g.hq.coprime_iff_not_dvd.mpr hx).dvd_of_dvd_mul_left
      ((show q ∣ A.card by rw [hm]; exact dvd_mul_left ..).trans hd)
  have hbl := prefix_divides g.hq g.he (by omega : j ≤ b) hlj hbj
  apply first_forbidden g hs.symm (hs.2.1.symm.trans hm)
    (show l+k+1=b by omega) (show j+i+1=b by omega)
    (hk.flip g.hq g.he g.qh hkl hs) (hi.flip g.hq g.he g.qh hij hs) hbl
  intro s d hsd hl
  have hd := bounds d s (by omega) (hl.flip g.hq g.he g.qh hsd hs.symm)
  omega

/-- Common complements lift through the middle prime power. -/
theorem transfer_middle (g : Setup N h p q r a b) (hb : 0 < b)
    [NeZero (h*q)] (ht : Common (h*q) (p*r*q)) : Common N (p*r*q) := by
  have hqc := g.pq.symm.mul_right g.qr
  intro B
  by_cases h : ∃ A, A.card = p*r*q ∧ IsSpectralPair N A B
  case neg => exact ⟨∅,fun A hk hs => (h ⟨A,hk,hs⟩).elim⟩
  obtain ⟨X,hX,hsX⟩ := h
  obtain ⟨i,j,hij,hi⟩ := unique_place g hb hsX hX
  obtain ⟨hj,hj'⟩ := position g.hq g.he g.qh hqc hij hsX hX ht hi
  obtain ⟨T,hT⟩ := at_cut g.hq g.he g.qh hij ht B
  refine ⟨T,fun A hk hs => hT A hk hs ?_⟩
  obtain ⟨k,l,hkl,hl⟩ := unique_place g hb hs hk
  obtain ⟨hu,hv⟩ := position g.hq g.he g.qh hqc hkl hs hk ht hl
  have e : l = j := by
    rcases lt_trichotomy l j with h|h|h
    · exact (hv (prefix_dvd_of_children g.hq g.he (by omega : j ≤ b) h hj)).elim
    · exact h
    exact (hj' (prefix_dvd_of_children g.hq g.he (by omega : l ≤ b) h hu)).elim
  exact fun a b hab h => (hl a b hab h).trans (by omega)

end Fuglede.Middle
