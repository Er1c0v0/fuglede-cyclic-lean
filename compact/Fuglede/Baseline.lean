module

public import FugledeCyclic.ProductComplement
public import FugledeCyclic.ProjectionSum
public import FugledeCyclic.PureTransfer
public import FugledeCyclic.TwoPrimeStructure

/-!
The dependency FugledeCyclic is Ali Uyar's Apache-2.0-licensed library at the
revision pinned in lakefile.toml. All results below are proved on top of it.
-/

@[expose] public section

namespace Independent
open Finset FugledeCyclic
variable {N h P a b c : ℕ} [NeZero N] [NeZero h]

/-- A single complement works for all sets with a given spectrum of size c. -/
def Common (N c : ℕ) [NeZero N] : Prop :=
  ∀ B : Finset (ZMod N), ∃ T : Finset (ZMod N), ∀ A : Finset (ZMod N),
    A.card = c → IsSpectralPair N A B → TilesWith N A T

theorem lift_common (hp : P.Prime) (hp2 : 2 < P)
    (he : N = h * P ^ a) (hm : P.Coprime h) (hc : P.Coprime c)
    (hlt : h < P*c) (ih : Common h c) : Common N (P ^ b * c) := by
  classical
  intro B
  by_cases hw : ∃ A, A.card = P ^ b * c ∧ IsSpectralPair N A B
  case neg => exact ⟨∅, fun A hA hAB => (hw ⟨A,hA,hAB⟩).elim⟩
  obtain ⟨A₁,ha₁,h₁⟩ := hw
  have hb := h₁.2.1.symm.trans ha₁
  have hv := level_count_small hp he hm hc hlt hb h₁
  obtain ⟨B₀,ht⟩ := transfer hp hp2 he hm hc hlt hb hv
  obtain ⟨T₀,hT⟩ := ih B₀
  let J := pureZeroLevels N P a B
  let T := univ.filter (fun x : ZMod N => x.val % P^a ∈ digitSet P a J ∧ red h x ∈ T₀)
  refine ⟨T, ?_⟩
  intro A hA hAB
  have hs : J ⊆ Icc 1 a := pureZeroLevels_subset ..
  have hd : h ∣ N := ⟨_,he⟩
  have hn : P^a ∣ N := by rw [he]; exact dvd_mul_left ..
  apply tilesWith_of_card_inj
  · obtain ⟨x,hx⟩ := hAB.1
    obtain ⟨A₀,h₀,hc₀,_⟩ := ht A hAB x hx x hx (fun _ _ _ => rfl)
    have hcard := (hT A₀ hc₀ h₀).card
    rw [hc₀] at hcard
    have hba : b ≤ a := by simpa [J,hv,Nat.card_Icc] using card_le_card hs
    have htcard : T.card = P^(a-b) * T₀.card := by
      unfold T
      rw [product_count (he.trans (mul_comm ..)) (hm.pow_left a) _
        (fun _ hz => (mem_digitSet.mp hz).1), digitSet_card hp.pos hs]
      rw [show J.card = b from hv]
    rw [htcard,hA,he]
    conv_rhs => rw [← hcard,← Nat.add_sub_of_le hba, pow_add]
    ac_rfl
  intro x hx y hy u hu v hv' hxy
  obtain ⟨hu',hu₀⟩ := (mem_filter.mp hu).2
  obtain ⟨hv'',hv₀⟩ := (mem_filter.mp hv').2
  obtain ⟨A₀,h₀,hc₀,hx₀,hy₀,hi⟩ :=
    ht A hAB x hx y hy (keep_collision hs hn hu' hv'' hxy)
  apply hi
  have hs₀ : red h x + red h u = red h y + red h v := by
    simpa only [red_eq hd,map_add] using congrArg (red h) hxy
  have hpairs : (red h x,red h u) = (red h y,red h v) :=
    ((hT A₀ hc₀ h₀).2.2 (red h y + red h v)).unique ⟨hx₀,hu₀,hs₀⟩ ⟨hy₀,hv₀,rfl⟩
  exact congrArg Prod.fst hpairs

end Independent
