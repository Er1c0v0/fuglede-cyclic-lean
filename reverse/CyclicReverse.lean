import Fuglede.MultiResidual
import TileMasks
import TileSpectrum
import CyclicT2Completion

/-! Translation tilings in any finite cyclic group have an explicit
common spectrum. The only outside T2 result invoked here is the ported
Lean proof of Prajapati's CyclicT2Completion.actual_cyclic_tiling_T2. -/
namespace Independent.Reverse
open Finset FugledeCyclic
variable {N : ℕ} [NeZero N] {A D : Finset (ZMod N)}

theorem tiling_mixed (h : TilesWith N A D) : Mixed A := by
  have hh := (CyclicT2Completion.actual_cyclic_tiling_T2
    (indicator A) (indicator D) (indicator_boolean A) (indicator_boolean D) (indicator_tiling h)).1
  rw [indicator_polynomial] at hh
  exact hh

/-- The only inputs to the frequency set are the period and the complement.
We use the same spectrum for all actual tiles with this complement. -/
noncomputable def spectrumAtSize (D : Finset (ZMod N)) (m : ℕ) : Finset (ZMod N) :=
  (univ : Finset ((p : m.primeFactors) → ↥(choices D p.val))).image fun x =>
    ∑ p ∈ m.primeFactors, component N p
      (if hp : p ∈ m.primeFactors then (x ⟨p,hp⟩).val else 0)

noncomputable def commonFrequencies (D : Finset (ZMod N)) : Finset (ZMod N) :=
  spectrumAtSize D (N / D.card)

theorem explicit_pair (h : TilesWith N A D) : IsSpectralPair N A (commonFrequencies D) := by
  have hc : N / D.card = A.card := by
    exact Nat.div_eq_of_eq_mul_left (card_pos.mpr h.2.1) h.card.symm
  unfold commonFrequencies
  rw [hc]
  exact spectrum_of_mixed h (tiling_mixed h)

theorem cyclic_common (D : Finset (ZMod N)) : CommonSpectrum D :=
  ⟨commonFrequencies D,fun _ h => explicit_pair h⟩

theorem tile_to_spectral (h : Tiles N A) : IsSpectral N A := by
  obtain ⟨D,hD⟩ := h
  exact ⟨commonFrequencies D,explicit_pair hD⟩

theorem cyclic_orthogonal (A T : Finset (ZMod N))
    (h : Function.Bijective (fun z : A × T => z.1.val + z.2.val)) :
    ∃ B : Finset (ZMod N), A.Nonempty ∧ A.card = B.card ∧
      ∀ u ∈ B, ∀ v ∈ B, u ≠ v →
        ∑ x ∈ A, Complex.exp (2 * Real.pi * Complex.I *
          ((x * (u-v)).val : ℂ) / (N : ℂ)) = 0 := by
  obtain ⟨⟨x,y⟩,_⟩ := h.surjective 0
  have ht : TilesWith N A T := by
    refine ⟨⟨_,x.property⟩,⟨_,y.property⟩,?_⟩
    intro z
    obtain ⟨⟨a,b⟩,e⟩ := h.surjective z
    refine ⟨(a.val,b.val),⟨a.property,b.property,e⟩,?_⟩
    rintro ⟨c,d⟩ ⟨hc,hd,he⟩
    have heq : ((⟨c,hc⟩,⟨d,hd⟩) : A × T) = (a,b) := h.injective (he.trans e.symm)
    exact congrArg (fun v : A × T => (v.1.val,v.2.val)) heq
  exact ⟨commonFrequencies T,explicit_pair ht⟩

end Independent.Reverse
