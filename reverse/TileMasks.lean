import Fuglede.MultiResidual
import CanonicalMaskPolynomial

/-! Translate the actual sum-map definition of a cyclic tiling to the
Boolean group-algebra masks used by the T2 necessity theorem. -/
namespace Independent.Reverse
open Finset FugledeCyclic Polynomial
variable {N : ℕ} [NeZero N] {A D : Finset (ZMod N)}

noncomputable def indicator (A : Finset (ZMod N)) : AddMonoidAlgebra ℤ (ZMod N) :=
  .ofCoeff (Finsupp.equivFunOnFinite.symm (fun x => if x ∈ A then 1 else 0))

@[simp] theorem indicator_coeff (S : Finset (ZMod N)) (x : ZMod N) :
    (indicator S).coeff x = if x ∈ S then 1 else 0 := rfl

theorem indicator_boolean (S : Finset (ZMod N)) (x : ZMod N) :
    (indicator S).coeff x = 0 ∨ (indicator S).coeff x = 1 := by
  by_cases h : x ∈ S <;> simp [h]

theorem indicator_polynomial (S : Finset (ZMod N)) :
    CanonicalMaskPolynomial.maskPolynomial (indicator S) = mask S := by
  simp [CanonicalMaskPolynomial.maskPolynomial,mask,apply_ite,ite_mul]

theorem indicator_tiling (h : TilesWith N A D) :
    indicator A * indicator D = StripeCollapse.constantMask 1 := by
  ext z
  rw [AddMonoidAlgebra.coeff_mul_apply_left,Finsupp.sum_fintype _ _ (by simp)]
  obtain ⟨⟨x,y⟩,⟨hx,hy,e⟩,hu⟩ := h.2.2 z
  change x+y = z at e
  have he : -x+z = y := by rw [← e,neg_add_cancel_left]
  rw [sum_eq_single_of_mem x (mem_univ _)]
  · change _ = (1 : ℤ)
    simp [hx,he,hy]
  intro u _ hux
  rw [indicator_coeff,indicator_coeff]
  by_cases hm : u ∈ A
  case neg => simp [hm]
  have hn : -u+z ∉ D := fun h' => hux (congrArg Prod.fst
    (hu (u,-u+z) ⟨hm,h',add_neg_cancel_left _ _⟩))
  simp [hn]

end Independent.Reverse
