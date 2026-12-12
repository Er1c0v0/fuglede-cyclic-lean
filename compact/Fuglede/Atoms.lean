module
public import Fuglede.Period

@[expose] public section
namespace Independent
open Finset FugledeCyclic Matrix
open scoped MatrixOrder ComplexOrder

variable {h p s : ℕ} [NeZero h]
variable {U V : Finset (ZMod h)}

def Whole (s : ℕ) (U : Finset (ZMod h)) : Prop :=
  ∀ x ∈ U, ∀ y : ZMod h, red s y = red s x → y ∈ U
theorem step_order (he : h = p*s) : addOrderOf (s : ZMod h) = p := by
  have hp := Nat.pos_of_mul_pos_right (he ▸ NeZero.pos h : 0 < p*s)
  have ho := order_div (show p ∣ h from ⟨s,he⟩)
  rwa [show h/p=s by rw [he,Nat.mul_div_cancel_left _ hp]] at ho

end Independent
