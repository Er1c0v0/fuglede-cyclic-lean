module
public import Fuglede.Baseline

@[expose] public section
namespace Independent
open Finset FugledeCyclic
variable {p q r h d s : ℕ}
theorem fiber_le [NeZero h] (hs : 0 < s) (he : h = d*s)
    (T : Finset (ZMod h)) (z : ZMod s) :
    (T.filter (fun x => red s x = z)).card ≤ d := by
  let U := T.filter (fun x => red s x = z)
  let f : U → Fin d := fun x =>
    ⟨x.val.val / s, (Nat.div_lt_iff_lt_mul hs).mpr (he ▸ x.val.val_lt)⟩
  have hi : Function.Injective f := by
    intro x y hxy
    have h1 : x.val.val / s = y.val.val / s := congrArg Fin.val hxy
    have h2 : x.val.val % s = y.val.val % s :=
      (red_eq_iff ..).mp ((mem_filter.mp x.property).2.trans (mem_filter.mp y.property).2.symm)
    apply Subtype.ext
    apply ZMod.val_injective
    exact (Nat.mod_add_div _ s).symm.trans (by rw [h1,h2,Nat.mod_add_div])
  simpa only [Fintype.card_coe, Fintype.card_fin, U] using Fintype.card_le_of_injective f hi

theorem by_boxes {ι κ : Type} [DecidableEq κ] [Fintype κ]
    (S : Finset ι) (f : ι → κ) {b : ℕ} (hb : ∀ i, (S.filter (fun x => f x = i)).card ≤ b) :
    S.card ≤ Fintype.card κ * b := by
  rw [card_eq_sum_card_fiberwise (t := univ) (f := f) (by intro i _; simp)]
  simpa only [sum_const,card_univ,smul_eq_mul] using
    sum_le_sum (s := univ) (fun i _ => hb i)

end Independent
