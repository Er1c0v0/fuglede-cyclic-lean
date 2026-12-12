module
public import Fuglede.OddReduction

@[expose] public section
namespace Independent.OddReduction
open Finset FugledeCyclic

variable {M p r : ℕ} [NeZero M] [NeZero r] [NeZero p] {X Y : Finset (ZMod M)}

omit [NeZero r] [NeZero p] in
theorem red_zero {d k : ℕ} (hk : 0 < k) (he : M = k*d) (z : ZMod M) :
    red d z = 0 ↔ addOrderOf z ∣ k := by
  have hd : d ∣ M := by rw [he]; exact dvd_mul_left ..
  have h := (order_dvd_iff_modEq hk he (x := z) (y := 0))
  rwa [← red_eq_iff,sub_zero,red_eq hd,red_eq hd,map_zero,←red_eq hd,iff_comm] at h

omit [NeZero M] [NeZero p] in
theorem square_order (hp : p.Prime) {x y : ZMod (p^2)}
    (h1 : red p x = 0 ↔ red p y = 0) (h2 : x = 0 ↔ y = 0) :
    addOrderOf x = addOrderOf y := by
  have : NeZero (p^2) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have h (u : ZMod (p^2)) :
      addOrderOf u = if u = 0 then 1 else if red p u = 0 then p else p^2 := by
    by_cases hu : u = 0
    · subst u; simp
    simp only [ite_eq_right hu,red_zero hp.pos (pow_two p) u]
    obtain ⟨k,hk,ho⟩ := (Nat.dvd_prime_pow hp).mp (order_dvd_N u)
    have hn : k ≠ 0 := by
      rintro rfl
      rw [pow_zero] at ho
      exact hu (by simpa using (addOrderOf_dvd_iff_nsmul_eq_zero.mp (dvd_of_eq ho)))
    rw [ho]
    rcases (show k = 1 ∨ k = 2 by omega) with h|h
    · simp [h]
    · have hlt : p < p^2 := by simpa using Nat.pow_lt_pow_right hp.one_lt (show 1 < 2 by decide)
      rw [h,ite_eq_right (Nat.not_dvd_of_pos_of_lt hp.pos hlt)]
  simp only [h x,h y,h2,h1]

omit [NeZero r] [NeZero p] in
theorem red_sub_eq {d} (hd : d ∣ M) (x y : ZMod M) :
    red d (x-y) = 0 ↔ red d x = red d y := by rw [red_sub hd,sub_eq_zero]

omit [NeZero r] [NeZero p] in
theorem match_order (hp : p.Prime) (hr : r.Prime) (hc : p.Coprime r)
    (he : M = p^2*r^2) {x y z : ZMod M}
    (h1 : red p x = red p y ↔ red p z = 0)
    (h2 : red (p^2) x = red (p^2) y ↔ red (p^2) z = 0)
    (h3 : red r x = red r y ↔ red r z = 0)
    (h4 : red (r^2) x = red (r^2) y ↔ red (r^2) z = 0) :
    addOrderOf (x-y) = addOrderOf z := by
  have hd : p^2 ∣ M := ⟨_,he⟩
  have hd' : r^2 ∣ M := by rw [he]; exact dvd_mul_left ..
  have hp' := dvd_pow_self p (by decide : 2 ≠ 0)
  have hr' := dvd_pow_self r (by decide : 2 ≠ 0)
  have : NeZero (p^2) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have : NeZero (r^2) := ⟨pow_ne_zero _ hr.ne_zero⟩
  apply order_same he ((hc.pow_left 2).pow_right 2)
  · apply square_order hp
    · rwa [red_red hp',red_red hp',red_sub_eq (hp'.trans hd)]
    · rwa [red_sub_eq hd]
  · apply square_order hr
    · rwa [red_red hr',red_red hr',red_sub_eq (hr'.trans hd')]
    · rwa [red_sub_eq hd']

omit [NeZero M] [NeZero p] [NeZero r] in
theorem lesser {x y : ZMod M} (h : red (p^2) x = red (p^2) y) :
    red p x = red p y :=
  (red_eq_iff ..).mpr (((red_eq_iff ..).mp h).of_dvd (dvd_pow_self _ (by decide : 2 ≠ 0)))

omit [NeZero p] [NeZero r] in
theorem capacity {d k} (he : M = k*d) (hx : ∀ x ∈ X, ∀ y ∈ X, red d x = red d y) :
    X.card ≤ k := by
  by_cases hn : X.Nonempty
  case neg => simp [not_nonempty_iff_eq_empty.mp hn]
  obtain ⟨a,ha⟩ := hn
  have ht := fiber_le (Nat.pos_of_mul_pos_left (he ▸ NeZero.pos M : 0 < k*d)) he X (red d a)
  rwa [filter_eq_self.mpr (fun x h => hx x h a ha)] at ht

omit [NeZero M] [NeZero p] [NeZero r] in
theorem unique_color {α β γ : Type} (f : α → β) (g : α → γ) (S : Finset α)
    (h : ∀ x ∈ S, ∀ y ∈ S, f x ≠ f y → g x = g y) :
    (∀ x ∈ S, ∀ y ∈ S, f x = f y) ∨ (∀ x ∈ S, ∀ y ∈ S, g x = g y) := by
  by_cases h1 : ∀ x ∈ S, ∀ y ∈ S, f x = f y
  · exact Or.inl h1
  push Not at h1
  obtain ⟨x,hx,y,hy,hn⟩ := h1
  have same (z) (hz : z ∈ S) : g z = g x := by
    by_cases he : f z = f x
    · exact (h _ hz _ hy (he ▸ hn)).trans (h _ hx _ hy hn).symm
    exact h _ hz _ hx he
  exact Or.inr (fun z hz v hv => (same _ hz).trans (same _ hv).symm)

omit [NeZero M] [NeZero p] [NeZero r] in
theorem red_mul_iff {a b} (hc : Nat.Coprime a b) (x y : ZMod M) :
    red (a*b) x = red (a*b) y ↔ red a x = red a y ∧ red b x = red b y := by
  simp only [red_eq_iff,Nat.modEq_and_modEq_iff_modEq_mul hc]

end Independent.OddReduction
