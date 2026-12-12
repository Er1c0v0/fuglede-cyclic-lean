module
public import Fuglede.OddOrders

/-! Realization of orders whose p-part is maximal in the odd projection. -/
@[expose] public section
namespace Independent.OddReduction
open Finset FugledeCyclic
variable {M p r : ℕ} [NeZero M] [NeZero r] [NeZero p] {X : Finset (ZMod M)}

def Cross (p r : ℕ) (X : Finset (ZMod M)) : Prop :=
  ∃ x ∈ X, ∃ y ∈ X, red p x ≠ red p y ∧ red (r^2) x = red (r^2) y

omit [NeZero p] [NeZero r] in
theorem across_all (hp : p.Prime) (hr : r.Prime) (hpr : p < r)
    (he : M = p^2*r^2) (hk : p*r^2 ≤ X.card) (hc : Cross p r X) :
    ∃ x ∈ X, ∃ y ∈ X, red p x ≠ red p y ∧ red r x ≠ red r y := by
  by_contra! hn
  rcases unique_color (red p) (red r) X hn with h|h
  · obtain ⟨x,hx,y,hy,hxy,_⟩ := hc
    exact hxy (h x hx y hy)
  have hle := hk.trans (capacity (show M = p^2*r*r by rw [he,pow_two r,mul_assoc]) h)
  rw [pow_two,pow_two,←mul_assoc p r r] at hle
  exact (Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left hpr hp.pos) hr.pos).not_ge hle

omit [NeZero p] in
theorem across_one (hp : p.Prime) (hr : r.Prime) (hpr : p < r)
    (he : M = p^2*r^2) (hk : p*r^2 ≤ X.card) (hc : Cross p r X) :
    ∃ x ∈ X, ∃ y ∈ X, red p x ≠ red p y ∧ red r x = red r y ∧
      red (r^2) x ≠ red (r^2) y := by
  by_contra! hn
  let S := fun i => X.filter (fun x => red r x = i)
  have hcop := (Nat.coprime_primes hp hr).mpr hpr.ne
  have aux (i) : (S i).card ≤ p*r ∧
      ((S i).card = p*r → ∀ x ∈ S i, ∀ y ∈ S i, red p x = red p y) := by
    have hh : ∀ x ∈ S i, ∀ y ∈ S i, red p x ≠ red p y → red (r^2) x = red (r^2) y := by
      intro x hx y hy hne
      exact hn x (mem_filter.mp hx).1 y (mem_filter.mp hy).1 hne
        ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)
    rcases unique_color (red p) (red (r^2)) (S i) hh with h|h
    · refine ⟨capacity (show M = p*r*(p*r) by rw [he]; ring) ?_,fun _ => h⟩
      intro x hx y hy
      exact (red_mul_iff hcop _ _).mpr ⟨h _ hx _ hy,(mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm⟩
    · have hlt := (capacity he h).trans_lt (show p^2 < p*r by
        rw [pow_two]; exact Nat.mul_lt_mul_of_pos_left hpr hp.pos)
      exact ⟨hlt.le,fun e => (hlt.ne e).elim⟩
  obtain ⟨x,hx,y,hy,hxy,hxy'⟩ := hc
  have hx' : x ∈ S (red r x) := mem_filter.mpr ⟨hx,rfl⟩
  have hy' : y ∈ S (red r x) := mem_filter.mpr ⟨hy,lesser hxy'.symm⟩
  have hlt : (S (red r x)).card < p*r :=
    (aux _).1.lt_of_ne (fun e => hxy ((aux _).2 e _ hx' _ hy'))
  have hh : ∑ i, (S i).card < ∑ _i : ZMod r, p*r :=
    sum_lt_sum (fun i _ => (aux i).1) ⟨_,mem_univ _,hlt⟩
  have hf : ∑ i, (S i).card = X.card :=
    (card_eq_sum_card_fiberwise (f := red r) (t := univ) (by intro _ _; simp)).symm
  rw [hf,sum_const,card_univ,ZMod.card,smul_eq_mul,mul_left_comm,← pow_two] at hh
  exact hh.not_ge hk

omit [NeZero p] in
theorem outer (hp : p.Prime) (hr : r.Prime) (hpr : p < r)
    (he : M = p^2*r^2) (hk : p*r^2 ≤ X.card) (hc : Cross p r X)
    (z : ZMod M) (hz : ¬addOrderOf z ∣ p*r^2) :
    ∃ x ∈ X, ∃ y ∈ X, addOrderOf (x-y) = addOrderOf z := by
  have hs : M = p*r^2*p := by rw [he]; ring
  have hcop := (Nat.coprime_primes hp hr).mpr hpr.ne
  have hz1 : red p z ≠ 0 := mt (red_zero (Nat.mul_pos hp.pos (pow_pos hr.pos _)) hs z).mp hz
  have hpd : p^2 ∣ M := ⟨_,he⟩
  have hrd : r^2 ∣ M := by rw [he]; exact dvd_mul_left ..
  have hz2 : red (p^2) z ≠ 0 := by
    intro e
    have h1 := lesser (x := z) (y := 0) (e.trans (by rw [red_eq hpd,map_zero]))
    exact hz1 (h1.trans (by rw [red_eq ((dvd_pow_self _ (by decide : 2 ≠ 0)).trans hpd),map_zero]))
  have match' (x y) (hne : red p x ≠ red p y) (h3 : red r x = red r y ↔ red r z = 0)
      (h4 : red (r^2) x = red (r^2) y ↔ red (r^2) z = 0) :
      addOrderOf (x-y) = addOrderOf z :=
    match_order hp hr hcop he (iff_of_false hne hz1) (iff_of_false (mt lesser hne) hz2) h3 h4
  by_cases h4 : red (r^2) z = 0
  · obtain ⟨x,hx,y,hy,hxy,hxy'⟩ := hc
    have h3 : red r z = 0 := by
      have h1 := lesser (x := z) (y := 0) (h4.trans (by rw [red_eq hrd,map_zero]))
      exact h1.trans (by rw [red_eq ((dvd_pow_self _ (by decide : 2 ≠ 0)).trans hrd),map_zero])
    exact ⟨x,hx,y,hy,match' x y hxy (iff_of_true (lesser hxy') h3) (iff_of_true hxy' h4)⟩
  by_cases h3 : red r z = 0
  · obtain ⟨x,hx,y,hy,hxy,hs,hn⟩ := across_one hp hr hpr he hk hc
    exact ⟨x,hx,y,hy,match' x y hxy (iff_of_true hs h3) (iff_of_false hn h4)⟩
  · obtain ⟨x,hx,y,hy,hxy,hn⟩ := across_all hp hr hpr he hk hc
    exact ⟨x,hx,y,hy,match' x y hxy (iff_of_false hn h3) (iff_of_false (mt lesser hn) h4)⟩

end Independent.OddReduction
