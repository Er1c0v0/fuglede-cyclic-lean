module
public import Fuglede.OddOuter

/-! Difference orders inside a p-periodic odd projection. -/
@[expose] public section
namespace Independent.OddReduction
open Finset FugledeCyclic
variable {M p r : ℕ} [NeZero M] [NeZero r] [NeZero p] {X : Finset (ZMod M)}

theorem seeds (hp : p.Prime) (hr : r.Prime) (hpr : p < r)
    (he : M = p^2*r^2) (hk : p*r^2 ≤ X.card) (z : ZMod M) :
    ∃ x ∈ X, ∃ y ∈ X, red p x = red p y ∧
      (red r x = red r y ↔ red r z = 0) ∧ (red (r^2) x = red (r^2) y ↔ red (r^2) z = 0) := by
  let S := fun i => X.filter (fun x => red p x = i)
  have hcop := (Nat.coprime_primes hp hr).mpr hpr.ne
  have hex : ∃ i, p*r < (S i).card := by
    by_contra! h
    have hh := by_boxes X (red p) h
    rw [ZMod.card] at hh
    have hl : p*r < r^2 := by rw [pow_two]; exact Nat.mul_lt_mul_of_pos_right hpr hr.pos
    exact (Nat.mul_lt_mul_of_pos_left hl hp.pos).not_ge (hk.trans hh)
  obtain ⟨i,hi⟩ := hex
  have hp' (x) (hx : x ∈ S i) (y) (hy : y ∈ S i) :
      red p x = red p y := (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
  by_cases h4 : red (r^2) z = 0
  · obtain ⟨x,hx⟩ := card_pos.mp ((Nat.zero_le _).trans_lt hi)
    have hrd : r^2 ∣ M := by rw [he]; exact dvd_mul_left ..
    have h3 : red r z = 0 := by
      have h1 := lesser (x := z) (y := 0) (h4.trans (by rw [red_eq hrd,map_zero]))
      exact h1.trans (by rw [red_eq ((dvd_pow_self _ (by decide : 2 ≠ 0)).trans hrd),map_zero])
    exact ⟨x,(mem_filter.mp hx).1,x,(mem_filter.mp hx).1,rfl,iff_of_true rfl h3,iff_of_true rfl h4⟩
  by_cases h3 : red r z = 0
  · have hex' : ∃ x ∈ S i, ∃ y ∈ S i, red r x = red r y ∧ red (r^2) x ≠ red (r^2) y := by
      by_contra! h
      have hb (a) : ((S i).filter (fun x => red r x = a)).card ≤ p := by
        apply capacity (show M = p*(p*r^2) by rw [he,pow_two p,mul_assoc])
        intro x hx y hy
        obtain ⟨hx,hx'⟩ := mem_filter.mp hx
        obtain ⟨hy,hy'⟩ := mem_filter.mp hy
        exact (red_mul_iff (hcop.pow_right 2) x y).mpr
          ⟨hp' _ hx _ hy,h x hx y hy (hx'.trans hy'.symm)⟩
      have hu := by_boxes (S i) (red r) hb
      rw [ZMod.card,mul_comm r] at hu
      exact hi.not_ge hu
    obtain ⟨x,hx,y,hy,hxy,hne⟩ := hex'
    exact ⟨x,(mem_filter.mp hx).1,y,(mem_filter.mp hy).1,hp' _ hx _ hy,
      iff_of_true hxy h3,iff_of_false hne h4⟩
  · have hex' : ∃ x ∈ S i, ∃ y ∈ S i, red r x ≠ red r y := by
      by_contra! h
      apply hi.not_ge
      apply capacity (show M = p*r*(p*r) by rw [he]; ring)
      intro x hx y hy
      exact (red_mul_iff hcop _ _).mpr ⟨hp' _ hx _ hy,h x hx y hy⟩
    obtain ⟨x,hx,y,hy,hne⟩ := hex'
    exact ⟨x,(mem_filter.mp hx).1,y,(mem_filter.mp hy).1,hp' _ hx _ hy,
      iff_of_false hne h3,iff_of_false (mt lesser hne) h4⟩

theorem inner (hp : p.Prime) (hr : r.Prime) (hpr : p < r)
    (he : M = p^2*r^2) (hk : p*r^2 ≤ X.card) (hw : Whole (p*r^2) X)
    (z : ZMod M) (_hne : z ≠ 0) (hz : addOrderOf z ∣ p*r^2) :
    ∃ x ∈ X, ∃ y ∈ X, addOrderOf (x-y) = addOrderOf z := by
  have hs : M = p*r^2*p := by rw [he]; ring
  have hcop := (Nat.coprime_primes hp hr).mpr hpr.ne
  have hz1 : red p z = 0 := (red_zero (Nat.mul_pos hp.pos (pow_pos hr.pos _)) hs z).mpr hz
  have hpd : p^2 ∣ M := ⟨_,he⟩
  have : NeZero (p^2) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have : NeZero (r^2) := ⟨pow_ne_zero _ hr.ne_zero⟩
  obtain ⟨x,hx,y,hy,hxy,h3,h4⟩ := seeds hp hr hpr he hk z
  obtain ⟨v,hv,hv'⟩ := crt_exists he ((hcop.pow_left 2).pow_right 2)
    (red (p^2) (z+y)) (red (r^2) x)
  have hvp : red p v = red p y := by
    have hdp := (dvd_pow_self p (by decide : 2 ≠ 0)).trans hpd
    rw [lesser hv,red_eq hdp,map_add,←red_eq hdp,hz1,zero_add,←red_eq hdp]
  have hvin := hw x hx v ((red_mul_iff (hcop.pow_right 2) v x).mpr
    ⟨hvp.trans hxy.symm,hv'⟩)
  refine ⟨v,hvin,y,hy,match_order hp hr hcop he (iff_of_true hvp hz1) ?_ ?_ ?_⟩
  · rw [hv,red_eq hpd,map_add,←red_eq hpd,←red_eq hpd,add_eq_right]
  · rwa [lesser hv']
  · rwa [hv']

end Independent.OddReduction
