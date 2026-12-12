module

public import FugledeCyclic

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

theorem common_prime_square (hp : P.Prime) (he : N = P ^ 2) : Common N P := by
  intro B
  refine ⟨coreComplement N P 2 1 (pureZeroLevels N P 2 B), ?_⟩
  intro A ha hsp
  have hc : P.Coprime (1*1) := by simp
  have hn : N = 1 * P ^ 2 := by simpa using he
  have hs := level_count_small (v := 1) (c := 1) hp hn (by simp) (by simp)
    (by simpa using hp.one_lt) (by rw [← hsp.2.1, ha, pow_one, mul_one]) hsp
  apply Separated.tiles hp (t := 1) (by simpa using he) hc (pureZeroLevels_subset ..)
  · rw [hs, pow_one, mul_one, ha]
  · exact hsp.separated hp (by simpa using he) (by simp)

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

theorem common_two {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (he : N = (p*q)^2) : Common N (p*q) := by
  have : NeZero (p^2) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have hcop := (Nat.coprime_primes hq hp).mpr hpq.ne'
  rw [mul_pow] at he
  have hr := lift_common (b := 1) hq (hp.two_le.trans_lt hpq) he (hcop.pow_right 2) hcop
    (by rw [pow_two]; exact Nat.mul_lt_mul_of_pos_right hpq hp.pos)
    (common_prime_square hp rfl)
  simpa only [pow_one,mul_comm q p] using hr

/-- The large-third-prime case, including simultaneous complements. -/
theorem big_prime_common {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p < q) (hqr : q < r) (hbig : p*q < r) (he : N = (p*q*r)^2) :
    Common N (p*q*r) := by
  have hpos := Nat.mul_pos hp.pos hq.pos
  have : NeZero ((p*q)^2) := ⟨pow_ne_zero _ hpos.ne'⟩
  have hcop := ((Nat.coprime_primes hr hp).mpr (hpq.trans hqr).ne').mul_right
    ((Nat.coprime_primes hr hq).mpr hqr.ne')
  rw [mul_pow (p*q)] at he
  have h := lift_common (b := 1) hr (hq.two_le.trans_lt hqr) he (hcop.pow_right 2) hcop
    (by rw [pow_two]; exact Nat.mul_lt_mul_of_pos_right hbig hpos)
    (common_two hp hq hpq rfl)
  simpa only [pow_one,mul_comm r (p*q)] using h

/-- Hypotheses use the complex exponential with positive sign, unnormalized.
The map in the conclusion is literal modular addition on the subtype product. -/
theorem large_prime {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p < q) (hqr : q < r) (hbig : p*q < r) (he : N = (p*q*r)^2)
    (A B : Finset (ZMod N)) (ha : A.card = p*q*r) (hb : B.card = p*q*r)
    (hf : ∀ u ∈ B, ∀ v ∈ B, u ≠ v →
      ∑ x ∈ A, Complex.exp (2 * Real.pi * Complex.I *
        ((x * (u - v)).val : ℂ) / (N : ℂ)) = 0) :
    ∃ T : Finset (ZMod N), Function.Bijective
      (fun z : A × T => z.1.val + z.2.val) := by
  have h : IsSpectralPair N A B :=
    ⟨card_pos.mp (ha.symm ▸ Nat.mul_pos (Nat.mul_pos hp.pos hq.pos) hr.pos),
      ha.trans hb.symm,hf⟩
  obtain ⟨T,hT⟩ := big_prime_common hp hq hr hpq hqr hbig he B
  exact ⟨T,(hT A ha h).bijective⟩

end Independent
