module
public import Fuglede.MultiResidual

/-! A simultaneous version of Independent.Sizes.assemble. The small spectrum and
the retained digit are chosen from the given spectrum before the set is introduced. -/
@[expose] public section
namespace Cofactor.Shared
open Independent FugledeCyclic Finset
variable {N h c p q r : ℕ} [NeZero N] [NeZero h] [NeZero r]

omit [NeZero r] in
theorem shared_cut (g : Sizes.Parameters h c r) (ht : Common h c) (he : N = h*r^2)
    {j : ℕ} (hj : j ∈ Icc 1 2) (Γ : Finset (ZMod h)) :
    ∃ D : Finset (ZMod N), ∀ A : Finset (ZMod N), A.card = c*r →
      (∀ x ∈ A, ∀ y ∈ A, Keep r 2 {j} x y →
        ∃ X : Finset (ZMod h), X.card = c ∧ IsSpectralPair h X Γ ∧
        red h x ∈ X ∧ red h y ∈ X ∧ (red h x = red h y → x = y)) →
      TilesWith N A D := by
  obtain ⟨T,hT⟩ := ht Γ
  let D := univ.filter (fun x : ZMod N => x.val % r^2 ∈ digitSet r 2 {j} ∧ red h x ∈ T)
  have hs : ({j} : Finset ℕ) ⊆ Icc 1 2 := singleton_subset_iff.mpr hj
  have hd : h ∣ N := ⟨_,he⟩
  refine ⟨D,fun A hk hw => tilesWith_of_card_inj ?_ ?_⟩
  · obtain ⟨x,hx⟩ := card_pos.mp (show 0 < A.card by
      rw [hk]; exact Nat.mul_pos g.cp g.hr.pos)
    obtain ⟨X,hX,hΓ,_⟩ := hw x hx x hx (fun _ _ _ => rfl)
    have hcard := (hT X hX hΓ).card
    rw [hX] at hcard
    have hdc : D.card = r*T.card := by
      unfold D
      rw [product_count (he.trans (mul_comm ..)) (g.hc.pow_left 2) _
        (fun _ hz => (mem_digitSet.mp hz).1),digitSet_card g.hr.pos hs,card_singleton]
      simp
    rw [hdc,hk,he,show c*r*(r*T.card) = c*T.card*r^2 by ring,hcard]
  · intro x hx y hy u hu v hv hsum
    obtain ⟨hu',huT⟩ := (mem_filter.mp hu).2
    obtain ⟨hv',hvT⟩ := (mem_filter.mp hv).2
    have hn : r^2 ∣ N := by rw [he]; exact dvd_mul_left ..
    obtain ⟨X,hX,hΓ,hx₀,hy₀,hi⟩ := hw x hx y hy (keep_collision hs hn hu' hv' hsum)
    apply hi
    have hxy : red h x + red h u = red h y + red h v := by
      simpa only [red_eq hd,map_add] using congrArg (red h) hsum
    have hpair : (red h x,red h u) = (red h y,red h v) :=
      ((hT X hX hΓ).2.2 (red h y + red h v)).unique ⟨hx₀,huT,hxy⟩ ⟨hy₀,hvT,rfl⟩
    exact congrArg Prod.fst hpair

theorem shared_match (g : Sizes.Parameters h c r) (ht : Common h c) (he : N = h*r^2)
    (hor : ∀ {A B : Finset (ZMod N)}, IsSpectralPair N A B → A.card = c*r →
      (Low r A ∧ High r B) ∨ (Low r B ∧ High r A))
    (hm : ∀ {A B : Finset (ZMod N)}, IsSpectralPair N A B → A.card = c*r →
      Low r A → High r B → ∀ (a w : ZMod N) (s t : ZMod r),
        compress h A B a w s = compress h A B a w t) : Common N (c*r) := by
  intro B
  by_cases hb : Low r B
  · obtain ⟨D,hD⟩ := shared_cut g ht he (j := 1) (by decide)
      ((fiber B r 0).image (red h))
    refine ⟨D,fun A hk hs => hD A hk ?_⟩
    have ha := ((hor hs hk).resolve_left fun h => Sizes.low_unique g he hs hk h.1 hb).2
    have hk' := hs.2.1.symm.trans hk
    have hl := Sizes.layer_project_of_match g he hs.symm hk' hb ha (hm hs.symm hk' hb ha)
    intro x hx y hy hkeep
    obtain ⟨f,hx',hy'⟩ := choose_layer (p := r) (i := 1) hx hy (hkeep 1 (mem_singleton_self _))
    obtain ⟨hp,_,hy₀⟩ := hl 0 f
    exact ⟨_,hy₀,hp.2.2.symm,mem_image_of_mem _ hx',mem_image_of_mem _ hy',hp.2.1 hx' hy'⟩
  · let f : ZMod (r^1) → ZMod r := fun _ => 0
    obtain ⟨D,hD⟩ := shared_cut g ht he (j := 2) (by decide)
      ((layer B r 1 f).image (red h))
    refine ⟨D,fun A hk hs => hD A hk ?_⟩
    obtain ⟨ha,hb'⟩ := (hor hs hk).resolve_right (fun h => hb h.1)
    have hl := Sizes.layer_project_of_match g he hs hk ha hb' (hm hs hk ha hb')
    intro x hx y hy hkeep
    have h1 : red r x = red r y := by
      have ht' := hkeep 2 (mem_singleton_self _) (by
        rw [Nat.sub_self,pow_zero]; exact Subsingleton.elim _ _)
      change red (r^1) x = red (r^1) y at ht'
      rwa [pow_one] at ht'
    have hx' : x ∈ fiber A r x := mem_filter.mpr ⟨hx,rfl⟩
    have hy' : y ∈ fiber A r x := mem_filter.mpr ⟨hy,h1.symm⟩
    obtain ⟨hp,hx₀,_⟩ := hl x f
    exact ⟨_,hx₀,hp.2.2,mem_image_of_mem _ hx',mem_image_of_mem _ hy',hp.1 hx' hy'⟩

omit [NeZero h] [NeZero r] in
theorem common_root (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p < q) (hqr : q < r) (he : N = (p*q*r)^2) : Common N (p*q*r) := by
  rcases lt_trichotomy r (p*q) with h|h|h
  · have : NeZero r := ⟨hr.ne_zero⟩
    have : NeZero ((p*q)^2) := ⟨pow_ne_zero _ (Nat.mul_pos hp.pos hq.pos).ne'⟩
    have g : Gap3 p q r := ⟨hp,hq,hr,hpq,hqr,h⟩
    have u : Sizes.Parameters ((p*q)^2) (p*q) r :=
      ⟨hr,hq.two_le.trans_lt hqr,g.cop.pow_right _,g.cop,Nat.mul_pos hp.pos hq.pos⟩
    have he' := he.trans (mul_pow (p*q) r 2)
    apply shared_match u (common_two hp hq hpq rfl) he'
    · intro A B hs hk
      rcases largest_digit hp hq hr hpq hqr h he hs hk with H|H
      · exact Or.inl H
      · exact Or.inr H.symm
    · intro A B hs hk ha hb
      rcases hp.two_le.eq_or_lt with hp2|hp2
      · subst p
        exact match_binary ⟨hq,hr,hpq,hqr,h⟩ rfl he' hs hk ha hb
      exact Independent.match_odd g hp2 rfl he' hs hk ha hb
  · exact False.elim ((hpq.trans hqr).ne ((Nat.prime_dvd_prime_iff_eq hp hr).mp ⟨q,h⟩))
  exact big_prime_common hp hq hr hpq hqr h he

omit [NeZero h] [NeZero r] in
theorem common_odd_pair (hq : q.Prime) (hr : r.Prime) (h2q : 2 < q) (hqr : q < r)
    (he : N = (2*q*r)^2) : Common N (q*r) := by
  have : NeZero r := ⟨hr.ne_zero⟩
  have : NeZero ((2*q)^2) := ⟨pow_ne_zero _ (Nat.mul_pos (by decide) hq.pos).ne'⟩
  have hcop := (Nat.coprime_primes hr hq).mpr hqr.ne'
  have g : Sizes.Parameters ((2*q)^2) q r := ⟨hr,h2q.trans hqr,
    (((Nat.coprime_primes hr Nat.prime_two).mpr (h2q.trans hqr).ne').mul_right hcop).pow_right _,
    hcop,hq.pos⟩
  have hne : ¬q^2 ∣ q*r := by
    rw [pow_two]
    exact fun hh => hq.coprime_iff_not_dvd.mp hcop.symm (Nat.dvd_of_mul_dvd_mul_left hq.pos hh)
  rw [mul_pow (2*q)] at he
  apply shared_match g (common_pair_square Nat.prime_two hq h2q rfl) he
  · intro A B hs hk
    exact Sizes.binary_orient g rfl he hq h2q hqr le_rfl (by omega) hne hs hk
  · intro A B hs hk ha hb
    exact Sizes.match_small g he hs hk ha hb hqr

end Cofactor.Shared
