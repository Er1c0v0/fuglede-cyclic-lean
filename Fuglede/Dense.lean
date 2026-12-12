module
public import Fuglede.Baseline
public import Fuglede.Slices

/-! Lifting the projected families back to the original cyclic group. -/
@[expose] public section
namespace Independent
open Finset FugledeCyclic

variable {N p q r h : ℕ} [NeZero N] [NeZero h] [NeZero r] {A B : Finset (ZMod N)}

omit [NeZero r] in
theorem assemble (g : Gap3 p q r) (hh : h = (p*q)^2) (he : N = h*r^2)
    (hk : A.card = p*q*r) {j : ℕ} (hj : j ∈ Icc 1 2) (Γ : Finset (ZMod h))
    (hw : ∀ x ∈ A, ∀ y ∈ A, Keep r 2 {j} x y →
      ∃ X : Finset (ZMod h), X.card = p*q ∧ IsSpectralPair h X Γ ∧
        red h x ∈ X ∧ red h y ∈ X ∧ (red h x = red h y → x = y)) :
    Tiles N A := by
  obtain ⟨T,hT⟩ := common_two g.hp g.hq g.hpq hh Γ
  let D := univ.filter (fun x : ZMod N => x.val % r^2 ∈ digitSet r 2 {j} ∧ red h x ∈ T)
  have hs : ({j} : Finset ℕ) ⊆ Icc 1 2 := singleton_subset_iff.mpr hj
  have hd : h ∣ N := ⟨_,he⟩
  have hc : r.Coprime h := hh.symm ▸ g.cop.pow_right 2
  refine ⟨D,tilesWith_of_card_inj ?_ ?_⟩
  · obtain ⟨x,hx⟩ := card_pos.mp (show 0 < A.card by
      rw [hk]
      exact Nat.mul_pos (Nat.mul_pos g.hp.pos g.hq.pos) g.hr.pos)
    obtain ⟨X,hX,hΓ,_⟩ := hw x hx x hx (fun _ _ _ => rfl)
    have hcard := (hT X hX hΓ).card
    rw [hX] at hcard
    have hdc : D.card = r*T.card := by
      unfold D
      rw [product_count (he.trans (mul_comm ..)) (hc.pow_left 2) _
        (fun _ hz => (mem_digitSet.mp hz).1), digitSet_card g.hr.pos hs,card_singleton]
      simp
    rw [hdc,hk,he,show p*q*r*(r*T.card) = p*q*T.card*r^2 by ring,hcard]
  · intro x hx y hy u hu v hv ht
    obtain ⟨hu',huT⟩ := (mem_filter.mp hu).2
    obtain ⟨hv',hvT⟩ := (mem_filter.mp hv).2
    have hn : r^2 ∣ N := by rw [he]; exact dvd_mul_left ..
    obtain ⟨X,hX,hΓ,hx₀,hy₀,hi⟩ := hw x hx y hy (keep_collision hs hn hu' hv' ht)
    apply hi
    have hxy : red h x + red h u = red h y + red h v := by
      simpa only [red_eq hd,map_add] using congrArg (red h) ht
    have hpairs : (red h x,red h u) = (red h y,red h v) :=
      ((hT X hX hΓ).2.2 (red h y + red h v)).unique ⟨hx₀,huT,hxy⟩ ⟨hy₀,hvT,rfl⟩
    exact congrArg Prod.fst hpairs

theorem mixed_of_match (g : Gap3 p q r) (hh : h = (p*q)^2) (he : N = h*r^2)
    (hs : IsSpectralPair N A B) (hk : A.card = p*q*r) (ha : Low r A) (hb : High r B)
    (hmch : ∀ (a w : ZMod N) (s t : ZMod r), compress h A B a w s = compress h A B a w t) :
    Tiles N A ∧ Tiles N B := by
  have hl := layer_project_of_match g hh he hs hk ha hb hmch
  constructor
  · let f : ZMod (r^1) → ZMod r := fun _ => 0
    apply assemble g hh he hk (j := 2) (by decide) ((layer B r 1 f).image (red h))
    intro x hx y hy hkeep
    have h1 : red r x = red r y := by
      have ht := hkeep 2 (mem_singleton_self _) (by
        rw [Nat.sub_self,pow_zero]; exact Subsingleton.elim _ _)
      change red (r^1) x = red (r^1) y at ht
      rwa [pow_one] at ht
    have hx' : x ∈ fiber A r x := mem_filter.mpr ⟨hx,rfl⟩
    have hy' : y ∈ fiber A r x := mem_filter.mpr ⟨hy,h1.symm⟩
    obtain ⟨hp,hx₀,_⟩ := hl x f
    exact ⟨_,hx₀,hp.2.2,mem_image_of_mem _ hx',mem_image_of_mem _ hy',hp.1 hx' hy'⟩
  · apply assemble g hh he (hs.2.1.symm.trans hk) (j := 1) (by decide)
      ((fiber A r 0).image (red h))
    intro x hx y hy hkeep
    obtain ⟨f,hx',hy'⟩ := choose_layer (p := r) (i := 1) hx hy
      (hkeep 1 (mem_singleton_self _))
    obtain ⟨hp,_,hy₀⟩ := hl 0 f
    exact ⟨_,hy₀,hp.2.2.symm,mem_image_of_mem _ hx',mem_image_of_mem _ hy',hp.2.1 hx' hy'⟩

theorem mixed_tiles (g : Range3 p q r) (hh : h = (p*q)^2) (he : N = h*r^2)
    (hs : IsSpectralPair N A B) (hk : A.card = p*q*r) (ha : Low r A) (hb : High r B) :
    Tiles N A ∧ Tiles N B :=
  mixed_of_match g.gap hh he hs hk ha hb (match_dense g hh he hs hk ha hb)

omit [NeZero h] [NeZero r] in
theorem dense_tiles (g : Range3 p q r) (he : N = (p*q*r)^2)
    (hk : A.card = p*q*r) (hs : IsSpectralPair N A B) : Tiles N A ∧ Tiles N B := by
  have : NeZero r := ⟨g.hr.ne_zero⟩
  have : NeZero ((p*q)^2) := ⟨pow_ne_zero _ (Nat.mul_pos g.hp.pos g.hq.pos).ne'⟩
  rw [mul_pow (p*q)] at he
  rcases complementary_digits g he hs hk with ⟨ha,hb⟩|⟨ha,hb⟩
  · exact mixed_tiles g rfl he hs hk ha hb
  · exact (mixed_tiles g rfl he hs.symm (hs.2.1.symm.trans hk) hb ha).symm

omit [NeZero r] [NeZero h] in
/-- A transparent statement of the intermediate-prime result. -/
theorem intermediate_prime
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hpq : p < q) (hqr : q < r)
    (hrn : r < p*q) (hp2 : p^2 < r) (hrp : r < 2*p^2) (hq2 : q^2 < 2*r)
    (hbox : p*q^2 < (2*r-q^2)*(r-p^2))
    (hsquare : p^2*(p*q) < r^2) (hmix : 2*(p+q)*(p*q) < r^2)
    (hhalf : p*q < 2*r) (hgap : (p*q)^3 < (r*(r-1))^2)
    (he : N = (p*q*r)^2) (A B : Finset (ZMod N))
    (ha : A.card = p*q*r) (hb : B.card = p*q*r)
    (hf : ∀ u ∈ B, ∀ v ∈ B, u ≠ v →
      ∑ x ∈ A, Complex.exp (2 * Real.pi * Complex.I *
        ((x * (u-v)).val : ℂ) / (N : ℂ)) = 0) :
    ∃ T : Finset (ZMod N), Function.Bijective
      (fun z : A × T => z.1.val + z.2.val) := by
  have g : Range3 p q r :=
    ⟨hp,hq,hr,hpq,hqr,hrn,hp2,hrp,hq2,hbox,hsquare,hmix,hhalf,hgap⟩
  have hs : IsSpectralPair N A B :=
    ⟨card_pos.mp (ha.symm ▸ Nat.mul_pos (Nat.mul_pos hp.pos hq.pos) hr.pos),
      ha.trans hb.symm,hf⟩
  obtain ⟨T,hT⟩ := (dense_tiles g he ha hs).1
  exact ⟨T,hT.bijective⟩

end Independent
