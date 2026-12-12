module
public import Fuglede.TwoSquares

/-! Supplementary lemmas for a general cardinality c times r. -/
@[expose] public section
namespace Independent.Sizes
open Finset FugledeCyclic
variable {N h c r : ℕ} [NeZero N] [NeZero h] [NeZero r] {A B : Finset (ZMod N)}

structure Parameters (h c r : ℕ) : Prop where
  hr : r.Prime
  hr2 : 2 < r
  hc : r.Coprime h
  hrc : r.Coprime c
  cp : 0 < c

omit [NeZero h] [NeZero r] in
theorem size_low (hr : r.Prime) (he : N = h*r^2) (hc : r.Coprime h)
    (hk : A.card = c*r) (hl : Low r A) (w) : (fiber A r w).card = c := by
  simpa only [mul_one] using low_card hr he hc (p := c) (q := 1) (by simpa using hk) hl w

omit [NeZero h] [NeZero r] in
theorem low_unique (g : Parameters h c r) (he : N = h*r^2)
    (hs : IsSpectralPair N A B) (hk : A.card = c*r) (hl : Low r A) : ¬Low r B := by
  intro hb
  have hdiv := cut_dvd g.hr he g.hc (by decide) (j := 1) (by decide) hs 0 0
  change B.card ∣ (fiber B (r^1) 0).card * (fiber A (r^1) 0).card at hdiv
  rw [pow_one, size_low g.hr he g.hc (hs.2.1.symm.trans hk) hb,
    size_low g.hr he g.hc hk hl,← hs.2.1,hk] at hdiv
  exact g.hr.coprime_iff_not_dvd.mp g.hrc (Nat.dvd_of_mul_dvd_mul_left g.cp hdiv)

omit [NeZero h] in
theorem orth_layer_of_match (g : Parameters h c r) (he : N = h*r^2)
    (hs : IsSpectralPair N A B) 
    (hmch : ∀ (a w : ZMod N) (s t : ZMod r), compress h A B a w s = compress h A B a w t)
    (a : ZMod N) (f : ZMod (r^1) → ZMod r)
    {x y : ZMod N} (hx : x ∈ fiber A r a) (hy : y ∈ fiber A r a) (hne : x ≠ y) :
    ∑ b ∈ layer B r 1 f, charPair N b (x-y) = 0 := by
  have hc : r.Coprime h := g.hc
  let c := r^2+h
  have hu : c.Coprime N := by
    simpa only [c,mul_one] using unit_twist g.hr he hc (by decide) (l := 1) g.hr.not_dvd_one
  have hd : r^2 ∣ N := by rw [he]; exact dvd_mul_left ..
  let z := x-y
  have hz : r • (h • z) = 0 := by
    have heq := (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
    have ht := (block_iff g.hr he (by decide : 1 ≤ 2) x y).mpr
      (by change red (r^1) x = red (r^1) y; rwa [pow_one])
    rwa [pow_one] at ht
  let w := fun b => charPair N b (c • z)
  have hw (u : ZMod (r^1) → ZMod r) :
      ∑ b ∈ layer B r 1 u, w b = ∑ b ∈ layer B r 1 f, w b := by
    rw [← layer_sum (j := 1) hd u,← layer_sum (j := 1) hd f]
    apply sum_congr rfl
    intro i _
    let v : ZMod N := i.val
    have hm := hmch a v (u i) (f i)
    have hp := congrFun (congrFun hm ⟨x,hx⟩) ⟨y,hy⟩
    change piece B r 2 h 2 (child r v (u i)) z = piece B r 2 h 2 (child r v (f i)) z at hp
    have eq := (slice_phase he B v z hz (u i)).trans ((congrArg
      (charPair N v (h • z) * ·) hp).trans (slice_phase he B v z hz (f i)).symm)
    simpa only [chosen,pow_one,slice,w,c,v] using eq
  have hs0 : ∑ b ∈ B, w b = 0 :=
    vanish_unit B z hu (hs.symm.2.2 _ (mem_filter.mp hx).1 _ (mem_filter.mp hy).1 hne)
  have ht := (layers_sum B f w).trans hs0
  simp only [hw,sum_const,card_univ,ZMod.card,nsmul_eq_mul] at ht
  have hf : ∑ b ∈ layer B r 1 f, charPair N b (c • z) = 0 :=
    (mul_eq_zero.mp ht).resolve_left (Nat.cast_ne_zero.mpr g.hr.ne_zero)
  rw [charSum_zero_iff,addOrderOf_nsmul,(hu.symm.of_dvd_left (order_dvd_N z)).gcd_eq_one,
    Nat.div_one,← charSum_zero_iff] at hf
  exact hf

theorem layer_project_of_match (g : Parameters h c r) (he : N = h*r^2)
    (hs : IsSpectralPair N A B) (hk : A.card = c*r) (ha : Low r A) (hb : High r B)
    (hmch : ∀ (a w : ZMod N) (s t : ZMod r), compress h A B a w s = compress h A B a w t)
    (a : ZMod N) (f : ZMod (r^1) → ZMod r) :
    Projects h (fiber A r a) (layer B r 1 f) ∧
    ((fiber A r a).image (red h)).card = c ∧ ((layer B r 1 f).image (red h)).card = c := by
  have hc : r.Coprime h := g.hc
  have hx := size_low g.hr he hc hk ha a
  have hy := layer_card (j := 1) g.hr he hc hb f
  rw [← hs.2.1,hk,mul_comm (c)] at hy
  have hy' := Nat.eq_of_mul_eq_mul_left g.hr.pos hy
  have hs' : IsSpectralPair N (fiber A r a) (layer B r 1 f) := by
    apply IsSpectralPair.symm
    refine ⟨card_pos.mp (by rw [hy']; exact g.cp),
      hy'.trans hx.symm,?_⟩
    intro x hx y hy hne
    exact orth_layer_of_match g he hs hmch a f hx hy hne
  have hproj := project_prime_power g.hr (g.hr2) he hc (by decide)
    hs' (by rw [hx]; exact g.hr.coprime_iff_not_dvd.mp g.hrc)
  rw [card_image_of_injOn hproj.1,card_image_of_injOn hproj.2.1]
  exact ⟨hproj,hx,hy'⟩

omit [NeZero r] in
theorem assemble (g : Parameters h c r) (ht : Common h c) (he : N = h*r^2)
    (hk : A.card = c*r) {j : ℕ} (hj : j ∈ Icc 1 2) (Γ : Finset (ZMod h))
    (hw : ∀ x ∈ A, ∀ y ∈ A, Keep r 2 {j} x y →
      ∃ X : Finset (ZMod h), X.card = c ∧ IsSpectralPair h X Γ ∧
        red h x ∈ X ∧ red h y ∈ X ∧ (red h x = red h y → x = y)) :
    Tiles N A := by
  obtain ⟨T,hT⟩ := ht Γ
  let D := univ.filter (fun x : ZMod N => x.val % r^2 ∈ digitSet r 2 {j} ∧ red h x ∈ T)
  have hs : ({j} : Finset ℕ) ⊆ Icc 1 2 := singleton_subset_iff.mpr hj
  have hd : h ∣ N := ⟨_,he⟩
  have hc : r.Coprime h := g.hc
  refine ⟨D,tilesWith_of_card_inj ?_ ?_⟩
  · obtain ⟨x,hx⟩ := card_pos.mp (show 0 < A.card by
      rw [hk]
      exact Nat.mul_pos (g.cp) g.hr.pos)
    obtain ⟨X,hX,hΓ,_⟩ := hw x hx x hx (fun _ _ _ => rfl)
    have hcard := (hT X hX hΓ).card
    rw [hX] at hcard
    have hdc : D.card = r*T.card := by
      unfold D
      rw [product_count (he.trans (mul_comm ..)) (hc.pow_left 2) _
        (fun _ hz => (mem_digitSet.mp hz).1), digitSet_card g.hr.pos hs,card_singleton]
      simp
    rw [hdc,hk,he,show c*r*(r*T.card) = c*T.card*r^2 by ring,hcard]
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

theorem mixed_of_match (g : Parameters h c r) (ht : Common h c) (he : N = h*r^2)
    (hs : IsSpectralPair N A B) (hk : A.card = c*r) (ha : Low r A) (hb : High r B)
    (hmch : ∀ (a w : ZMod N) (s t : ZMod r), compress h A B a w s = compress h A B a w t) :
    Tiles N A ∧ Tiles N B := by
  have hl := layer_project_of_match g he hs hk ha hb hmch
  constructor
  · let f : ZMod (r^1) → ZMod r := fun _ => 0
    apply assemble g ht he hk (j := 2) (by decide) ((layer B r 1 f).image (red h))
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
  · apply assemble g ht he (hs.2.1.symm.trans hk) (j := 1) (by decide)
      ((fiber A r 0).image (red h))
    intro x hx y hy hkeep
    obtain ⟨f,hx',hy'⟩ := choose_layer (p := r) (i := 1) hx hy
      (hkeep 1 (mem_singleton_self _))
    obtain ⟨hp,_,hy₀⟩ := hl 0 f
    exact ⟨_,hy₀,hp.2.2.symm,mem_image_of_mem _ hx',mem_image_of_mem _ hy',hp.2.1 hx' hy'⟩

end Independent.Sizes
