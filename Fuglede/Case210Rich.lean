module
public import Fuglede.MultiResidual

/-! A three-coordinate pigeonhole principle for high-frequency differences. -/
@[expose] public section
namespace Independent.Case210
open Finset FugledeCyclic OddReduction
variable {α β γ δ : Type} {S : Finset α} {n : ℕ}

def Bounded (n : ℕ) (S : Finset α) (f : α → β) :=
  ∀ T ⊆ S, (∀ x ∈ T, ∀ y ∈ T, f x = f y) → T.card ≤ n

theorem two_diff (f : α → β) (g : α → γ)
    (hf : Bounded n S f) (hg : Bounded n S g) (hs : n < S.card) :
    ∃ x ∈ S, ∃ y ∈ S, f x ≠ f y ∧ g x ≠ g y := by
  by_contra! hn
  rcases unique_color f g S hn with ha|ha
  · exact hs.not_ge (hf S Subset.rfl ha)
  · exact hs.not_ge (hg S Subset.rfl ha)

/-- A pairwise-intersecting 3-partite family is covered by two stars.
The proof uses the two opposite corners left after picking a pair. -/
theorem three_diff (f : α → β) (g : α → γ) (k : α → δ)
    (hf : Bounded n S f) (hg : Bounded n S g) (hk : Bounded n S k) (hs : 2*n < S.card) :
    ∃ x ∈ S, ∃ y ∈ S, f x ≠ f y ∧ g x ≠ g y ∧ k x ≠ k y := by
  classical
  by_contra! hn
  obtain ⟨x,hx,y,hy,hfx,hgx⟩ := two_diff f g hf hg (by omega)
  have hkx := hn x hx y hy hfx hgx
  let V := S.filter (fun z => k z ≠ k x)
  have hsize : n < V.card := by
    have h1 := hk (S.filter (fun z => k z = k x)) (filter_subset ..)
      (fun _ ha _ hb => (mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm)
    have h2 := card_filter_add_card_filter_not (s := S) (fun z => k z = k x)
    change _ + V.card = _ at h2
    omega
  have corner (a) (ha : a ∈ V) :
      (f a = f x ∧ g a = g y) ∨ (f a = f y ∧ g a = g x) := by
    obtain ⟨ha',he⟩ := mem_filter.mp ha
    by_cases h : f a = f x
    · exact Or.inl ⟨h,by_contra fun h' => he
        ((hn a ha' y hy (h.trans_ne hfx) h').trans hkx.symm)⟩
    have hu : g a = g x := by_contra fun hu => he (hn a ha' x hx h hu)
    exact Or.inr ⟨by_contra fun h' => he
      ((hn a ha' y hy h' (hu.trans_ne hgx)).trans hkx.symm),hu⟩
  have ht : ∀ a ∈ V, ∀ b ∈ V, f a ≠ f b → k a = k b := by
    intro a ha b hb h
    apply hn a (mem_filter.mp ha).1 b (mem_filter.mp hb).1 h
    rcases corner a ha with ⟨h1,h2⟩|⟨h1,h2⟩ <;>
      rcases corner b hb with ⟨h3,h4⟩|⟨h3,h4⟩ <;>
      simp only [h1,h2,h3,h4,hgx,hgx.symm,ne_eq,not_false_eq_true] at h ⊢ <;> contradiction
  rcases unique_color f k V ht with ha|ha
  · exact hsize.not_ge (hf V (filter_subset ..) ha)
  · exact hsize.not_ge (hk V (filter_subset ..) ha)

theorem heavy_class [DecidableEq β] {f : α → β} (D : Finset β)
    (hf : ∀ x ∈ S, f x ∈ D) (hs : n * D.card < S.card) :
    ∃ V ⊆ S, n < V.card ∧ ∀ x ∈ V, ∀ y ∈ V, f x = f y := by
  by_contra! h
  apply hs.not_ge
  apply card_le_mul_card_image_of_maps_to hf
  intro b _
  by_contra! hb
  obtain ⟨x,hx,y,hy,hn⟩ := h _ (filter_subset ..) hb
  exact hn ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)

variable {p q r h : ℕ} [NeZero h] [NeZero r] {X Y : Finset (ZMod h)}

/-- Single-label capacity at each fixed p² coordinate. -/
def Slender (p q : ℕ) (X : Finset (ZMod h)) (f : ZMod h → ZMod r) :=
  ∀ V ⊆ X, (∀ x ∈ V, ∀ y ∈ V, f x = f y) →
    (∀ x ∈ V, ∀ y ∈ V, red (p^2) x = red (p^2) y) → V.card ≤ q

omit [NeZero h] [NeZero r] in
theorem heavy_red {d m : ℕ} [NeZero d] (hs : m*d < X.card) :
    ∃ V ⊆ X, m < V.card ∧ ∀ x ∈ V, ∀ y ∈ V, red d x = red d y :=
  heavy_class (S := X) (n := m) (f := red d) (univ : Finset (ZMod d)) (fun _ _ => mem_univ _) (by rw [card_univ,ZMod.card d]; exact hs)

omit [NeZero h] [NeZero r] in
theorem p_image_bound (hp : p.Prime)
    (hs : ∀ x ∈ X, ∀ y ∈ X, red p x = red p y) :
    (X.image (red (p^2))).card ≤ p := by
  have : NeZero (p^2) := ⟨pow_ne_zero _ hp.ne_zero⟩
  apply capacity (pow_two p)
  intro x hx y hy
  obtain ⟨x,hx',rfl⟩ := mem_image.mp hx
  obtain ⟨y,hy',rfl⟩ := mem_image.mp hy
  have hd := dvd_pow_self p (by decide : 2 ≠ 0)
  rw [red_red hd,red_red hd]
  exact hs _ hx' _ hy'

variable {tag : ZMod h → ZMod r}
omit [NeZero h] [NeZero r] in
theorem Slender.same_p (hp : p.Prime) (hcap : Slender p q X tag)
    (hs : ∀ x ∈ X, ∀ y ∈ X, red p x = red p y)
    (ht : ∀ x ∈ X, ∀ y ∈ X, tag x = tag y) : X.card ≤ q*p := by
  refine (card_le_mul_card_image (f := red (p^2)) X q ?_).trans
    (Nat.mul_le_mul_left _ (p_image_bound hp hs))
  intro b _
  exact hcap _ (filter_subset ..)
    (fun x hx y hy => ht x (mem_filter.mp hx).1 y (mem_filter.mp hy).1)
    (fun _ hx _ hy => (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)

omit [NeZero h] [NeZero r] in
theorem Slender.mono (hc : Slender p q X tag) (hs : Y ⊆ X) : Slender p q Y tag :=
  fun V hv => hc V (hv.trans hs)

/-- The two smaller primes may be exchanged. -/
structure Rich (p q : ℕ) (X : Finset (ZMod h)) (tag : ZMod h → ZMod r) : Prop where
  hp : p.Prime
  hq : q.Prime
  hc : p.Coprime q
  hh : h = p^2*q^2
  hsize : 2*(p*q*max p q) < X.card
  hcap : Slender p q X tag
  htags : Bounded (p*q*max p q) X tag

def Realizes (X : Finset (ZMod h)) (tag : ZMod h → ZMod r) (z : ZMod h) :=
  ∃ x ∈ X, ∃ y ∈ X, tag x ≠ tag y ∧ addOrderOf (x-y) = addOrderOf z

omit [NeZero r] in
theorem zero_low_of_square {z : ZMod h} (hd : p^2 ∣ h) (hz : red (p^2) z = 0) :
    red p z = 0 := by
  have hp : NeZero (p^2) := ⟨(Nat.pos_of_dvd_of_pos hd (NeZero.pos h)).ne'⟩
  have ht := dvd_pow_self p (by decide : 2 ≠ 0)
  rw [← red_red ht z,hz,red_eq ht,map_zero]

omit [NeZero r] in
theorem Rich.outer (g : Rich p q X tag) {z : ZMod h} (hz : red q z ≠ 0) :
    Realizes X tag z := by
  have : NeZero p := ⟨g.hp.ne_zero⟩
  have : NeZero (p^2) := ⟨pow_ne_zero _ g.hp.ne_zero⟩
  have hpd : p^2 ∣ h := ⟨_,g.hh⟩
  have hqd : q^2 ∣ h := by rw [g.hh]; exact dvd_mul_left ..
  have lift (x) (hx : x ∈ X) (y) (hy : y ∈ X) (ht : tag x ≠ tag y)
      (h1 : red p x = red p y ↔ red p z = 0)
      (h2 : red (p^2) x = red (p^2) y ↔ red (p^2) z = 0)
      (hn : red q x ≠ red q y) : Realizes X tag z :=
    ⟨x,hx,y,hy,ht,match_order g.hp g.hq g.hc g.hh h1 h2 (iff_of_false hn hz)
      (iff_of_false (mt lesser hn) (mt (zero_low_of_square hqd) hz))⟩
  by_cases h1 : red p z = 0
  case neg =>
    have hp : Bounded (p*q*max p q) X (red p) := fun _ _ hu =>
      (capacity (show h = p*q*q*p by rw [g.hh]; ring) hu).trans
        (Nat.mul_le_mul_left _ (le_max_right ..))
    have hq : Bounded (p*q*max p q) X (red q) := fun _ _ hu =>
      (capacity (show h = p*q*p*q by rw [g.hh]; ring) hu).trans
        (Nat.mul_le_mul_left _ (le_max_left ..))
    obtain ⟨x,hx,y,hy,ht,hp',hq'⟩ := three_diff tag _ _ g.htags hp hq g.hsize
    exact lift x hx y hy ht (iff_of_false hp' h1)
      (iff_of_false (mt lesser hp') (mt (zero_low_of_square hpd) h1)) hq'
  by_cases h2 : red (p^2) z = 0
  · have hsize : q*p^2 < X.card :=
      (show q*p^2 ≤ 2*(p*q*max p q) by
        rw [show q*p^2 = p*q*p by ring]
        exact (Nat.mul_le_mul_left (p*q) (le_max_left p q)).trans
          (Nat.le_mul_of_pos_left _ (by decide))).trans_lt g.hsize
    obtain ⟨V,hv,hb,hv'⟩ := heavy_red hsize
    have ht : Bounded q V tag := fun T hs hh =>
      g.hcap T (hs.trans hv) hh (fun x hx y hy => hv' _ (hs hx) _ (hs hy))
    have hq : Bounded q V (red q) := by
      intro T hs hT
      apply capacity (show h = q*(p^2*q) by rw [g.hh]; ring)
      exact fun x hx y hy => (red_mul_iff (g.hc.pow_left 2) ..).mpr
        ⟨hv' _ (hs hx) _ (hs hy),hT x hx y hy⟩
    obtain ⟨x,hx,y,hy,hn,hq'⟩ := two_diff tag _ ht hq hb
    exact lift x (hv hx) y (hv hy) hn (iff_of_true (lesser (hv' _ hx _ hy)) h1)
      (iff_of_true (hv' _ hx _ hy) h2) hq'
  have hsize : 2*(q*max p q)*p < X.card := by
    rw [show 2*(q*max p q)*p = 2*(p*q*max p q) by ac_rfl]; exact g.hsize
  obtain ⟨V,hv,hb,hv'⟩ := heavy_red hsize
  have ht : Bounded (q*max p q) V tag := by
    intro T hs hh
    exact ((g.hcap.mono (hs.trans hv)).same_p g.hp
      (fun _ hx _ hy => hv' _ (hs hx) _ (hs hy)) hh).trans (Nat.mul_le_mul_left q (le_max_left ..))
  have hq : Bounded (q*max p q) V (red q) := by
    intro T hs hT
    rw [mul_comm q]
    refine (capacity (show h = p*q*(p*q) by rw [g.hh]; ring) ?_).trans
      (Nat.mul_le_mul_right q (le_max_left ..))
    exact fun x hx y hy => (red_mul_iff g.hc ..).mpr
      ⟨hv' _ (hs hx) _ (hs hy),hT x hx y hy⟩
  have hp : Bounded (q*max p q) V (red (p^2)) := by
    intro T hs ht
    exact (capacity (g.hh.trans (mul_comm ..)) ht).trans
      (by rw [pow_two]; exact Nat.mul_le_mul_left q (le_max_right ..))
  obtain ⟨x,hx,y,hy,hn,hp',hq'⟩ := three_diff tag _ _ ht hp hq hb
  exact lift x (hv hx) y (hv hy) hn (iff_of_true (hv' _ hx _ hy) h1)
    (iff_of_false hp' h2) hq'

end Independent.Case210
