module
public import Fuglede.MultiResidual
public import Fuglede.CofDominance

@[expose] public section
namespace Cofactor
open Independent FugledeCyclic Finset

variable {N p q r t d k : ℕ} [NeZero N] {A B S : Finset (ZMod N)} {w : ZMod N}

theorem capacity (g : Data N p q r t) (hs : IsSpectralPair N A B)
    (hk : A.card = p*q*r*t) (hS : S ⊆ A) (he : (p*q)^2 = k*d)
    (hf : ∀ x ∈ S, ∀ y ∈ S, red d x = red d y) : S.card ≤ r*k := by
  have : NeZero ((p*q)^2) := ⟨pow_ne_zero _ (Nat.mul_pos g.hp.pos g.hq.pos).ne'⟩
  have : NeZero d := ⟨right_ne_zero_of_mul (he ▸ NeZero.ne ((p*q)^2) : k*d ≠ 0)⟩
  have hd : d ∣ (p*q)^2 := by rw [he]; exact dvd_mul_left ..
  let U := S.image (red ((p*q)^2))
  have hU : U.card ≤ k := by
    apply OddReduction.capacity he
    intro x hx y hy
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
    rw [red_red hd,red_red hd,hf a ha b hb]
  let J := pureZeroLevels N r 2 B
  have hJ : J.card ≤ 1 := by
    by_contra! h
    have hv := (pow_dvd_pow r (show 2 ≤ J.card from h)).trans (pureZeroLevels_dvd g.hr g.rd B)
    rw [← hs.2.1,hk,mul_right_comm (p*q) r t,pow_two] at hv
    exact g.hr.coprime_iff_not_dvd.mp g.params.hrc (Nat.dvd_of_mul_dvd_mul_right g.hr.pos hv)
  let f : S → (J → Fin r) × U := fun x =>
    (digitCode g.hr.pos 2 J x.val.val,⟨red ((p*q)^2) x.val,mem_image_of_mem _ x.property⟩)
  have hi : Function.Injective f := by
    intro x y heq
    have hrem : x.val.val ≡ y.val.val [MOD (p*q)^2] :=
      (red_eq_iff ..).mp (congrArg (fun z : (J → Fin r) × U => z.2.val) heq)
    apply Subtype.ext
    by_contra hn
    obtain ⟨j,hj,hord⟩ := hs.sameFiber g.hr (g.eq.trans (mul_comm ..))
      (hS x.property) (hS y.property) hn hrem
    exact diff_digit g.hr (g.eq.trans (mul_comm ..)) g.params.hc
      (pureZeroLevels_subset r 2 B hj) hord
      (congrArg Fin.val (congrFun (congrArg Prod.fst heq) ⟨j,hj⟩))
  have hb := Fintype.card_le_of_injective f hi
  rw [Fintype.card_prod,Fintype.card_coe,Fintype.card_fun,Fintype.card_coe,
    Fintype.card_fin,Fintype.card_coe] at hb
  exact hb.trans (Nat.mul_le_mul (by simpa using Nat.pow_le_pow_right g.hr.pos hJ) hU)

theorem axis_cap (g : Data N p q r t) (hs : IsSpectralPair N A B)
    (hk : A.card = p*q*r*t) (w : ZMod N) : (fiber A (p*q) w).card ≤ p*q*r := by
  rw [mul_comm (p*q) r]
  exact capacity g hs hk (filter_subset ..) (pow_two _)
    (fun _ hx _ hy => (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)

theorem slice_cap (g : Data N p q r t) (hs : IsSpectralPair N A B)
    (hk : A.card = p*q*r*t) (hS : S ⊆ A)
    (h1 : ∀ x ∈ S, red p x = red p w)
    (h2 : ∀ x ∈ S, ∀ y ∈ S, red (q^2) x = red (q^2) y) : S.card ≤ p*r := by
  rw [mul_comm]
  apply capacity g hs hk hS (show (p*q)^2 = p*(p*q^2) by ring)
  intro x hx y hy
  exact (red_mult (g.pq.pow_right 2)).mpr
    ⟨(h1 _ hx).trans (h1 _ hy).symm,h2 x hx y hy⟩

omit [NeZero N] in
theorem Axes.outside (ha : Axes A p q r w) {x} (hx : x ∈ arm A r w) :
    red p x = red p w ∧ red q x = red q w := by
  obtain ⟨hx,hx'⟩ := mem_filter.mp hx
  obtain ⟨_,h2,h3⟩ := ha x hx
  exact ⟨h3.resolve_left hx',h2.resolve_right hx'⟩

omit [NeZero N] in
theorem cover (A : Finset (ZMod N)) (w : ZMod N) (g : Data N p q r t) :
    A.card ≤ (fiber A (p*q) w).card + (arm A p w).card + (arm A q w).card := by
  have hu : A ⊆ fiber A (p*q) w ∪ arm A p w ∪ arm A q w := by
    intro a h
    by_cases hq : red q a = red q w
    · by_cases hp : red p a = red p w
      · exact mem_union_left _ (mem_union_left _
          (mem_filter.mpr ⟨h,(red_mult g.pq).mpr ⟨hp,hq⟩⟩))
      exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨h,hp⟩))
    exact mem_union_right _ (mem_filter.mpr ⟨h,hq⟩)
  exact (card_le_card hu).trans ((card_union_le ..).trans
    (Nat.add_le_add_right (card_union_le ..) _))

theorem same_height (g : Data N p q r t) (hs : IsSpectralPair N A B)
    (hk : A.card = p*q*r*t) (ha : Axes A p q r w)
    (hq : (arm A q w).card ≤ (arm A r w).card) :
    ∃ a ∈ arm A p w, ∃ b ∈ arm A r w, red (q^2) a = red (q^2) b := by
  by_contra! hn
  let F := fiber A q w
  have hF : p*q*r < F.card := by
    have hp := card_pos.mpr (arm_nonempty (no_fixed g.rot hs (by rw [hk]; ac_rfl)) w)
    have ht := Nat.mul_le_mul_left (p*q*r) (show 2 ≤ t from g.ht)
    have hh := ha.bound
    have he := arm_card A q w
    unfold F
    omega
  have : NeZero q := ⟨g.hq.ne_zero⟩
  have : NeZero (q^2) := ⟨pow_ne_zero _ g.hq.ne_zero⟩
  let U := fiber univ q (red (q^2) w)
  let S := fun i => F.filter (fun x => red (q^2) x = i)
  have hd := dvd_pow_self q (by decide : 2 ≠ 0)
  have hsum : ∑ i ∈ U, (S i).card = F.card := by
    symm
    apply card_eq_sum_card_fiberwise
    intro x hx
    exact mem_filter.mpr ⟨mem_univ _,by rw [red_red hd,red_red hd]; exact (mem_filter.mp hx).2⟩
  have hu : U.card = q := box_size (pow_two q) _
  have bound (i) : (S i).card ≤ p*r := by
    have hS : S i ⊆ A := fun _ h => (mem_filter.mp (mem_filter.mp h).1).1
    have h2 (x) (hx : x ∈ S i) (y) (hy : y ∈ S i) : red (q^2) x = red (q^2) y :=
      (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
    by_cases h : ∀ a ∈ S i, red p a = red p w
    · exact slice_cap g hs hk hS h h2
    push Not at h
    obtain ⟨x,hx,hx'⟩ := h
    rw [mul_comm p r]
    apply slice_cap g.rev hs (by rw [hk]; ac_rfl) hS (w := w) _ h2
    intro y hy
    by_contra hy'
    exact hn _ (mem_filter.mpr ⟨hS hx,hx'⟩) _ (mem_filter.mpr ⟨hS hy,hy'⟩) (h2 x hx y hy)
  have hb := sum_le_sum (s := U) (fun i _ => bound i)
  rw [hsum,sum_const,hu,smul_eq_mul,show q*(p*r) = p*q*r by ac_rfl] at hb
  exact hF.not_ge hb

theorem diff_height (g : Data N p q r t) (hs : IsSpectralPair N A B)
    (hk : A.card = p*q*r*t) (ha : Axes A p q r w)
    (hp : (arm A p w).card ≤ (arm A r w).card)
    (hq : (arm A q w).card ≤ (arm A r w).card) :
    ∃ a ∈ arm A p w, ∃ b ∈ arm A r w, red (q^2) a ≠ red (q^2) b := by
  by_contra! hn
  obtain ⟨a,ha'⟩ := arm_nonempty (no_fixed g.rot hs (by rw [hk]; ac_rfl)) w
  have h1 : (arm A r w).card ≤ p*r :=
    slice_cap g hs hk (filter_subset ..) (w := w) (fun _ h => (ha.outside h).1)
      (fun _ hx _ hy => (hn _ ha' _ hx).symm.trans (hn _ ha' _ hy))
  have h0 := axis_cap g hs hk w
  have h2 := cover A w g
  have hl : 2*(p*r) < p*q*r := by
    rw [show p*q*r = q*(p*r) by ac_rfl]
    exact Nat.mul_lt_mul_of_pos_right g.oq (Nat.mul_pos g.hp.pos g.hr.pos)
  have ht := Nat.mul_le_mul_left (p*q*r) (show 2 ≤ t from g.ht)
  omega

theorem notlow_dominant (g : Data N p q r t) (hs : IsSpectralPair N A B)
    (hk : A.card = p*q*r*t) (ha : Axes A p q r w) : ¬ Low r A := by
  intro hl
  have h1 := low_small g hk hl w
  have h2 : arm A r w ⊆ fiber A (p*q) w := fun _ hx =>
    mem_filter.mpr ⟨(mem_filter.mp hx).1,(red_mult g.pq).mpr (ha.outside hx)⟩
  have h3 := (card_le_card h2).trans (axis_cap g hs hk w)
  have ht := Nat.mul_le_mul_left (p*q*r) (show 2 ≤ t from g.ht)
  omega
end Cofactor
