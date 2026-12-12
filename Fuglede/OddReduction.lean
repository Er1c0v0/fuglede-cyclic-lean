module
public import Fuglede.TwoSquares
public import FugledeCyclic.Unsigned

/-! Reduction modulo two, retaining the odd coordinates of a spectral pair. -/
@[expose] public section
namespace Independent.OddReduction
open Finset FugledeCyclic
variable {N M s t p a : ℕ} [NeZero N] [NeZero M] [NeZero s] [NeZero t]
variable {A B : Finset (ZMod N)} {X Y : Finset (ZMod M)}

omit [NeZero s] [NeZero t] in
theorem crt_exists (he : N = M*s) (hc : M.Coprime s)
    (x : ZMod M) (y : ZMod s) [NeZero s] :
    ∃ z : ZMod N, red M z = x ∧ red s z = y := by
  let z := Nat.chineseRemainder hc x.val y.val
  refine ⟨z.val,?_,?_⟩
  · rw [red_cast (show M ∣ N from ⟨_,he⟩)]
    exact ((ZMod.natCast_eq_natCast_iff ..).mpr z.property.1).trans (ZMod.natCast_zmod_val _)
  · rw [red_cast (show s ∣ N by rw [he]; exact dvd_mul_left ..)]
    exact ((ZMod.natCast_eq_natCast_iff ..).mpr z.property.2).trans (ZMod.natCast_zmod_val _)

omit [NeZero M] [NeZero s] [NeZero t] in
theorem crt_unique (he : N = M*s) (hc : M.Coprime s)
    {x y : ZMod N} (h1 : red M x = red M y) (h2 : red s x = red s y) : x = y := by
  have hh := (Nat.modEq_and_modEq_iff_modEq_mul hc).mp
    ⟨(red_eq_iff ..).mp h1,(red_eq_iff ..).mp h2⟩
  rwa [← he,← ZMod.natCast_eq_natCast_iff,ZMod.natCast_zmod_val,ZMod.natCast_zmod_val] at hh

omit [NeZero M] [NeZero s] [NeZero t] in
theorem order_decomp (he : N = M*s) (hc : M.Coprime s) (x : ZMod N) {d : ℕ} :
    addOrderOf x ∣ d ↔ addOrderOf (red M x) ∣ d ∧ addOrderOf (red s x) ∣ d := by
  have hd : M ∣ N := ⟨_,he⟩
  have hd' : s ∣ N := by rw [he]; exact dvd_mul_left ..
  constructor
  · intro h
    exact ⟨(order_red_dvd hd x).trans h,(order_red_dvd hd' x).trans h⟩
  · simp only [addOrderOf_dvd_iff_nsmul_eq_zero]
    rintro ⟨h1,h2⟩
    apply crt_unique he hc
    · simpa only [red_eq hd,map_nsmul,map_zero] using h1
    · simpa only [red_eq hd',map_nsmul,map_zero] using h2

omit [NeZero M] [NeZero s] [NeZero t] in
theorem order_same (he : N = M*s) (hc : M.Coprime s) {x y : ZMod N}
    (h1 : addOrderOf (red M x) = addOrderOf (red M y))
    (h2 : addOrderOf (red s x) = addOrderOf (red s y)) : addOrderOf x = addOrderOf y := by
  apply Nat.dvd_antisymm
  · rw [order_decomp he hc,h1,h2,←order_decomp he hc]
  · rw [order_decomp he hc,h1.symm,h2.symm,←order_decomp he hc]

def Covers (X Y : Finset (ZMod M)) : Prop :=
  ∀ x ∈ X, ∀ y ∈ X, ∀ z : ZMod M, z ≠ 0 → addOrderOf (x-y) = addOrderOf z →
    Twice M (coeff Y z)

omit [NeZero s] [NeZero t] in
theorem covered (he : N = M*2^a) (ha : 0 < a)
    (ho : ¬2 ∣ M) (hk : ¬2 ∣ A.card) (hs : IsSpectralPair N A B) :
    Covers (A.image (red M)) (B.image (red M)) := by
  have hc := (Nat.prime_two.coprime_iff_not_dvd.mpr ho).symm.pow_right a
  have hi := hs.symm.inj_coprime he hc (by
    rw [← hs.2.1]; exact (Nat.prime_two.coprime_iff_not_dvd.mpr hk).pow_left _)
  have hd : M ∣ N := ⟨_,he⟩
  rintro _ hx _ hy z hne horder
  obtain ⟨x,hx',rfl⟩ := mem_image.mp hx
  obtain ⟨y,hy',rfl⟩ := mem_image.mp hy
  have hxy : x ≠ y := by
    rintro rfl
    rw [sub_self,addOrderOf_zero] at horder
    exact hne (by simpa using (addOrderOf_dvd_iff_nsmul_eq_zero.mp (dvd_of_eq horder.symm)))
  obtain ⟨u,hu,hu'⟩ := crt_exists he hc z (red (2^a) (x-y))
  have hu0 : addOrderOf (x-y) = addOrderOf u := by
    apply order_same he hc
    · rwa [hu,red_sub hd]
    · rw [hu']
  have hz : ∑ b ∈ B, charPair N b u = 0 := by
    rw [charSum_zero_iff,←hu0,←charSum_zero_iff]
    exact hs.symm.2.2 _ hx' _ hy' hxy
  have ht := twice_mask he ho ha hz
  rw [hu] at ht
  rw [coeff,sum_image hi]
  exact ht

omit [NeZero s] [NeZero t] in
theorem whole_of_covered (ho : ¬2 ∣ M) (hd : s ∣ M) (hc : Covers X Y)
    (hh : ∀ z : ZMod M, ¬ addOrderOf z ∣ s →
      ∃ x ∈ X, ∃ y ∈ X, addOrderOf (x-y) = addOrderOf z) : Whole s Y := by
  let L : AddSubgroup (ZMod M) := {
    carrier := {u | s • u = 0}
    zero_mem' := smul_zero _
    add_mem' := fun {x y} hx hy => by
      change s • x = 0 at hx
      change s • y = 0 at hy
      change s • (x+y) = 0
      rw [smul_add,hx,hy,add_zero]
    neg_mem' := fun {x} hx => by
      change s • x = 0 at hx
      change s • (-x) = 0
      rw [smul_neg,hx,neg_zero] }
  have he (u : ZMod M) : u ∈ L ↔ addOrderOf u ∣ s := addOrderOf_dvd_iff_nsmul_eq_zero.symm
  have hp : PeriodDiff s Y ∅ := by
    intro z hz
    rw [coeff,coeff,sum_empty]
    apply binary_vanish ho Y L _ (mt (he z).mp hz)
    intro u hu
    obtain ⟨x,hx,y,hy,ho⟩ := hh u (mt (he u).mpr hu)
    exact hc _ hx _ hy u (fun e => hu (e.symm ▸ L.zero_mem)) ho
  intro x hx y hy
  exact (mem_sdiff.mp (hp.sdiff_dvd hd (mem_sdiff.mpr ⟨hx,notMem_empty _⟩) hy)).1

omit [NeZero s] [NeZero t] in
theorem inj_of_covered (ho : ¬2 ∣ M) (hd : s ∣ M) (hc : Covers X Y)
    (hk : Y.card = s)
    (hh : ∀ z : ZMod M, z ≠ 0 → addOrderOf z ∣ s →
      ∃ x ∈ X, ∃ y ∈ X, addOrderOf (x-y) = addOrderOf z) :
    Set.InjOn (red (N := M) s) ↑Y := by
  have : NeZero s := ⟨Nat.ne_of_gt (Nat.pos_of_dvd_of_pos hd (NeZero.pos M))⟩
  let u := (↑(M/s) : ZMod M)
  have hu : addOrderOf u = s := order_div hd
  apply injOn_of_card_image_eq
  suffices Y.image (red s) = univ by rw [this,card_univ,ZMod.card,hk]
  apply eq_univ_of_forall
  intro x
  by_contra hn
  let b := (x.val : ZMod M)
  have hem : fiber Y s b = ∅ := by
    apply eq_empty_of_forall_notMem
    intro y hy
    apply hn
    obtain ⟨hy,hy'⟩ := mem_filter.mp hy
    exact mem_image.mpr ⟨y,hy,by simpa only [b,red_cast hd,ZMod.natCast_zmod_val] using hy'⟩
  have ht := fiber_fourier (A := Y) hu b 0
  rw [hem,sum_empty,mul_zero,← add_sum_erase _ _ (mem_range.mpr (NeZero.pos s))] at ht
  simp only [zero_smul,zero_add,charPair_zero,one_mul,sum_const,nsmul_eq_mul,mul_one,hk] at ht
  apply not_twice_odd ho
  have htw : Twice M (∑ l ∈ (range s).erase 0, charPair M (-b) (l • u) * coeff Y (l • u)) := by
    rw [←sum_coe_sort]
    apply Twice.sum
    rintro ⟨l,hl⟩
    · have hn' : l • u ≠ 0 := by
        rw [ne_eq,← addOrderOf_dvd_iff_nsmul_eq_zero,hu]
        exact Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero (mem_erase.mp hl).1)
          (mem_range.mp (mem_erase.mp hl).2)
      have hd' : addOrderOf (l • u) ∣ s := by rw [addOrderOf_nsmul,hu]; exact Nat.div_dvd_of_dvd (Nat.gcd_dvd_left ..)
      obtain ⟨a,ha,c,hc',he⟩ := hh _ hn' hd'
      rw [mul_comm]
      exact (hc _ ha _ hc' _ hn' he).mul (char_mem _ _)
  obtain ⟨w,hw,he⟩ := htw
  simp only [coeff,nsmul_eq_mul] at he
  rw [he] at ht
  obtain ⟨k,hk⟩ := hd
  refine ⟨-w * (k : ℂ),mul_mem (neg_mem hw) (natCast_mem _ _),?_⟩
  rw [hk,Nat.cast_mul]
  linear_combination -(k : ℂ)*ht

end Independent.OddReduction
