import Fuglede.MultiResidual

/-!
Two explicit examples. Only character sums, elementary finite-set results and
the public FugledeCyclic library are used, not the three-square theorem.
-/
namespace FugledeReferee.Examples

open Finset FugledeCyclic

variable {N s k : ℕ} [NeZero N] [NeZero s] [NeZero k]

def interval (N k : ℕ) : Finset (ZMod N) :=
  (range k).image (fun i : ℕ => (i : ZMod N))

def multiples (N s k : ℕ) : Finset (ZMod N) :=
  (range k).image (fun i : ℕ => (↑(s*i) : ZMod N))

omit [NeZero N] [NeZero s] in
theorem multiples_as_subgroup (h : N = s*k) :
    multiples N s k = (univ : Finset (ZMod k)).image (up N s) := by
  ext z
  constructor
  · intro hz
    obtain ⟨x,_,rfl⟩ := mem_image.mp hz
    exact mem_image.mpr ⟨(x : ZMod k),mem_univ _,up_cast h x⟩
  · intro hz
    obtain ⟨x,_,rfl⟩ := mem_image.mp hz
    exact mem_image.mpr ⟨x.val,mem_range.mpr (ZMod.val_lt x),rfl⟩

omit [NeZero s] in
theorem multiples_card (h : N = s*k) : (multiples N s k).card = k := by
  rw [multiples_as_subgroup h,card_image_of_injective _ (up_injective h),card_univ,ZMod.card]

omit [NeZero N] [NeZero k] in
theorem interval_card (h : k ≤ N) : (interval N k).card = k := by
  have hi : Set.InjOn (fun x : ℕ => (x : ZMod N)) ↑(range k) := by
    intro i hi j hj e
    have he := congrArg ZMod.val e
    rwa [ZMod.val_natCast_of_lt ((mem_range.mp hi).trans_le h),
      ZMod.val_natCast_of_lt ((mem_range.mp hj).trans_le h)] at he
  rw [interval,card_image_of_injOn hi,card_range]

omit [NeZero k] [NeZero s] in
theorem interval_inj (hd : s ∣ N) (h : k ≤ s) :
    Set.InjOn (red (N := N) s) ↑(interval N k) := by
  intro x hx y hy hxy
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
  rw [red_cast hd,red_cast hd] at hxy
  have he := congrArg ZMod.val hxy
  rw [ZMod.val_natCast_of_lt ((mem_range.mp hi).trans_le h),
    ZMod.val_natCast_of_lt ((mem_range.mp hj).trans_le h)] at he
  exact congrArg _ he

omit [NeZero s] in
theorem subgroup_spectral (h : N = s*k) (S : Finset (ZMod N)) (hc : S.card = k)
    (hi : Set.InjOn (red (N := N) k) ↑S) :
    IsSpectralPair N (multiples N s k) S := by
  have hd : k ∣ N := by rw [h]; exact dvd_mul_left ..
  refine ⟨card_pos.mp ((multiples_card h).symm ▸ NeZero.pos k),
    (multiples_card h).trans hc.symm, ?_⟩
  intro x hx y hy hne
  rw [multiples_as_subgroup h,sum_image (up_injective h).injOn]
  simp only [char_up h,red_sub hd]
  exact charPair_sum _ (sub_ne_zero.mpr (fun he => hne (hi hx hy he)))

omit [NeZero s] in
theorem subgroup_tile (h : N = s*k) :
    TilesWith N (multiples N s k) (interval N s) := by
  have hd : s ∣ N := ⟨k,h⟩
  refine tilesWith_of_card_inj ?_ ?_
  · rw [multiples_card h,interval_card (Nat.le_of_dvd (NeZero.pos N) hd),mul_comm,h]
  · intro x hx y hy a ha b hb he
    have zero (u : ZMod N) (hu : u ∈ multiples N s k) : red s u = 0 := by
      rw [multiples_as_subgroup h] at hu
      obtain ⟨i,_,rfl⟩ := mem_image.mp hu
      exact red_up h i
    have ht : red s (x+a) = red s (y+b) := congrArg (red s) he
    simp only [red_eq hd,map_add] at ht
    simp only [← red_eq hd,zero x hx,zero y hy,zero_add] at ht
    have hab := interval_inj hd le_rfl ha hb ht
    rw [hab] at he
    exact add_right_cancel he

def A12 : Finset (ZMod 12) := {0,1,6,7}
def B12 : Finset (ZMod 12) := {0,3,6,9}
def T12 : Finset (ZMod 12) := {0,2,4}

theorem spectral12 : IsSpectralPair 12 A12 B12 := by
  have hi : ∀ x ∈ A12, ∀ y ∈ A12, red 4 x = red 4 y → x = y := by decide
  rw [show B12 = multiples 12 3 4 by decide]
  exact (subgroup_spectral (s := 3) (k := 4) (by decide) A12 (by decide)
    (fun x hx y hy => hi x hx y hy)).symm

theorem tile12 : TilesWith 12 A12 T12 :=
  tilesWith_of_card_inj (by decide) (by decide)

theorem check12 :
    IsSpectralPair 12 A12 B12 ∧
    Function.Bijective (fun z : A12 × T12 => z.1.val + z.2.val) :=
  ⟨spectral12,tile12.bijective⟩

def A4500 : Finset (ZMod 4500) := multiples 4500 150 30
def B4500 : Finset (ZMod 4500) := interval 4500 30
def T4500 : Finset (ZMod 4500) := interval 4500 150

theorem spectral4500 : IsSpectralPair 4500 A4500 B4500 :=
  subgroup_spectral (s := 150) (k := 30) (by decide) B4500 (interval_card (by decide))
    (interval_inj (by decide) le_rfl)

theorem tile4500 : TilesWith 4500 A4500 T4500 :=
  subgroup_tile (s := 150) (k := 30) (by decide)

theorem image4500 : A4500.image (red 900) = ({0,150,300,450,600,750} : Finset (ZMod 900)) := by
  have he : A4500.image (red 900) = multiples 900 150 6 := by
    rw [A4500,multiples,multiples,image_image]
    have heq : (red 900 ∘ fun i : ℕ => (↑(150*i) : ZMod 4500)) =
        (fun i : ℕ => (↑(150*i) : ZMod 900)) :=
      funext fun _ => red_cast (by decide : 900 ∣ 4500) _
    rw [heq]
    apply Subset.antisymm
    · intro x hx
      obtain ⟨i,_,rfl⟩ := mem_image.mp hx
      refine mem_image.mpr ⟨i%6,mem_range.mpr (Nat.mod_lt _ (by decide)),?_⟩
      rw [ZMod.natCast_eq_natCast_iff]
      exact Nat.ModEq.mul_left' 150 (show i%6 ≡ i [MOD 6] by simp [Nat.ModEq])
    · apply image_mono
      exact range_mono (by decide)
  rw [he]
  decide

theorem check4500 :
    A4500.card = 30 ∧ B4500.card = 30 ∧ IsSpectralPair 4500 A4500 B4500 ∧
    T4500.card = 150 ∧ Function.Bijective (fun z : A4500 × T4500 => z.1.val + z.2.val) ∧
    (A4500.image (red 900)).card = 6 ∧ (B4500.image (red 900)).card = 30 ∧
    ¬ IsSpectralPair 900 (A4500.image (red 900)) (B4500.image (red 900)) := by
  have hA : (A4500.image (red 900)).card = 6 := by rw [image4500]; decide
  have hb : B4500.card = 30 := interval_card (by decide)
  have hB : (B4500.image (red 900)).card = 30 := by
    rw [B4500,card_image_of_injOn (interval_inj (by decide) (by decide)),interval_card (by decide)]
  exact ⟨multiples_card (s := 150) (k := 30) (by decide),hb,spectral4500,
    interval_card (by decide),tile4500.bijective,hA,hB,fun hs => by
      have h := hs.2.1
      rw [hA,hB] at h
      contradiction⟩

/-- A controlled comparison: in the subgroup of multiples of five, division
by five gives a different 900-point model from reduction modulo 900. -/
theorem divide_by_five :
    let X := multiples 900 30 30
    X.card = 30 ∧ X.image (up 4500 5) = A4500 ∧
    IsSpectralPair 900 X (B4500.image (red 900)) ∧ TilesWith 900 X (interval 900 30) := by
  intro X
  have hb : B4500.image (red 900) = interval 900 30 := by
    rw [B4500,interval,image_image,interval]
    have he : (red 900 ∘ fun i : ℕ => (i : ZMod 4500)) = (fun i : ℕ => (i : ZMod 900)) :=
      funext fun _ => red_cast (by decide : 900 ∣ 4500) _
    rw [he]
  rw [hb]
  refine ⟨multiples_card (s := 30) (k := 30) (by decide),?_,
    subgroup_spectral (s := 30) (k := 30) (by decide) _ (interval_card (by decide))
      (interval_inj (by decide) le_rfl),
    subgroup_tile (s := 30) (k := 30) (by decide)⟩
  change (multiples 900 30 30).image (up 4500 5) = multiples 4500 150 30
  rw [multiples,image_image,multiples]
  apply image_congr
  intro i _
  rw [Function.comp_apply, up_cast (by decide : 4500 = 5*900), ← mul_assoc]
  rfl

#check check12
#check image4500
#check check4500
#check divide_by_five
#print axioms check12
#print axioms image4500
#print axioms check4500
#print axioms divide_by_five
end FugledeReferee.Examples
