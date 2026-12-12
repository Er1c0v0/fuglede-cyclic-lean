import Fuglede.Main

/-! A spectral pair of size 30 in the cyclic group of order 4500.
The retained digit is the middle one in base 5. -/
open Finset FugledeCyclic Cofactor.Cubic
namespace Fuglede.Carry
abbrev IX := ZMod 6 × ZMod 5
def a (i : IX) : ZMod 4500 := ((i.1.val + 2130*i.2.val : ℕ) : ZMod 4500)
def b (i : IX) : ZMod 4500 := ((750*i.1.val + 180*i.2.val : ℕ) : ZMod 4500)
def A := univ.image a
def B := univ.image b

set_option maxRecDepth 5000
set_option maxHeartbeats 1500000

theorem a36 : ∀ i j : IX, red 36 (a i) = red 36 (a j) → i=j := by decide
theorem ai : Function.Injective a := fun i j h => a36 i j (congrArg (red 36) h)
theorem bi : ∀ i j : IX, b i = b j → i=j := by decide
theorem a6 : ∀ u t, red 6 (a (u,t)) = u := by decide
theorem a25 : ∀ (u : ZMod 6) (t : ZMod 5), red 25 (a (u,t)) =
    (u.val : ZMod 25) + (5:ℕ) • (t.val : ZMod 25) := by decide

theorem size : A.card = 30 ∧ B.card = 30 := by
  have ib : Function.Injective b := fun {i j} => bi i j
  simp only [A,B,card_image_of_injective _ ai,card_image_of_injective _ ib,
    card_univ, Fintype.card_prod, ZMod.card, IX]
  decide

/-- Factor the column inner products into characters of orders dividing 6, 25 and 5. -/
theorem identity (u v v' : ZMod 6) (t w w' : ZMod 5) :
    charPair 4500 (a (u,t)) (b (v,w) - b (v',w')) =
    charPair 6 u (v-v') *
      (charPair 25 (u.val : ZMod 25) ((w.val : ZMod 25) - w'.val) * charPair 5 t (w-w')) := by
  have hd6 : 6 ∣ 4500 := by decide
  have hd25 : 25 ∣ 4500 := by decide
  have h5 : 5 ∣ 25 := by decide
  let U : ZMod 4500 := (v.val : ZMod 4500) - v'.val
  let W : ZMod 4500 := (w.val : ZMod 4500) - w'.val
  have ed : b (v,w) - b (v',w') = (750:ℕ) • U + (180:ℕ) • W := by
    simp only [b, U,W,nsmul_eq_mul,Nat.cast_mul,Nat.cast_add]
    ring
  rw [ed,charPair_add,charPair_red (show 4500=750*6 by rfl),
    charPair_red (show 4500=180*25 by rfl),a6,a25]
  simp only [U,W,red_sub hd6,red_sub hd25,red_cast hd6,red_cast hd25,ZMod.natCast_zmod_val]
  rw [charPair_comm (N := 25) _ _,charPair_add]
  rw [charPair_red (show 25=5*5 by rfl)]
  simp only [red_sub h5, red_cast h5,ZMod.natCast_zmod_val]
  rw [charPair_comm (↑u.val : ZMod 25),charPair_comm t]

theorem pair : IsSpectralPair 4500 A B := by
  refine ⟨card_pos.mp (size.1.symm ▸ (show 0<30 by decide)),size.1.trans size.2.symm,?_⟩
  intro x hx y hy hne
  obtain ⟨⟨v,w⟩,_,rfl⟩ := mem_image.mp hx
  obtain ⟨⟨v',w'⟩,_,rfl⟩ := mem_image.mp hy
  rw [A,sum_image ai.injOn,Fintype.sum_prod_type]
  simp_rw [identity]
  by_cases hw : w=w'
  · subst w'
    have hv : v-v' ≠ 0 := sub_ne_zero.mpr fun h => hne (by rw [h])
    simp only [sub_self, charPair_zero,mul_one,sum_const,card_univ,ZMod.card,nsmul_eq_mul,
      ← mul_sum, charPair_sum _ hv,mul_zero]
  have hw' := sub_ne_zero.mpr hw
  simp only [← mul_sum, charPair_sum _ hw', mul_zero,sum_const_zero]

theorem b5 : ∀ i, red 5 (b i) = 0 := by decide
theorem b36 : ∀ i, red 36 (b i) * red 36 (a (0,1)) = 0 := by decide

/-- The rows 2130 and 0 give a cross term at (1,1). -/
theorem middle : Link 36 5 1 1 A B := by
  refine ⟨a (0,1),mem_image_of_mem _ (mem_univ _),a (0,0),mem_image_of_mem _ (mem_univ _),
     by decide,by decide,0,?_⟩
  have hb : fiber B (5^1) 0 = B := by
    apply filter_eq_self.mpr
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact b5 i
  rw [hb,gram]
  have he (x) (hx : x ∈ B) :
      charPair 36 (red 36 x) (red 36 (a (0,1)) - red 36 (a (0,0))) = 1 := by
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    rw [charPair_std,show red 36 (a (0,0)) = 0 by decide,sub_zero,b36]
    simp
  rw [sum_congr rfl he,sum_const,size.2]
  norm_num

theorem targets {F : ZMod 4500 → ZMod 180} (hf : Encodes 36 5 1 F) :
    F 1 + F 4 = 5 ∧ F 5 = 41 ∧ rowCode F 1 1 = 145 ∧ rowCode F 5 1 = 1 := by
  have h (x : ZMod 4500) (k : ZMod 180)
      (ha : red 36 k = red 36 x) (hb : red 5 k = digit 5 1 x) : F x = k := by
    have a1 := (red_eq_iff ..).mp ((hf x).1.trans ha.symm)
    have b1 := (red_eq_iff ..).mp ((hf x).2.trans hb.symm)
    have eq : red 180 (F x) = red 180 k :=
      (red_eq_iff ..).mpr ((Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 36 5)).mp
        ⟨a1,b1⟩)
    simpa [red] using eq
  unfold rowCode
  rw [h 1 145 (by decide) (by decide), h (1-1) 0 (by decide) (by decide),
      h 5 41 (by decide) (by decide), h (5-1) 40 (by decide) (by decide), h 4 40 (by decide) (by decide)]
  decide

theorem cols : ∀ (v : ZMod 6) (w : ZMod 5),
    colCode 180 36 5 1 (b (v,w)) = ((150*v.val + 36*w.val : ℕ) : ZMod 180) := by decide

theorem ac : ∀ (u : ZMod 6) (t : ZMod 5),
    red 36 (a (u,t)) = ((u.val+6*t.val : ℕ) : ZMod 36) := by decide

theorem digit25 (x : ZMod 4500) :
    digit 5 1 (red 25 x) = digit 5 1 x := by
  unfold digit red
  rw [ZMod.natCast_eq_natCast_iff,Nat.ModEq,ZMod.val_natCast]
  omega

theorem calc25 : ∀ (x : ZMod 25) (u : ZMod 6) (t : ZMod 5),
    digit 5 1 x - digit 5 1 (x - red 25 (a (u,t))) =
    t + if (red 5 x).val < u.val then 1 else 0 := by decide

/-- The borrow in subtracting u + 5t from g determines the new row. -/
theorem rows {F : ZMod 4500 → ZMod 180} (hf : Encodes 36 5 1 F)
    (g : ZMod 4500) (u : ZMod 6) (t : ZMod 5) :
    red 36 (rowCode F g (a (u,t))) = ((u.val+6*t.val : ℕ) : ZMod 36) ∧
    red 5 (rowCode F g (a (u,t))) = t + if (red 5 g).val < u.val then 1 else 0 := by
  have h5 : 5 ∣ 180 := by decide
  have h25 : 25 ∣ 4500 := by decide
  have h36 : 36 ∣ 180 := by decide
  constructor
  · rw [rowCode,red_sub h36,(hf _).1,(hf _).1,red_sub (by decide : 36 ∣ 4500),ac]
    abel
  · rw [rowCode,red_sub h5,(hf _).2,(hf _).2,← digit25,← digit25 (g-a (u,t)),
      red_sub h25,calc25,red_red (by decide : 5 ∣ 25)]

def T₀ := (univ : Finset (ZMod 180)).filter fun x => red 30 x = 0

def T := (univ : Finset (ZMod 4500)).filter fun x => red 6 x = 0 ∧ digit 5 1 x = 0

theorem t0_card : T₀.card = 6 := by decide

theorem residue_injective {F : ZMod 4500 → ZMod 180} (hf : Encodes 36 5 1 F)
    (g : ZMod 4500) (x : ZMod 4500) (hx : x ∈ A) (y : ZMod 4500) (hy : y ∈ A)
    (hxy : red 30 (rowCode F g x) = red 30 (rowCode F g y)) : x = y := by
  obtain ⟨⟨u,t⟩,_,rfl⟩ := mem_image.mp hx
  obtain ⟨⟨v,w⟩,_,rfl⟩ := mem_image.mp hy
  have h6 (s : ZMod 6) (z : ZMod 5) : red 6 (rowCode F g (a (s,z))) = s := by
    rw [← red_red (by decide : 6 ∣ 36), (rows hf g s z).1, ← ac, red_red (by decide : 6 ∣ 36)]
    exact a6 s z
  have huv := subred (by decide : 6 ∣ 30) hxy
  rw [h6,h6] at huv
  subst v
  have htw := subred (by decide : 5 ∣ 30) hxy
  rw [(rows hf g u t).2,(rows hf g u w).2] at htw
  rw [add_right_cancel htw]

/-- Every target gives a transversal modulo 30 with the very same complement. -/
theorem reduced_tiles {F : ZMod 4500 → ZMod 180} (hf : Encodes 36 5 1 F) (g : ZMod 4500) :
    Set.InjOn (rowCode F g) ↑A ∧ TilesWith 180 (A.image (rowCode F g)) T₀ := by
  have hi : Set.InjOn (rowCode F g) ↑A :=
    fun x hx y hy hxy => residue_injective hf g x hx y hy (congrArg (red 30) hxy)
  refine ⟨hi,tilesWith_of_card_inj ?_ ?_⟩
  · rw [card_image_of_injOn hi,size.1,t0_card]
  intro x hx y hy d hd e he hsum
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
  have ha := congrArg (ZMod.castHom (by decide : 30 ∣ 180) (ZMod 30)) hsum
  rw [map_add, map_add] at ha
  simp only [← red_eq (by decide : 30 ∣ 180), (mem_filter.mp hd).2,
    (mem_filter.mp he).2,add_zero] at ha
  rw [residue_injective hf g _ hu _ hv ha]

/-- An explicit translation set for the original spectral set. -/
theorem original_tiles : TilesWith 4500 A T := by
  obtain ⟨F,hF⟩ := encoder (N := 4500) (show 180 = 36*5 by decide)
    (by decide : Nat.Coprime 5 36) 1
  have ht := pull pair.1 (reduced_tiles hF)
  have he : (univ.filter fun x => F x ∈ T₀) = T := by
    ext x
    simp only [T, T₀, mem_filter,mem_univ,true_and]
    have h (z : ZMod 180) : red 30 z = 0 ↔ red 6 z = 0 ∧ red 5 z = 0 := by
      rw [show (0 : ZMod 30) = red 30 (0 : ZMod 180) by decide,
        show (0 : ZMod 6) = red 6 (0 : ZMod 180) by decide,
        show (0 : ZMod 5) = red 5 (0 : ZMod 180) by decide]
      exact Cofactor.red_mult (by decide : Nat.Coprime 6 5)
    rw [h, ← red_red (by decide : 6 ∣ 36), (hF x).1,red_red (by decide : 6 ∣ 36),(hF x).2]
  rwa [he] at ht

theorem frequencies :
    B.image (colCode 180 36 5 1) =
      (univ : Finset (ZMod 180)).filter (fun y => red 6 y = 0) := by
  rw [B,image_image]
  let f : IX → ZMod 180 := fun i => ((150*i.1.val + 36*i.2.val : ℕ) : ZMod 180)
  have hf : colCode 180 36 5 1 ∘ b = f := funext (fun ⟨v,w⟩ => cols v w)
  rw [hf]
  decide

theorem compare_digits : ∀ i j : ZMod 5,
    (∀ u : ZMod 6, (if i.val < u.val then (1 : ZMod 5) else 0) =
      (if j.val < u.val then 1 else 0)) → i = j := by decide

theorem row_sets {F : ZMod 4500 → ZMod 180} (hf : Encodes 36 5 1 F)
    (g h : ZMod 4500) :
    A.image (rowCode F g) = A.image (rowCode F h) ↔ red 5 g = red 5 h := by
  constructor
  · intro he
    apply compare_digits
    intro u
    have hm : rowCode F g (a (u,0)) ∈ A.image (rowCode F h) :=
      he ▸ mem_image_of_mem _ (show a (u,0) ∈ A from mem_image_of_mem _ (mem_univ _))
    obtain ⟨x,hx,hxg⟩ := mem_image.mp hm
    obtain ⟨⟨v,w⟩,_,rfl⟩ := mem_image.mp hx
    have h36 := congrArg (red 36) hxg
    rw [(rows hf h v w).1,(rows hf g u 0).1,← ac,← ac] at h36
    have hij := a36 (v,w) (u,0) h36
    rw [hij] at hxg
    have h5 := congrArg (red 5) hxg.symm
    simpa only [(rows hf g u 0).2,(rows hf h u 0).2,zero_add] using h5
  intro h5
  apply image_congr
  intro x hx
  obtain ⟨⟨u,t⟩,_,rfl⟩ := mem_image.mp hx
  have e : red 180 (rowCode F g (a (u,t))) = red 180 (rowCode F h (a (u,t))) := by
    apply (Cofactor.red_mult (by decide : Nat.Coprime 36 5)).mpr
    rw [(rows hf g u t).1,(rows hf h u t).1,(rows hf g u t).2,(rows hf h u t).2,h5]
    exact ⟨rfl,rfl⟩
  simpa [red] using e

theorem five_images {F : ZMod 4500 → ZMod 180} (hf : Encodes 36 5 1 F) :
    (univ.image (fun g => A.image (rowCode F g))).card = 5 := by
  let f := fun g => A.image (rowCode F g)
  let s : ZMod 5 → ZMod 4500 := fun i => i.val
  have hs (i : ZMod 5) : red 5 (s i) = i := by
    rw [show s i = (i.val : ZMod 4500) from rfl,red_cast (by decide : 5 ∣ 4500),
      ZMod.natCast_zmod_val]
  have hi : Function.Injective (f ∘ s) := by
    intro u v he
    have h := (row_sets hf (s u) (s v)).mp he
    rwa [hs,hs] at h
  have eq : univ.image f = univ.image (f ∘ s) := by
    apply Subset.antisymm
    · intro y hy
      obtain ⟨g,_,rfl⟩ := mem_image.mp hy
      exact mem_image.mpr ⟨red 5 g,mem_univ _,(row_sets hf _ _).mpr (hs _)⟩
    intro y hy
    obtain ⟨i,_,rfl⟩ := mem_image.mp hy
    exact mem_image_of_mem f (mem_univ (s i))
  change (univ.image f).card = 5
  rw [eq,card_image_of_injective _ hi,card_univ,ZMod.card]

end Fuglede.Carry
