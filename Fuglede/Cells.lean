module
public import Fuglede.SmallLines

/-! The cardinality of a cell on the two lower coordinates, and a
point belonging to every row label when that cardinality is not a p-multiple. -/
@[expose] public section
namespace Independent.Sizes
open Finset FugledeCyclic OddReduction
variable {N h c p q r t d : ℕ} [NeZero N] [NeZero h] [NeZero r] {A B : Finset (ZMod N)}
variable {X Y : ZMod r → Finset (ZMod h)}

omit [NeZero r] [NeZero h] in
theorem cell_count (hd : d ∣ N)
    (hf : ∀ z : ZMod N, z ≠ 0 → addOrderOf z ∣ d → (∑ x ∈ A, charPair N x z) = 0)
    (b : ZMod N) : d * (fiber A d b).card = A.card := by
  have hp := Nat.pos_of_dvd_of_pos hd (NeZero.pos N)
  let u := (↑(N/d) : ZMod N)
  have hu : addOrderOf u = d := order_div hd
  have hh := fiber_fourier (A := A) hu b 0
  rw [sum_eq_single_of_mem 0 (mem_range.mpr hp)] at hh
  · simp only [zero_smul,zero_add,charPair_zero,one_mul,sum_const,nsmul_eq_mul,mul_one] at hh
    exact_mod_cast hh
  intro n hn hn0
  have hne : n • u ≠ 0 := by
    rw [ne_eq,← addOrderOf_dvd_iff_nsmul_eq_zero,hu]
    exact Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hn0) (mem_range.mp hn)
  have hv : addOrderOf (n • u) ∣ d := by
    rw [addOrderOf_nsmul,hu]; exact Nat.div_dvd_of_dvd (Nat.gcd_dvd_left ..)
  rw [zero_add,hf _ hne hv,mul_zero]

omit [NeZero r] [NeZero h] in
theorem col_difference (u : Parameters h c r) (he : N = h*r^2)
    (hs : IsSpectralPair N A B) {w : ZMod N} {i : ZMod r}
    {x y : ZMod h} (hx : x ∈ cols h B w i) (hy : y ∈ cols h B w i)
    {z : ZMod N} (hz : z ≠ 0) (ho : addOrderOf (x-y) = addOrderOf z) :
    ∑ a ∈ A, charPair N a z = 0 := by
  have : NeZero h := ⟨left_ne_zero_of_mul (he ▸ NeZero.ne N : h*r^2 ≠ 0)⟩
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
  obtain ⟨ha,ha'⟩ := mem_filter.mp ha
  obtain ⟨hb,hb'⟩ := mem_filter.mp hb
  have hne : a ≠ b := by
    rintro rfl
    rw [sub_self,addOrderOf_zero] at ho
    exact hz (by simpa using addOrderOf_dvd_iff_nsmul_eq_zero.mp (dvd_of_eq ho.symm))
  have hv := unphase_exact u.hr he u.hc hs.symm ha hb hne (ha'.trans hb'.symm)
  rwa [charSum_zero_iff,scaled_order (he.trans (mul_comm ..)),red_sub (show h ∣ N from ⟨_,he⟩),
    ho,←charSum_zero_iff] at hv

omit [NeZero h] [NeZero r] in
theorem joint_low (g : Axes p q r t) (hh : h = (p*q)^2) (he : N = h*r^2)
    (hs : IsSpectralPair N A B) (hk : A.card = p*q*t*r) (w : ZMod N)
    (hw : ∀ i j : ZMod r, Whole (p^2*q) (cols h B w i \ cols h B w j))
    (hn : ¬AvoidDiff (cols h B w (r := r)) p) (a : ZMod N) :
    (fiber A (p*q) a).card = t*r := by
  have : NeZero h := ⟨left_ne_zero_of_mul (he ▸ NeZero.ne N : h*r^2 ≠ 0)⟩
  unfold AvoidDiff at hn
  push Not at hn
  obtain ⟨i,j,x,hx,y,hy,hxy⟩ := hn
  have hdx : h = q*(p^2*q) := by rw [hh]; ring
  have hdv : p^2*q ∣ h := by rw [hdx]; exact dvd_mul_left ..
  have hz : red (p^2*q) ((↑(p^2*q) : ZMod h)+x) = red (p^2*q) x := by
    simp only [red_eq hdv,map_add,map_natCast,ZMod.natCast_self,zero_add]
  have hx' := (mem_sdiff.mp hx).1
  have hy' := (mem_sdiff.mp hy).1
  have hz' := (mem_sdiff.mp (hw i j x hx _ hz)).1
  have ho : addOrderOf ((↑(p^2*q) : ZMod h)+x-y) = p*q := by
    rw [show (↑(p^2*q) : ZMod h)+x-y = (x-y)+(↑(p^2*q) : ZMod h) by abel]
    rw [(AddCommute.all _ _).addOrderOf_add_eq_mul_addOrderOf_of_coprime, hxy,step_order hdx]
    rw [hxy,step_order hdx]
    exact g.cop
  have hd : p*q ∣ N := by
    rw [he,hh,pow_two]
    exact dvd_mul_of_dvd_left (dvd_mul_right ..) _
  have hf (z : ZMod N) (hne : z ≠ 0) (hd' : addOrderOf z ∣ p*q) :
      ∑ b ∈ A, charPair N b z = 0 := by
    obtain ⟨a,b,ha,hb,hab⟩ := Nat.dvd_mul.mp hd'
    rcases (Nat.dvd_prime g.hp).mp ha with h1|h1 <;>
      rcases (Nat.dvd_prime g.hq).mp hb with h2|h2
    · exact (hne (by simpa using addOrderOf_dvd_iff_nsmul_eq_zero.mp (show addOrderOf z ∣ 1 by rw [←hab,h1,h2,one_mul]))).elim
    · exact col_difference (g.params hh) he hs hz' hx' hne
        (by rw [add_sub_cancel_right,step_order hdx,←hab,h1,h2,one_mul])
    · exact col_difference (g.params hh) he hs hx' hy' hne (by rw [hxy,←hab,h1,h2,mul_one])
    · exact col_difference (g.params hh) he hs hz' hy' hne (by rw [ho,←hab,h1,h2])
  have heq := cell_count hd hf a
  rw [hk,mul_assoc (p*q)] at heq
  exact Nat.eq_of_mul_eq_mul_left (Nat.mul_pos g.hp.pos g.hq.pos) heq

theorem row_count (hd : d ∣ h) (hn : h ∣ N) (hr : r ∣ N)
    (hi : ∀ a, Set.InjOn (red (N := N) h) ↑(fiber A r a)) (v : ZMod h) :
    (fiber A d (v.val : ZMod N)).card =
      ∑ i : ZMod r, (sectionAt d (rows h A i) v).card := by
  rw [card_eq_sum_card_fiberwise (f := red r) (t := univ) (by intro _ _; simp)]
  apply sum_congr rfl
  intro i _
  rw [sectionAt,rows,filter_image,card_image_of_injOn ((hi _).mono (by exact_mod_cast filter_subset ..))]
  congr 1
  ext z
  simp only [fiber,mem_filter,red_red hd,red_cast (hd.trans hn),red_cast hr,ZMod.natCast_zmod_val,show (v.val : ZMod d) = red d v from rfl]
  tauto

theorem common_point {s : ℕ} (he : h = p*s) (hd : d ∣ s)
    (hx : ∀ i j, Whole s (X i \ X j)) (a : ZMod h)
    (hn : ¬p ∣ ∑ i : ZMod r, (sectionAt d (X i) a).card) :
    ∃ z : ZMod h, red d z = red d a ∧ ∀ j, z ∈ X j := by
  by_contra! hm
  apply hn
  apply dvd_sum
  intro i _
  apply Whole.dvd he
  intro x hx' y hy
  obtain ⟨hxi,hxa⟩ := mem_filter.mp hx'
  obtain ⟨j,hj⟩ := hm x hxa
  have hv := hx i j x (mem_sdiff.mpr ⟨hxi,hj⟩) y hy
  exact mem_filter.mpr ⟨(mem_sdiff.mp hv).1,((red_eq_iff ..).mpr
    (((red_eq_iff ..).mp hy).of_dvd hd)).trans hxa⟩

end Independent.Sizes
