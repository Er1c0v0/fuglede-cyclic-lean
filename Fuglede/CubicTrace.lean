module
public import Fuglede.MultiResidual

/-! Equality of the two off-diagonal energies in a pair of complementary
prefixes. The ambient exponent n is arbitrary. -/
@[expose] public section
namespace Cofactor.Cubic
open Independent FugledeCyclic Finset
open scoped ComplexOrder
variable {N h r n i j k : ℕ} [NeZero N] [NeZero h]
variable {A B U V : Finset (ZMod N)} {x y : ZMod N}

noncomputable def gram (h : ℕ) (V : Finset (ZMod N)) (x y : ZMod N) : ℂ :=
  ∑ b ∈ V, charPair h (red h b) (red h x - red h y)

/-- Prefix lengths i and j sum to n-1. -/
def Link (h r i j : ℕ) (A B : Finset (ZMod N)) : Prop :=
  ∃ x ∈ A, ∃ y ∈ A, red (r^i) x = red (r^i) y ∧
    red (r^(i+1)) x ≠ red (r^(i+1)) y ∧
    ∃ b : ZMod N, gram h (fiber B (r^j) b) x y ≠ 0

omit [NeZero N] [NeZero h] in
theorem subred {d e : ℕ} (hd : d ∣ e) (hxy : red e x = red e y) :
    red d x = red d y := (red_eq_iff ..).mpr (((red_eq_iff ..).mp hxy).of_dvd hd)

omit [NeZero N] [NeZero h] in
theorem prefix_mem {a : ZMod N} (hi : i ≤ k) (hx : x ∈ fiber A (r^k) a) :
    x ∈ fiber A (r^i) a :=
  mem_filter.mpr ⟨(mem_filter.mp hx).1,subred (pow_dvd_pow r hi) (mem_filter.mp hx).2⟩

theorem gram_piece (hr : r.Prime) (he : N = h*r^n) (hj : j ≤ n)
    (B : Finset (ZMod N)) (b x y : ZMod N) :
    piece B r n h j b (x-y) =
      if red (r^(n-j)) x = red (r^(n-j)) y then gram h (fiber B (r^j) b) x y else 0 := by
  simp only [piece,block_iff hr he hj,gram,charPair_red (he.trans (mul_comm ..)),
    red_sub (show h ∣ N from ⟨_,he⟩)]

omit [NeZero N] in
theorem gram_star (V : Finset (ZMod N)) (x y : ZMod N) :
    gram h V y x = star (gram h V x y) := by
  simp only [gram,star_sum,charPair_sub,star_mul,star_star]

omit [NeZero N] in
theorem energy_swap (U V : Finset (ZMod N)) :
    ∑ x ∈ U, ∑ y ∈ U, gram h V x y * gram h V y x =
      ∑ z ∈ V, ∑ w ∈ V, gram h U z w * gram h U w z := by
  let f := fun x y z w : ZMod N => charPair h (red h z-red h w) (red h x-red h y)
  have ex (S : Finset (ZMod N)) (x y : ZMod N) :
      gram h S x y * gram h S y x = ∑ z ∈ S, ∑ w ∈ S, f x y z w := by
    unfold gram
    rw [sum_mul]
    simp_rw [mul_sum]
    refine sum_congr rfl fun z _ => sum_congr rfl fun w _ => ?_
    simp only [f,charPair_std,← AddChar.map_add_eq_mul]
    congr 1
    ring
  simp only [ex]
  have swap (S T : Finset (ZMod N)) (a : ZMod N) :
      ∑ y ∈ S, ∑ z ∈ T, ∑ w ∈ T, f a y z w = ∑ z ∈ T, ∑ w ∈ T, ∑ y ∈ S, f a y z w := by
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_comm
  simp_rw [swap U V]
  rw [sum_comm]
  refine sum_congr rfl fun z _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun w _ => sum_congr rfl fun x _ => sum_congr rfl fun y _ =>
    charPair_comm ..

theorem same_energy (hr : r.Prime) (he : N = h*r^n) (hc : r.Coprime h)
    (hij : i+j+1=n) (hs : IsSpectralPair N A B) (a b : ZMod N)
    (x : ZMod N) (hx : x ∈ fiber A (r^i) a) :
    let V := fiber B (r^j) b
    ∑ y ∈ fiber A (r^i) a, (if red (r^(i+1)) x = red (r^(i+1)) y
      then gram h V x y * gram h V y x else 0) = (A.card : ℂ)*V.card := by
  intro V
  let f := fun y : ZMod N => piece B r n h j b (x-y)*piece B r n h j b (y-x)
  have hp := piece_mul hr he hc (by omega) hs.symm b j j
    ⟨x,(mem_filter.mp hx).1⟩ ⟨x,(mem_filter.mp hx).1⟩
  have h1 : ∑ y ∈ A, f y = (A.card : ℂ)*V.card := by
    rw [← sum_coe_sort A]
    rw [max_self,sub_self] at hp
    simpa only [piece,smul_zero,↓reduceIte,charPair_zero,sum_const,nsmul_eq_mul,mul_one,V,f] using hp
  have ht (y) : f y = if red (r^(i+1)) x = red (r^(i+1)) y
      then gram h V x y * gram h V y x else 0 := by
    unfold f
    rw [gram_piece hr he (by omega),gram_piece hr he (by omega),show n-j=i+1 by omega]
    by_cases e : red (r^(i+1)) x = red (r^(i+1)) y
    · simp only [e,↓reduceIte,V]
    simp only [e,↓reduceIte,zero_mul]
  simp_rw [← ht]
  rw [← h1]
  apply sum_subset (filter_subset ..)
  intro y hy hn
  rw [ht,ite_eq_right]
  intro hy'
  exact hn (mem_filter.mpr ⟨hy,(subred (pow_dvd_pow r (Nat.le_succ i)) hy').symm.trans
    (mem_filter.mp hx).2⟩)

theorem energy_split (hr : r.Prime) (he : N = h*r^n) (hc : r.Coprime h)
    (hij : i+j+1=n) (hs : IsSpectralPair N A B) (a b : ZMod N) :
    let U := fiber A (r^i) a
    let V := fiber B (r^j) b
    ∑ x ∈ U, ∑ y ∈ U, gram h V x y * gram h V y x =
      (U.card : ℂ) * (A.card* (V.card : ℂ)) +
      ∑ x ∈ U, ∑ y ∈ U, (if red (r^(i+1)) x = red (r^(i+1)) y
        then 0 else gram h V x y * gram h V y x) := by
  intro U V
  rw [← nsmul_eq_mul,← sum_const,← sum_add_distrib]
  refine sum_congr rfl fun x hx => ?_
  rw [← same_energy hr he hc hij hs a b x hx,← sum_add_distrib]
  refine sum_congr rfl fun y _ => ?_
  split <;> simp [V]

theorem Link.flip (hr : r.Prime) (he : N = h*r^n) (hc : r.Coprime h)
    (hij : i+j+1=n) (hs : IsSpectralPair N A B) (hl : Link h r i j A B) :
    Link h r j i B A := by
  obtain ⟨x,hx,y,hy,hxy,hne,b,hb⟩ := hl
  let U := fiber A (r^i) x
  let V := fiber B (r^j) b
  have hu : x ∈ U := mem_filter.mpr ⟨hx,rfl⟩
  have hv : y ∈ U := mem_filter.mpr ⟨hy,hxy.symm⟩
  by_contra hn
  have hz (z) (hz : z ∈ V) (w) (hw : w ∈ V) :
      (if red (r^(j+1)) z = red (r^(j+1)) w
        then 0 else gram h U z w * gram h U w z) = 0 := by
    split
    · rfl
    next hh =>
      have h0 : gram h U z w = 0 := by
        by_contra hh'
        exact hn ⟨z,(mem_filter.mp hz).1,w,(mem_filter.mp hw).1,
          (mem_filter.mp hz).2.trans (mem_filter.mp hw).2.symm,hh,x,hh'⟩
      rw [h0,zero_mul]
  have ht := energy_swap (h := h) U V
  rw [energy_split hr he hc hij hs x b,
    energy_split hr he hc (show j+i+1=n by omega) hs.symm b x] at ht
  have hzero : ∑ z ∈ V, ∑ w ∈ V, (if red (r^(j+1)) z = red (r^(j+1)) w
      then 0 else gram h U z w * gram h U w z) = 0 :=
    sum_eq_zero fun z hz' => sum_eq_zero fun w hw' => hz z hz' w hw'
  rw [hzero,add_zero,← hs.2.1,show (V.card : ℂ)*(A.card*(U.card : ℂ)) =
    (U.card : ℂ)*(A.card*(V.card : ℂ)) by ring] at ht
  have hnn (z w : ZMod N) : 0 ≤ (if red (r^(i+1)) z = red (r^(i+1)) w
      then 0 else gram h V z w * gram h V w z) := by
    rw [gram_star V z w]
    split
    · exact le_rfl
    exact mul_star_self_nonneg _
  have hf := (sum_eq_zero_iff_of_nonneg
      (fun z _ => sum_nonneg fun w _ => hnn z w)).mp (add_eq_left.mp ht) x hu
  have hh := (sum_eq_zero_iff_of_nonneg (fun w _ => hnn x w)).mp hf y hv
  rw [ite_eq_right hne,gram_star V x y,mul_eq_zero,star_eq_zero,or_self] at hh
  exact hb hh
end Cofactor.Cubic
