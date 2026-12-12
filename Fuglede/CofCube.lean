module
public import Fuglede.MultiResidual
public import Fuglede.CofBase

@[expose] public section
namespace Cofactor
open Independent FugledeCyclic Finset
variable {N p q r t h : ℕ} [NeZero N] {A B : Finset (ZMod N)}

def Meets (A : Finset (ZMod N)) (p q r : ℕ) : Prop :=
  ∃ x ∈ A, ∃ y ∈ A, red p x ≠ red p y ∧ red q x ≠ red q y ∧ red r x ≠ red r y

def ZeroAt (A : Finset (ZMod N)) (d : ℕ) : Prop :=
  ∀ z : ZMod N, addOrderOf z = d → coeff A z = 0

theorem zero_same {x y : ZMod N} {d : ℕ} (hs : IsSpectralPair N A B)
    (hx : x ∈ A) (hy : y ∈ A) (hne : x ≠ y) (ho : addOrderOf (x-y) = d) : ZeroAt B d := by
  intro z hz
  unfold coeff
  rw [charSum_zero_iff,hz,← ho,← charSum_zero_iff]
  exact hs.symm.2.2 _ hx _ hy hne

theorem full (g : Data N p q r t) (hs : IsSpectralPair N A B) (hm : Meets A p q r) :
    ZeroAt B N := by
  obtain ⟨x,hx,y,hy,hp,hq,hr⟩ := hm
  apply zero_same hs hx hy (fun e => hp (congrArg _ e))
  have aux {s} (hd : s ∣ N) (ha : s.Prime) (h : red s x ≠ red s y) :
      (x-y).val.Coprime s := by
    apply Nat.Coprime.symm
    rw [ha.coprime_iff_not_dvd,← ZMod.natCast_eq_zero_iff,← red,red_sub hd]
    exact sub_ne_zero.mpr h
  have hh : (x-y).val.Coprime N := by
    conv => rhs; rw [g.he]
    exact (((aux g.rot.rd1 g.hp hp).mul_right (aux g.rot.rot.rd1 g.hq hq)).mul_right
      (aux g.rd1 g.hr hr)).pow_right _
  have ho := ZMod.addOrderOf_coe (x-y).val (NeZero.ne N)
  rwa [ZMod.natCast_zmod_val,hh.symm.gcd_eq_one,Nat.div_one] at ho

omit [NeZero N] in
theorem proper (g : Data N p q r t) {d : ℕ} (hd : d ∣ N) (hne : d ≠ N) :
    d ∣ p*(q*r)^2 ∨ d ∣ q*(r*p)^2 ∨ d ∣ r*(p*q)^2 := by
  obtain ⟨l,hl⟩ := hd
  obtain ⟨s,hs,hsl⟩ := Nat.exists_prime_and_dvd (show l ≠ 1 by
    rintro rfl; rw [mul_one] at hl; exact hne hl.symm)
  have hs' : s ∣ (p*q*r)^2 := by rw [← g.he,hl]; exact dvd_mul_of_dvd_right hsl _
  have ht : s*d ∣ N := by rw [hl,mul_comm s d]; exact Nat.mul_dvd_mul_left _ hsl
  rcases hs.dvd_mul.mp (hs.dvd_of_dvd_pow hs') with h | h
  · rcases hs.dvd_mul.mp h with ha|ha
    · rw [(Nat.prime_dvd_prime_iff_eq hs g.hp).mp ha,show N = p*(p*(q*r)^2) by rw [g.he]; ring] at ht
      exact Or.inl (Nat.dvd_of_mul_dvd_mul_left g.hp.pos ht)
    · rw [(Nat.prime_dvd_prime_iff_eq hs g.hq).mp ha,show N = q*(q*(r*p)^2) by rw [g.he]; ring] at ht
      exact Or.inr (Or.inl (Nat.dvd_of_mul_dvd_mul_left g.hq.pos ht))
  · rw [(Nat.prime_dvd_prime_iff_eq hs g.hr).mp h,show N = r*(r*(p*q)^2) by rw [g.he]; ring] at ht
    exact Or.inr (Or.inr (Nat.dvd_of_mul_dvd_mul_left g.hr.pos ht))

theorem neg_shift {d : ℕ} (hd : d ∣ N) {z u : ZMod N} (hu : red d u = 0)
    (hz : addOrderOf z ∣ d) (x : ZMod N) : charPair N (-(x+u)) z = charPair N (-x) z := by
  apply eq_char_of_red hz
  simp only [red_eq hd,map_neg,map_add] at hu ⊢
  rw [hu,add_zero]

theorem cube (g : Data N p q r t) (ha : ZeroAt A N)
    {u v w : ZMod N} (hu : red (p*(q*r)^2) u = 0) (hv : red (q*(r*p)^2) v = 0)
    (hw : red (r*(p*q)^2) w = 0) (x : ZMod N) :
    let M := fun a => mark A a - mark A (a+w)
    M x - M (x+u) = M (x+v) - M (x+v+u) := by
  have inv (a) : mark A a = ∑ z, charPair N (-a) z * coeff A z := (coeff_inverse A a).symm
  dsimp only
  simp only [inv,← sum_sub_distrib]
  refine sum_congr rfl fun z _ => ?_
  by_cases h : addOrderOf z = N
  · simp only [ha _ h,mul_zero,sub_zero]
  rcases proper g (order_dvd_N z) h with h|h|h
  · have H := neg_shift (show p*(q*r)^2 ∣ N from ⟨p,by rw [g.he]; ring⟩) hu h
    rw [add_right_comm x u w,add_right_comm (x+v) u w,H,H,H,H,sub_self,sub_self]
  · have H := neg_shift (show q*(r*p)^2 ∣ N from ⟨q,by rw [g.he]; ring⟩) hv h
    rw [add_right_comm x v w,add_right_comm x v u,add_right_comm (x+u) v w,H,H,H,H]
  · have H := neg_shift (show r*(p*q)^2 ∣ N from ⟨r,by rw [g.he]; ring⟩) hw h
    simp only [H,sub_self]

theorem thin (g : Data N p q r t) (hs : IsSpectralPair N A B) (hn : ¬Low r B) :
    ∀ x ∈ A, ∀ y ∈ A, addOrderOf (x-y) ≠ r := by
  intro x hx y hy ho
  have hne : x ≠ y := by
    rintro rfl; rw [sub_self,addOrderOf_zero] at ho; exact g.hr.ne_one ho.symm
  apply hn
  exact (pureZero_iff g.rd (mem_Icc.mpr (by decide : 1 ≤ 1 ∧ 1 ≤ 2))
    (ho.trans (pow_one _).symm)).mpr (hs.symm.2.2 _ hx _ hy hne)

theorem cube_period (g : Data N p q r t) (hs : IsSpectralPair N A B)
    (ha : ZeroAt A N) (hp : ¬Low p B) (hq : ¬Low q B) : Whole (r*(p*q)^2) A := by
  have : NeZero r := ⟨g.hr.ne_zero⟩
  let X : ZMod r → Finset (ZMod N) := fun _ => A
  have hap : Avoid X p := fun _ => thin g.rot hs hp
  have haq : Avoid X q := fun _ => thin g.rot.rot hs hq
  have he1 : N = p*(p*(q*r)^2) := by rw [g.he]; ring
  have he2 : N = q*(q*(r*p)^2) := by rw [g.he]; ring
  have he3 : N = r*(r*(p*q)^2) := by rw [g.he]; ring
  have hd2 : q*(r*p)^2 ∣ N := by rw [he2]; exact dvd_mul_left ..
  have hd3 : r*(p*q)^2 ∣ N := by rw [he3]; exact dvd_mul_left ..
  intro x hx y hxy
  let w := y-x
  have hw : red (r*(p*q)^2) w = 0 := (red_sub hd3 ..).trans (sub_eq_zero.mpr hxy)
  have hw' : x+w = y := add_sub_cancel ..
  obtain ⟨u,_,hu,hu'⟩ := spare_shift g.hp g.op he1 hap 0 x
  obtain ⟨v,hv,hv',hv''⟩ := spare_shift g.hq g.oq he2 haq 0 (x+u+w)
  have hnv : x+v ∉ A := by
    intro ht
    have hz : red (q*(r*p)^2) (x+v) = red (q*(r*p)^2) x := by
      rw [red_eq hd2,map_add,← red_eq hd2,← red_eq hd2,hv',add_zero]
    exact hv (add_left_cancel ((haq.inj g.hq he2 0 ht hx hz).trans (add_zero x).symm))
  change x+u ∉ A at hu'
  change x+u+w+v ∉ A at hv''
  have H := congrArg Complex.re (cube g ha hu hv' hw x)
  dsimp only at H
  rw [hw',add_right_comm x v u,add_right_comm (x+u) v w] at H
  by_contra hy
  have hpos : 0 < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  simp only [mark,hx,hy,hu',hnv,hv'',↓reduceIte,Complex.sub_re,Complex.zero_re] at H
  split_ifs at H <;> simp only [Complex.natCast_re,Complex.zero_re] at H <;> linarith

theorem full_both (g : Data N p q r t) (hs : IsSpectralPair N A B)
    (hk : A.card = p*q*r*t) (ha : ZeroAt A N) (hb : ZeroAt B N) : False := by
  have aux {p q r} (g : Data N p q r t) (hk : A.card = p*q*r*t)
      (hp : Low p A) (hq : Low q A) : False :=
    whole_excluded g hs hk (cube_period g hs ha
      (not_two_low g.rot hs (by rw [hk]; ac_rfl) hp)
      (not_two_low g.rot.rot hs (by rw [hk]; ac_rfl) hq))
  have aux' {p q r} (g : Data N p q r t) (hk : A.card = p*q*r*t)
      (hp : ¬Low p A) (hq : ¬Low q A) : False :=
    whole_excluded g hs.symm (hs.2.1.symm.trans hk) (cube_period g hs.symm hb hp hq)
  by_cases hp : Low p A
  · by_cases hq : Low q A
    · exact aux g hk hp hq
    by_cases hr : Low r A
    · exact aux g.rot.rot (by rw [hk]; ac_rfl) hr hp
    exact aux' g.rot (by rw [hk]; ac_rfl) hq hr
  by_cases hq : Low q A
  · by_cases hr : Low r A
    · exact aux g.rot (by rw [hk]; ac_rfl) hq hr
    exact aux' g.rot.rot (by rw [hk]; ac_rfl) hr hp
  exact aux' g hk hp hq
end Cofactor
