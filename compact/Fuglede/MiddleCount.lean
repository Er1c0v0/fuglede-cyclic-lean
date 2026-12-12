module
public import Fuglede.CubicPosition

/-! Counts after retaining a fixed digit. A large descendant prevents
a positive, divisible choice at every digit value. -/
@[expose] public section
namespace Fuglede.Middle
open Independent Cofactor.Cubic FugledeCyclic Finset
variable {N q h i j d b c p : ℕ} [NeZero N] [NeZero q] [NeZero h]
variable {A B : Finset (ZMod N)}

def part (B : Finset (ZMod N)) (q d : ℕ) (t : ZMod q) : Finset (ZMod N) :=
  layer B q d (fun _ => t)

omit [NeZero h] [NeZero q] [NeZero N] in
theorem mem_part {x : ZMod N} {t : ZMod q} :
    x ∈ part B q d t ↔ x ∈ B ∧ digit q d x = t := mem_filter

omit [NeZero h] [NeZero N] in
theorem parts_sum (B : Finset (ZMod N)) (q d : ℕ) [NeZero q] :
    ∑ t, (part B q d t).card = B.card := by
  simpa only [zero_add,part] using layers_card B (j := d) (p := q) (fun _ => 0)

omit [NeZero h] in
theorem part_sum (hd : q^(d+1) ∣ N) (t : ZMod q) :
    (part B q d t).card =
      ∑ z : ZMod (q^d), (fiber B (q^(d+1)) (chosen (fun _ => t) z)).card := by
  have ht := layer_sum (A := B) hd (fun _ => t) (fun _ => 1)
  simp only [sum_const,nsmul_eq_mul,mul_one] at ht
  unfold part
  exact_mod_cast ht.symm

omit [NeZero h] in
theorem part_dvd (hd : q^(d+1) ∣ N)
    (hv : ∀ a, p ∣ (fiber B (q^(d+1)) a).card) (t : ZMod q) :
    p ∣ (part B q d t).card := by
  rw [part_sum hd]
  exact dvd_sum fun _ _ => hv _

omit [NeZero h] in
theorem part_mod (hd : q^(d+1) ∣ N)
    (hv : ∀ x y : ZMod N, red (q^d) x = red (q^d) y →
      (fiber B (q^(d+1)) x).card ≡ (fiber B (q^(d+1)) y).card [MOD p])
    (s t : ZMod q) : (part B q d s).card ≡ (part B q d t).card [MOD p] := by
  rw [part_sum hd,part_sum hd,←ZMod.natCast_eq_natCast_iff,Nat.cast_sum,Nat.cast_sum]
  exact sum_congr rfl fun z _ => (ZMod.natCast_eq_natCast_iff ..).mpr
    (hv _ _ ((chosen_red hd (fun _ => s) z).trans (chosen_red hd (fun _ => t) z).symm))

omit [NeZero h] in
theorem part_mod_dvd (hd : q^(d+1) ∣ N) (hpq : p.Coprime q) (hk : p ∣ B.card)
    (hv : ∀ x y : ZMod N, red (q^d) x = red (q^d) y →
      (fiber B (q^(d+1)) x).card ≡ (fiber B (q^(d+1)) y).card [MOD p])
    (t : ZMod q) : p ∣ (part B q d t).card := by
  have hm : B.card ≡ q * (part B q d t).card [MOD p] := by
    rw [←parts_sum B q d]
    have hu : ∑ _ : ZMod q, (part B q d t).card = q * (part B q d t).card := by
      rw [sum_const,card_univ,ZMod.card,smul_eq_mul]
    rw [← hu,←ZMod.natCast_eq_natCast_iff,Nat.cast_sum,Nat.cast_sum]
    exact sum_congr rfl fun s _ => (ZMod.natCast_eq_natCast_iff ..).mpr (part_mod hd hv s t)
  exact hpq.dvd_of_dvd_mul_left ((hm.dvd_iff dvd_rfl).mp hk)

omit [NeZero h] in
theorem empty_part_dvd (hd : q^(d+1) ∣ N)
    (hv : ∀ x y : ZMod N, red (q^d) x = red (q^d) y →
      (fiber B (q^(d+1)) x).card ≡ (fiber B (q^(d+1)) y).card [MOD p])
    {t : ZMod q} (hz : (part B q d t).card = 0) (x : ZMod N) :
    p ∣ (fiber B (q^(d+1)) x).card := by
  let f : ZMod (q^d) → ZMod q := fun _ => t
  have ht : layer B q d f = ∅ := card_eq_zero.mp hz
  have he := hv x (chosen f (red (q^d) x)) (chosen_red hd f _).symm
  rw [←layer_fiber hd,ht,filter_empty,card_empty] at he
  exact Nat.modEq_zero_iff_dvd.mp he

omit [NeZero N] [NeZero h] in
theorem part_must_miss (hk : B.card = c*q) (hij : d < j)
    (hbig : ∃ x, c < (fiber B (q^j) x).card)
    (hdv : ∀ t : ZMod q, c ∣ (part B q d t).card) :
    ∃ t : ZMod q, (part B q d t).card = 0 := by
  obtain ⟨x,hx⟩ := hbig
  have hsub : fiber B (q^j) x ⊆ part B q d (digit q d x) := by
    intro y hy
    obtain ⟨hy,hxy⟩ := mem_filter.mp hy
    exact mem_part.mpr ⟨hy,digit_eq (subred (pow_dvd_pow q hij) hxy)⟩
  by_contra! h
  have hs := sum_lt_sum (s := univ) (f := fun _ : ZMod q => c)
    (g := fun t => (part B q d t).card)
    (fun t _ => Nat.le_of_dvd (Nat.pos_of_ne_zero (h t)) (hdv t))
    ⟨_,mem_univ _,hx.trans_le (card_le_card hsub)⟩
  rw [parts_sum,hk,sum_const,card_univ,ZMod.card,smul_eq_mul,mul_comm q] at hs
  exact lt_irrefl _ hs

theorem part_nonempty (hq : q.Prime) (he : N = h*q^b) (hc : q.Coprime h)
    (hij : i+j+1=b) (hs : IsSpectralPair N A B)
    (hl : Link h q i j A B) (t : ZMod q) : (part B q j t).Nonempty := by
  obtain ⟨x,hx,y,hy,h0,h1,z,hz⟩ := hl
  have hd : q^(j+1) ∣ N := pow_dvd he (by omega)
  let f : ZMod (q^j) → ZMod q := fun _ => t
  let w := chosen (N := N) f (red (q^j) z)
  have hw : red (q^j) w = red (q^j) z := chosen_red hd f _
  have hdiv : q^j ∣ N := pow_dvd he (by omega)
  have : NeZero (q^j) := ⟨pow_ne_zero _ hq.ne_zero⟩
  by_contra hem
  have hem' : layer B q j f = ∅ := not_nonempty_iff_eq_empty.mp hem
  have hzero : fiber B (q^(j+1)) w = ∅ := by
    rw [show w = _ from rfl,←layer_fiber hd,hem',filter_empty]
  apply hz
  have hall (s : ZMod q) : gram h (fiber B (q^(j+1)) (child (q^j) z s)) x y = 0 := by
    rw [split_equal hq he hc hij hs hx hy h0 h1
      ((child_red hdiv z s).trans hw.symm),hzero,gram,sum_empty]
  unfold gram
  rw [←fiber_children (by rwa [←pow_succ] : q^j*q ∣ N) (pow_pos hq.pos _) z,←pow_succ]
  exact sum_eq_zero fun s _ => hall s

omit [NeZero h] in
theorem prefix_divides (_hq : q.Prime) (he : N = h*q^b) (hj : j ≤ b)
    (hd : d ≤ j) (hv : ∀ x, c ∣ (fiber B (q^j) x).card) :
    ∀ x, c ∣ (fiber B (q^d) x).card := by
  induction hd using Nat.decreasingInduction with
  | self => exact hv
  | of_succ t ht ih =>
    intro x
    have hdiv : q^t*q ∣ N := by rw [←pow_succ]; exact pow_dvd he (by omega)
    rw [←fiber_counts hdiv]
    exact dvd_sum fun _ _ => ih _

end Fuglede.Middle
