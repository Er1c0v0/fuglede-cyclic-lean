import Fuglede.Main
import FugledeCyclic.Subgroup

/-! Common complements under subgroup restriction and two consequences. -/
namespace Fuglede
open Finset Independent FugledeCyclic
variable {M N k m : ℕ} [NeZero M] [NeZero N]

/-- Restrict the same complement to the embedded subgroup of order M. -/
theorem restrict_common (he : N = k*M) (hc : Common N m) : Common M m := by
  let s : ZMod M → ZMod N := fun b => b.val
  have hm : M ∣ N := by rw [he]; exact dvd_mul_left ..
  have hs (b : ZMod M) : red M (s b) = b := by
    rw [show s b = (b.val : ZMod N) from rfl, red_cast hm, ZMod.natCast_zmod_val]
  have si : Function.Injective s := Function.LeftInverse.injective hs
  intro B
  obtain ⟨T,hT⟩ := hc (B.image s)
  refine ⟨lower M k 0 T, fun A ha hab => ?_⟩
  let f := up (M := M) N k
  let g := down (N := N) M k 0
  have fi : Function.Injective f := up_injective he
  have hgf (x : ZMod M) : g (f x) = x := by
    apply fi
    have hr : red k (f x) = red k (0 : ZMod N) := by
      rw [show f x = up N k x from rfl, red_up he, red_eq (show k ∣ N from ⟨M,he⟩),map_zero]
    exact (up_down he hr).trans (sub_zero _)
  have hp : IsSpectralPair N (A.image f) (B.image s) := by
    refine ⟨hab.1.image _,?_,?_⟩
    · rw [card_image_of_injective _ fi, card_image_of_injective _ si,hab.2.1]
    intro b hb d hd hbd
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hb
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hd
    rw [sum_image fi.injOn]
    simp only [f,char_up he,red_sub hm,hs]
    exact hab.2.2 _ hx _ hy (fun h => hbd (congrArg s h))
  have ht := hT _ ((card_image_of_injective _ fi).trans ha) hp
  have hb : Function.Bijective (fun z : (A.image f) × T => up N k (g z.1.val) + z.2.val) := by
    have hi : (fun z : (A.image f) × T => up N k (g z.1.val) + z.2.val) =
        (fun z : (A.image f) × T => z.1.val + z.2.val) := by
      funext z
      obtain ⟨x,_,hx⟩ := mem_image.mp z.1.property
      rw [← hx,hgf]
    rw [hi]; exact ht.bijective
  have hl := lower_tiles he g ht.1 hb 0
  have hj : (A.image f).image g = A := by
    rw [image_image]
    have h : g ∘ f = id := funext hgf
    rw [h, image_id]
  rwa [hj] at hl

/-- A single prime digit suffices under the stated coprimality condition. -/
theorem one_digit_iff {h r n c : ℕ} [NeZero h] [NeZero (h*r)] (hr : r.Prime)
    (hr2 : 2 < r) (hn : 0 < n) (hc : 0 < c) (he : N = h*r^n) (hh : r.Coprime h)
    (htest : ∀ u : ℕ, 0 < u → u ≤ c → r ∣ u → c.Coprime u) :
    Common (h*r) (c*r) ↔ Common N (c*r) := by
  refine ⟨Fuglede.transfer hr hr2 hn hc he hh htest, restrict_common (k := r^(n-1)) ?_⟩
  rw [he,show r^(n-1)*(h*r) = h*(r^(n-1)*r) by ac_rfl, ← pow_succ, Nat.sub_add_cancel hn]

/-- When the exponent of q is one, the two other exponents are unrestricted. -/
theorem single_middle {N p q r a n : ℕ} [NeZero N] (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hpq : p < q) (hqr : q < r) (hn : 0 < n)
    (he : N = p^a*q*r^n) : Common N (p*q*r) := by
  have : NeZero r := ⟨hr.ne_zero⟩
  have : NeZero (p^a*q) := ⟨(Nat.mul_pos (pow_pos hp.pos _) hq.pos).ne'⟩
  have : NeZero (p^a*q*r) := ⟨(Nat.mul_pos (NeZero.pos (p^a*q)) hr.pos).ne'⟩
  have hpr := (Nat.coprime_primes hp hr).mpr (hpq.trans hqr).ne
  have hqr' := (Nat.coprime_primes hq hr).mpr hqr.ne
  have hpq' := (Nat.coprime_primes hp hq).mpr hpq.ne
  apply Cofactor.Cubic.transfer_common hp hq hr hpq hqr he
    ((hpr.symm.pow_right _).mul_right hqr'.symm) hn
  intro B
  refine ⟨coreComplement _ p a (q*r) (pureZeroLevels _ p a B), fun A hk hs => ?_⟩
  exact hs.saturated_tiles hp (mul_assoc _ _ _) (hpq'.mul_right hpr)
    (by rw [hk, mul_assoc]; exact dvd_mul_left ..)

end Fuglede
