module
public import Fuglede.AllPrimes

/-! Common complements from a projection or a saturated factor. -/
@[expose] public section
namespace Independent
open Finset FugledeCyclic

variable {N h s p q r m : ℕ} [NeZero N] [NeZero h]

omit [NeZero h] in
theorem Common.tiles {A B : Finset (ZMod N)} (ht : Common N m)
    (hk : A.card = m) (hs : IsSpectralPair N A B) : Tiles N A := by
  obtain ⟨T,hT⟩ := ht B
  exact ⟨T,hT _ hk hs⟩

omit [NeZero h] in
theorem common_saturated (hp : p.Prime) (he : N = p^2*s)
    (hc : p.Coprime s) (hs : s ∣ m) : Common N m := by
  intro B
  refine ⟨coreComplement N p 2 s (pureZeroLevels N p 2 B),fun A hA hAB => ?_⟩
  exact hAB.saturated_tiles hp he hc (by rwa [hA])

omit [NeZero h] in
theorem common_square (hp : p.Prime) (he : N = p^2) : Common N m :=
  common_saturated hp (by rwa [mul_one]) (by simp) (one_dvd _)

theorem common_from_projection (he : N = s*h) (hc : s.Coprime h)
    (hp : ∀ A B, A.card = m → IsSpectralPair N A B → Projects h A B)
    (ht : Common h m) : Common N m := by
  intro B
  obtain ⟨T,hT⟩ := ht (B.image (red h))
  let D := univ.filter (fun z : ZMod N => z.val % s ∈ range s ∧ red h z ∈ T)
  have hd : h ∣ N := by rw [he]; exact dvd_mul_left ..
  refine ⟨D,?_⟩
  intro A ha hs
  obtain ⟨hi,_,hproj⟩ := hp A B ha hs
  have hh := hT _ ((card_image_of_injOn hi).trans ha) hproj
  apply tilesWith_of_card_inj
  · have hv := hh.card
    rw [card_image_of_injOn hi] at hv
    unfold D
    rw [product_count he hc _ (fun _ h => mem_range.mp h),card_range,
      mul_left_comm,hv,← he]
  · intro x hx y hy u hu v hv heq
    have hxy : red h x + red h u = red h y + red h v := by
      simpa only [red_eq hd,map_add] using congrArg (red h) heq
    have hpair : (red h x,red h u) = (red h y,red h v) :=
      (hh.2.2 _).unique ⟨mem_image_of_mem _ hx,(mem_filter.mp hu).2.2,hxy⟩
        ⟨mem_image_of_mem _ hy,(mem_filter.mp hv).2.2,rfl⟩
    exact hi hx hy (congrArg Prod.fst hpair)

theorem common_missing_odd (hp : p.Prime) (hp2 : 2 < p) (he : N = h*p^2)
    (hc : p.Coprime h) (hn : ¬p ∣ m) (ht : Common h m) : Common N m :=
  common_from_projection (he.trans (mul_comm ..)) (hc.pow_left 2)
    (fun _ _ hk hs => project_prime_power hp hp2 he hc (by decide) hs (by rwa [hk])) ht

theorem common_large (hp : p.Prime) (hp2 : 2 < p) (he : N = h*p^2)
    (hc : p.Coprime h) (hd : p ∣ m) (hn : ¬p^2 ∣ m) (hlt : h < m)
    (ht : Common h (m/p)) : Common N m := by
  have hcop : p.Coprime (m/p) := by
    apply hp.coprime_iff_not_dvd.mpr
    intro hv
    apply hn
    rw [pow_two]
    exact (Nat.mul_dvd_mul_left p hv).trans (dvd_of_eq (Nat.mul_div_cancel' hd))
  have hh : p^1*(m/p) = m := by rw [pow_one,Nat.mul_div_cancel' hd]
  exact hh ▸ lift_common (b := 1) hp hp2 he hc hcop (by rwa [Nat.mul_div_cancel' hd]) ht

omit [NeZero h] in
theorem common_two_saturated (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (he : N = (p^2*s)*q^2) (hps : p.Coprime s) (hqs : q.Coprime s)
    (hd : p*s*q ∣ m) : Common N m := by
  by_cases hm : m = 0
  · intro B
    refine ⟨∅,fun A hA hs => ?_⟩
    exact ((card_pos.mpr hs.1).ne' (hA.trans hm)).elim
  have hs := Nat.pos_of_mul_pos_left (Nat.pos_of_mul_pos_right
    (he ▸ NeZero.pos N : 0 < (p^2*s)*q^2))
  have : NeZero (p^2*s) := ⟨(Nat.mul_pos (pow_pos hp.pos _) hs).ne'⟩
  have hcp := (Nat.coprime_primes hp hq).mpr hpq.ne
  by_cases hq2 : q^2 ∣ m
  · apply common_saturated hp (show N = p^2*(q^2*s) by rw [he]; ac_rfl)
      ((hcp.pow_right 2).mul_right hps)
    exact (hqs.pow_left 2).mul_dvd_of_dvd_of_dvd hq2
      ((dvd_mul_of_dvd_left (dvd_mul_left ..) q).trans hd)
  have hq' : q ∣ m := (dvd_mul_left ..).trans hd
  have hlt : p^2*s < m := by
    apply lt_of_lt_of_le _ (Nat.le_of_dvd (Nat.pos_of_ne_zero hm) hd)
    rw [pow_two,show p*p*s = p*s*p by ac_rfl]
    exact Nat.mul_lt_mul_of_pos_left hpq (Nat.mul_pos hp.pos hs)
  apply common_large hq (hp.two_le.trans_lt hpq) he ((hcp.symm.pow_right 2).mul_right hqs)
    hq' hq2 hlt
  apply common_saturated hp rfl hps
  exact Nat.dvd_of_mul_dvd_mul_right hq.pos (by
    rw [Nat.div_mul_cancel hq']; exact (Nat.mul_dvd_mul_right (dvd_mul_left ..) q).trans hd)

theorem three_fourth {x y z : ℂ} (hx : x*star x = 1) (hy : y*star y = 1)
    (hz : z*star z = 1) (hs : x+y+z=0) : x^4+y^4+z^4=0 := by
  have hh := congrArg star hs
  rw [star_add,star_add,star_zero] at hh
  have h2 : x*y+y*z+z*x = 0 := by
    linear_combination x*y*z*hh - y*z*hx - x*z*hy - x*y*hz
  have h3 (t : ℂ) (ht : t=x ∨ t=y ∨ t=z) : t^3 = x*y*z := by
    rcases ht with rfl|rfl|rfl <;> linear_combination t^2*hs - t*h2
  have h3x := h3 x (Or.inl rfl)
  have h3y := h3 y (Or.inr (Or.inl rfl))
  have h3z := h3 z (Or.inr (Or.inr rfl))
  linear_combination x*h3x + y*h3y + z*h3z + x*y*z*hs

variable {A B : Finset (ZMod N)}

theorem project_three (he : N = 4*h) (hs : IsSpectralPair N A B) (hk : A.card = 3) :
    Projects h A B := by
  have hd : h ∣ N := by rw [he]; exact dvd_mul_left ..
  apply proj_one_side hs
  intro x hx y hy hne
  have hz := hs.symm.2.2 x hx y hy hne
  have hu (z : ZMod N) : charPair N z (x-y) * star (charPair N z (x-y)) = 1 := by
    rw [← charPair_sub,sub_self,charPair_zero]
  have hh := hs.2.1.symm.trans hk
  obtain ⟨a,b,c,hab,hac,hbc,heq⟩ := card_eq_three.mp hh
  rw [heq,sum_insert (by simp [hab,hac]),sum_insert (by simp [hbc]),sum_singleton,← add_assoc] at hz
  have hpow := three_fourth (hu a) (hu b) (hu c) hz
  have hscale (z : ZMod N) : charPair h (red h z) (red h x - red h y) =
      charPair N z (x-y)^4 := by
    rw [← red_sub hd,← charPair_red he,charPair_std,charPair_std,mul_smul_comm,
      AddChar.map_nsmul_eq_pow]
  rw [heq,sum_insert (by simp [hab,hac]),sum_insert (by simp [hbc]),sum_singleton,← add_assoc,
    hscale,hscale,hscale]
  exact hpow

end Independent
