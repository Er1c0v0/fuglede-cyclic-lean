module
public import Fuglede.Tall

/-! Complete determination of the largest-prime digit, for arbitrary p < q < r < pq. -/
@[expose] public section
namespace Independent
open Finset FugledeCyclic
variable {N h p q r L k : ℕ} [NeZero N] [NeZero h] [NeZero r] {A B : Finset (ZMod N)}

omit [NeZero h] [NeZero r] in
theorem unphase_exact (hr : r.Prime) (he : N = h*r^2) (hc : r.Coprime h)
    (hs : IsSpectralPair N A B) {x y : ZMod N} (hx : x ∈ A) (hy : y ∈ A)
    (hne : x ≠ y) (hxy : red (r^2) x = red (r^2) y) :
    ∑ z ∈ B, charPair N z (r^2 • (x-y)) = 0 := by
  have hz := (block_iff hr he (by decide : 0 ≤ 2) x y).mpr hxy
  rw [pow_zero,one_smul] at hz
  have hu := vanish_twist hr he hc (by decide) hr.not_dvd_one (hs.symm.2.2 x hx y hy hne)
  simpa only [hz,one_smul,add_zero] using hu

theorem force_empty (g : Gap3 p q r) (hh : h = (p*q)^2) (he : N = h*r^2)
    (hs : IsSpectralPair N A B) (hk : A.card = p*q*r) (hl : Low r A)
    (hp : L.Prime) (hd : L ∣ p*q) (hsize : p*q < L*r)
    {x y : ZMod N} (hx : x ∈ A) (hy : y ∈ A)
    (hxy : red (r^2) x ≠ red (r^2) y) (hlo : red r x = red r y)
    (ho : addOrderOf (red h x - red h y) = L^(k+1)) :
    ∃ w, fiber B r w = ∅ := by
  have hc : r.Coprime h := hh.symm ▸ g.cop.pow_right 2
  have hrn : r ∣ N := (dvd_pow_self r (by decide : 2 ≠ 0)).trans
    (show r^2 ∣ N by rw [he]; exact dvd_mul_left ..)
  have hd' : h ∣ N := ⟨_,he⟩
  have hm : addOrderOf (r^2 • (x-y)) = L^(k+1) := by
    rw [scaled_order (he.trans (mul_comm ..)),red_sub hd',ho]
  have hcon (w v : ZMod N) : (fiber B r w).card ≡ (fiber B r v).card [MOD L] := by
    apply prime_mod hp hm
    simp only [coeff,charPair_red (he.trans (mul_comm ..)),red_sub hd']
    exact cross_same_low g.hr he hc hs hx hy hxy hlo w v
  let f := fun i => (B.filter (fun z => red r z = i)).card
  have hsum : ∑ t, f t = p*q*r :=
    (card_eq_sum_card_fiberwise (f := red r) (t := univ)
      (by intro i _; simp) (s := B)).symm.trans (hs.2.1.symm.trans hk)
  have hcop := g.cop.of_dvd_right hd
  have hlf (w : ZMod N) : L ∣ (fiber B r w).card := by
    apply hcop.symm.dvd_of_dvd_mul_left (m := r)
    have h1 : (↑(∑ i, f i) : ZMod L) = ↑(r*(fiber B r w).card) := by
      have hh' (t : ZMod r) : (↑(f t) : ZMod L) = ↑(fiber B r w).card := by
        rw [ZMod.natCast_eq_natCast_iff]
        simpa only [fiber,f,red_cast hrn,ZMod.natCast_zmod_val] using
          hcon (t.val : ZMod N) w
      rw [Nat.cast_sum]
      simp only [hh',sum_const,card_univ,ZMod.card,nsmul_eq_mul,Nat.cast_mul]
    rw [← ZMod.natCast_eq_zero_iff,← h1,hsum,ZMod.natCast_eq_zero_iff]
    exact dvd_mul_of_dvd_left hd _
  by_contra! hfull
  have hbound (t : ZMod r) : L*r ≤ f t := by
    let w : ZMod N := t.val
    have ht := cut_dvd g.hr he hc (by decide) (j := 1) (by decide) hs 0 w
    change B.card ∣ (fiber B (r^1) w).card * (fiber A (r^1) 0).card at ht
    rw [← hs.2.1,hk,pow_one,low_card g.hr he hc hk hl,mul_comm (p*q) r] at ht
    have hrw := Nat.dvd_of_mul_dvd_mul_right (Nat.mul_pos g.hp.pos g.hq.pos) ht
    have hle := Nat.le_of_dvd (card_pos.mpr (hfull w))
      (hcop.symm.mul_dvd_of_dvd_of_dvd (hlf w) hrw)
    simpa only [f,w,fiber,red_cast hrn,ZMod.natCast_zmod_val] using hle
  have ht := sum_le_sum (s := univ) (fun t _ => hbound t)
  rw [hsum,sum_const,card_univ,ZMod.card,smul_eq_mul,mul_comm r (L*r)] at ht
  exact (Nat.mul_lt_mul_of_pos_right hsize g.hr.pos).not_ge ht

theorem cross_for_prime (g : Gap3 p q r) (hh : h = (p*q)^2) (he : N = h*r^2)
    (hs : IsSpectralPair N A B) (hk : A.card = p*q*r) (hl : Low r A)
    (hi : Set.InjOn (red (N := N) h) ↑A) (hfull : ¬∃ w, fiber B r w = ∅)
    {K : ℕ} (hp : L.Prime) (hq : K.Prime) (hpq : L ≠ K) (heq : p*q = L*K)
    (hpL : L < r) (hqK : K < r) :
    ∃ x ∈ A, ∃ y ∈ A, red r x ≠ red r y ∧
      ∃ k, addOrderOf (red h x - red h y) = L^(k+1) := by
  have hc : r.Coprime h := hh.symm ▸ g.cop.pow_right 2
  obtain ⟨x,hx,y,hy,hxy,k,ho⟩ :=
    pure_cross (j := 2) hp hq g.hr hpq hpL hqK (by rwa [← heq]) he hs
      (by rwa [← heq]) hi (fun _ hx _ hy => unphase_exact g.hr he hc hs hx hy)
  have hd : L ∣ p*q := by rw [heq]; exact dvd_mul_right ..
  have hsize : p*q < L*r := by rw [heq]; exact Nat.mul_lt_mul_of_pos_left hqK hp.pos
  exact ⟨x,hx,y,hy,fun h => hfull (force_empty g hh he hs hk hl hp hd hsize hx hy hxy h ho),
    k,ho⟩

omit [NeZero h] in
theorem high_unrestricted (g : Gap3 p q r) (he : N = (p*q)^2*r^2)
    (hs : IsSpectralPair N A B) (hk : A.card = p*q*r) (hl : Low r A) : High r B := by
  have : NeZero ((p*q)^2) := ⟨pow_ne_zero _ (Nat.mul_pos g.hp.pos g.hq.pos).ne'⟩
  by_contra hu
  have hi := inj_of_empty g.hr he hs (empty_levels (not_both_low g he hk hs hl) hu)
  by_cases hem : ∃ w, fiber B r w = ∅
  · exact hu (high_missing_low g he hs hk hl hi hem)
  apply hu
  apply high_from_mod g he hs hk hl hi
  intro w s t
  have hc := g.cop.pow_right 2
  unfold slice
  rw [← card_image_of_injOn (exact_inj he hc B (child r w s)),
    ← card_image_of_injOn (exact_inj he hc B (child r w t))]
  obtain ⟨x,hx,y,hy,hxy,k,ho⟩ := cross_for_prime g rfl he hs hk hl hi hem
    g.hp g.hq g.hpq.ne rfl (g.hpq.trans g.hqr) g.hqr
  have hp := prime_mod g.hp ho (cross_low g.hr he hc hs hx hy hxy w s t)
  obtain ⟨u,hu',v,hv,huv,l,ho'⟩ := cross_for_prime g rfl he hs hk hl hi hem
    g.hq g.hp g.hpq.ne' (mul_comm ..) g.hqr (g.hpq.trans g.hqr)
  have hq := prime_mod g.hq ho' (cross_low g.hr he hc hs hu' hv huv w s t)
  exact (Nat.modEq_and_modEq_iff_modEq_mul ((Nat.coprime_primes g.hp g.hq).mpr g.hpq.ne)).mp
    ⟨hp,hq⟩

omit [NeZero h] [NeZero r] in
theorem largest_digit (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hpq : p < q)
    (hqr : q < r) (hrn : r < p*q) (he : N = (p*q*r)^2)
    (hs : IsSpectralPair N A B) (hk : A.card = p*q*r) :
    (Low r A ∧ High r B) ∨ (High r A ∧ Low r B) := by
  have : NeZero r := ⟨hr.ne_zero⟩
  have g : Gap3 p q r := ⟨hp,hq,hr,hpq,hqr,hrn⟩
  rw [mul_pow (p*q)] at he
  rcases some_low_gap g he hs hk with ha|hb
  · exact Or.inl ⟨ha, high_unrestricted g he hs hk ha⟩
  · exact Or.inr ⟨high_unrestricted g he hs.symm (hs.2.1.symm.trans hk) hb,hb⟩

end Independent
