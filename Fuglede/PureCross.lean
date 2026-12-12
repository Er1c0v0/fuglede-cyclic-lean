module
public import Fuglede.High

/-! A prime-power cross difference forced by the valuation on the opposite side. -/
@[expose] public section
namespace Independent
open Finset FugledeCyclic Polynomial

variable {N h p q r j : ℕ} [NeZero N] [NeZero h] {A B : Finset (ZMod N)}

theorem scaled_order (he : N = r*h) (x : ZMod N) :
    addOrderOf (r • x) = addOrderOf (red h x) := by
  rw [(std_primitive _).eq_orderOf,std_scale he,(std_primitive (red h x)).eq_orderOf]

theorem prime_mod (hp : p.Prime) {X Y : Finset (ZMod h)} {z : ZMod h}
    (ho : addOrderOf z = p^(j+1)) (hc : coeff X z = coeff Y z) :
    X.card ≡ Y.card [MOD p] := by
  have : Fact p.Prime := ⟨hp⟩
  have hd := (coeff_iff X Y z).mp hc
  rw [ho] at hd
  have he := map_dvd (evalRingHom (1 : ℤ)) hd
  have hval : evalRingHom (1 : ℤ) (cyclotomic (p^(j+1)) ℤ) = (p : ℤ) :=
    eval_one_cyclotomic_prime_pow j
  rw [hval,map_sub] at he
  have hmask (F : Finset (ZMod h)) : evalRingHom (1 : ℤ) (mask F) = (F.card : ℤ) := by
    simp [mask]
  rw [hmask,hmask] at he
  exact Nat.ModEq.symm (Nat.modEq_iff_dvd.mpr he)

theorem pure_cross (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p < r) (hqr : q < r)
    (hh : h = (p*q)^2) (he : N = h*r^2)
    (hs : IsSpectralPair N A B) (hk : A.card = p*q*r)
    (hi : Set.InjOn (red (N := N) h) ↑A)
    (hw : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → red (r^j) x = red (r^j) y →
      ∑ z ∈ B, charPair N z (r^2 • (x-y)) = 0) :
    ∃ x ∈ A, ∃ y ∈ A, red (r^j) x ≠ red (r^j) y ∧
      ∃ k, addOrderOf (red h x - red h y) = p^(k+1) := by
  have hcp := (Nat.coprime_primes hp hq).mpr hpq
  have hc := hcp.mul_right ((Nat.coprime_primes hp hr).mpr hpr.ne)
  have he' : h = p^2*q^2 := by rw [hh,mul_pow]
  have hd : p^2 ∣ N := by rw [he,he']; exact dvd_mul_of_dvd_left (dvd_mul_right ..) _
  let J := pureZeroLevels N p 2 B
  have hj : J.card ≤ 1 := by
    have ht := pureZeroLevels_card_le hp hd hs.symm.1
    rw [← hs.2.1,hk,show p*q*r = p^1*(q*r) by rw [pow_one,mul_assoc],
      valuation_mul_pow hp hc (Nat.mul_pos hq.pos hr.pos).ne'] at ht
    exact ht
  have : NeZero (q^2) := ⟨pow_ne_zero _ hq.ne_zero⟩
  let f : A → (J → Fin p) × ZMod (q^2) := fun x =>
    (digitCode hp.pos 2 J (red h x.val).val, red (q^2) (red h x.val))
  by_contra hn
  have hin : Function.Injective f := by
    intro x y hxy
    apply Subtype.ext
    by_contra hne
    have hv : red h x.val ≠ red h y.val := fun e => hne (hi x.property y.property e)
    have hrem := (red_eq_iff (red h x.val) (red h y.val) (M := q^2)).mp
      (congrArg Prod.snd hxy)
    obtain ⟨l,hl,ho⟩ := diff_order hp he' hv hrem
    have heq : red (r^j) x.val = red (r^j) y.val := by
      by_contra hm
      have h1 := (mem_Icc.mp hl).1
      exact hn ⟨x.val,x.property,y.val,y.property,hm,l-1,by rwa [Nat.sub_add_cancel h1]⟩
    have hz := hw x.val x.property y.val y.property hne heq
    have horder : addOrderOf (r^2 • (x.val-y.val)) = p^l := by
      rw [scaled_order (he.trans (mul_comm ..)),red_sub (show h ∣ N from ⟨_,he⟩),ho]
    have hjl : l ∈ J := (pureZero_iff hd hl horder).mpr hz
    exact diff_digit hp he' (hcp.pow_right _) hl ho
      (congrArg Fin.val (congrFun (congrArg Prod.fst hxy) ⟨l,hjl⟩))
  have hle := Fintype.card_le_of_injective f hin
  rw [Fintype.card_prod,Fintype.card_coe,Fintype.card_fun,Fintype.card_coe,
    Fintype.card_fin,ZMod.card,hk] at hle
  have ht : p^J.card ≤ p := by simpa using Nat.pow_le_pow_right hp.pos hj
  have hu := hle.trans (Nat.mul_le_mul_right _ ht)
  rw [pow_two,← mul_assoc] at hu
  exact (Nat.mul_lt_mul_of_pos_left hqr (Nat.mul_pos hp.pos hq.pos)).not_ge hu

theorem crossed_congr (g : Gap3 p q r) (hh : h = (p*q)^2) (he : N = h*r^2)
    (hs : IsSpectralPair N A B) (hk : A.card = p*q*r)
    (hi : Set.InjOn (red (N := N) h) ↑A)
    (hw : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → red (r^j) x = red (r^j) y →
      ∑ z ∈ B, charPair N z (r^2 • (x-y)) = 0)
    {X Y : Finset (ZMod h)}
    (hz : ∀ x ∈ A, ∀ y ∈ A, red (r^j) x ≠ red (r^j) y →
      coeff X (red h x - red h y) = coeff Y (red h x - red h y)) :
    X.card ≡ Y.card [MOD p*q] := by
  have hpr := g.hpq.trans g.hqr
  obtain ⟨x,hx,y,hy,hne,k,ho⟩ :=
    pure_cross g.hp g.hq g.hr g.hpq.ne hpr g.hqr hh he hs hk hi hw
  have hp := prime_mod g.hp ho (hz x hx y hy hne)
  rw [mul_comm p q] at hh hk
  obtain ⟨u,hu,v,hv,hne,l,ho⟩ :=
    pure_cross g.hq g.hp g.hr g.hpq.ne' g.hqr hpr hh he hs hk hi hw
  have hq := prime_mod g.hq ho (hz u hu v hv hne)
  exact (Nat.modEq_and_modEq_iff_modEq_mul ((Nat.coprime_primes g.hp g.hq).mpr g.hpq.ne)).mp
    ⟨hp,hq⟩

omit [NeZero h] in
theorem some_low_gap [NeZero r] (g : Gap3 p q r) (he : N = (p*q)^2*r^2)
    (hs : IsSpectralPair N A B) (hk : A.card = p*q*r) : Low r A ∨ Low r B := by
  have : NeZero ((p*q)^2) := ⟨pow_ne_zero _ (Nat.mul_pos g.hp.pos g.hq.pos).ne'⟩
  have hfault {A B : Finset (ZMod N)} (hs : IsSpectralPair N A B) (hk : A.card = p*q*r)
      (ha : ¬Low r A) (hb : ¬Low r B) (hf : Free ((p*q)^2) r A B) : False := by
    have hc := g.cop.pow_right 2
    have hi := hf.inj g.hr he hc hs hb
    have hj := low_inj g.hr he hc hs.symm ha
    apply contradiction_low g he hs hk hb hf
    intro w v
    rw [← card_image_of_injOn (hj w),← card_image_of_injOn (hj v)]
    apply crossed_congr (j := 2) g rfl he hs hk hi
    · intro x hx y hy hne hxy
      have hz := (block_iff g.hr he (by decide : 0 ≤ 2) x y).mpr hxy
      rw [pow_zero,one_smul] at hz
      have hu := vanish_twist g.hr he hc (by decide) g.hr.not_dvd_one
        (hs.symm.2.2 x hx y hy hne)
      simpa only [hz,one_smul,add_zero] using hu
    · intro x hx y hy hne
      rw [coeff,coeff,sum_image (hj w),sum_image (hj v)]
      exact cross_free g.hr he hc hs hf hx hy hne w v
  by_contra hh
  obtain ⟨ha,hb⟩ := not_or.mp hh
  rcases free_or_free g he hs hk ha hb with h|h
  · exact hfault hs hk ha hb h
  · exact hfault hs.symm (hs.2.1.symm.trans hk) hb ha h

end Independent
