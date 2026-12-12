module
public import Fuglede.MultiResidual
public import Fuglede.CubicUnique

@[expose] public section
namespace Cofactor.Cubic
open Independent FugledeCyclic Finset
variable {N h r n i j k l : ℕ} [NeZero N] [NeZero h] [NeZero r]
variable {A B : Finset (ZMod N)} {x y : ZMod N}

def digit (r i : ℕ) (x : ZMod N) : ZMod r := (x.val / r^i : ℕ)

omit [NeZero N] [NeZero h] [NeZero r] in
theorem digit_eq (hxy : red (r^(i+1)) x = red (r^(i+1)) y) :
    digit r i x = digit r i y := by
  rw [digit,digit,ZMod.natCast_eq_natCast_iff,Nat.ModEq,
    ← Nat.mod_mul_right_div_self,← Nat.mod_mul_right_div_self y.val,← pow_succ]
  exact congrArg (fun z => z / r^i) ((red_eq_iff ..).mp hxy)

omit [NeZero N] [NeZero h] [NeZero r] in
theorem digit_ne (h0 : red (r^i) x = red (r^i) y)
    (h1 : red (r^(i+1)) x ≠ red (r^(i+1)) y) : digit r i x ≠ digit r i y := by
  intro h
  apply h1
  exact (red_eq_iff ..).mpr (modEq_step ((red_eq_iff ..).mp h0)
    ((ZMod.natCast_eq_natCast_iff ..).mp h))

omit [NeZero N] [NeZero h] [NeZero r] in
theorem first_split (hn : red (r^n) x ≠ red (r^n) y) :
    ∃ k < n, red (r^k) x = red (r^k) y ∧ red (r^(k+1)) x ≠ red (r^(k+1)) y := by
  induction n with
  | zero =>
    rw [pow_zero] at hn
    exact (hn (Subsingleton.elim _ _)).elim
  | succ n ih =>
    by_cases e : red (r^n) x = red (r^n) y
    · exact ⟨n,by omega,e,hn⟩
    obtain ⟨k,hk,h⟩ := ih e
    exact ⟨k,by omega,h⟩

omit [NeZero r] in
theorem exact_zero (hr : r.Prime) (he : N = h*r^n) (hc : r.Coprime h) (hn : 0 < n)
    (hs : IsSpectralPair N A B) (hx : x ∈ A) (hy : y ∈ A)
    (hne : x ≠ y) (hxy : red (r^n) x = red (r^n) y) : gram h B x y = 0 := by
  have ht := (block_iff hr he (Nat.zero_le n) x y).mpr hxy
  rw [pow_zero,one_smul] at ht
  simpa only [ht,one_smul,add_zero,charPair_red (he.trans (mul_comm ..)),
    red_sub (show h ∣ N from ⟨_,he⟩),gram] using
    vanish_twist hr he hc hn hr.not_dvd_one (hs.symm.2.2 _ hx _ hy hne)

omit [NeZero h] in
theorem group_zero (hd : r^l ∣ N) (f w : ZMod N → ℂ)
    (hw : ∀ a b, red (r^l) a = red (r^l) b → w a = w b)
    (hz : ∀ b, ∑ a ∈ fiber B (r^l) b, f a = 0) :
    ∑ a ∈ B, f a * w a = 0 := by
  have : NeZero (r^l) := ⟨pow_ne_zero _ (NeZero.ne r)⟩
  rw [← sum_fiberwise B (red (r^l))]
  apply sum_eq_zero
  intro b _
  let u : ZMod N := b.val
  have hu : red (r^l) u = b := by unfold u; rw [red_cast hd,ZMod.natCast_zmod_val]
  have hf : B.filter (fun a => red (r^l) a = b) = fiber B (r^l) u := by rw [fiber,hu]
  rw [hf]
  calc
    _ = ∑ a ∈ fiber B (r^l) u, f a * w u :=
      sum_congr rfl (fun a ha => congrArg (f a * ·) (hw a u (mem_filter.mp ha).2))
    _ = 0 := by rw [← sum_mul,hz,zero_mul]

theorem equal_digit_sums (hr : r.Prime) (he : N = h*r^n) (hc : r.Coprime h)
    (hij : i+j+1=n) (hs : IsSpectralPair N A B)
    (hx : x ∈ A) (hy : y ∈ A) (h0 : red (r^i) x = red (r^i) y)
    (h1 : red (r^(i+1)) x ≠ red (r^(i+1)) y) (s t : ZMod r) :
    gram h (B.filter fun z => digit r j z = s) x y =
    gram h (B.filter fun z => digit r j z = t) x y := by
  have hd := pow_dvd (l := j+1) he (by omega)
  change gram h (layer B r j (fun _ => s)) x y = gram h (layer B r j (fun _ => t)) x y
  unfold gram
  rw [← layer_sum hd,← layer_sum hd]
  exact sum_congr rfl (fun b _ => split_equal hr he hc hij hs hx hy h0 h1
    ((chosen_red hd _ b).trans (chosen_red hd _ b).symm))

theorem split_zero (hr : r.Prime) (he : N = h*r^n) (hc : r.Coprime h)
    (hij : i+j+1=n) (hs : IsSpectralPair N A B)
    (hx : x ∈ A) (hy : y ∈ A) (h0 : red (r^i) x = red (r^i) y)
    (h1 : red (r^(i+1)) x ≠ red (r^(i+1)) y) {t : ZMod r} (ht : t ≠ 0) :
    ∑ b ∈ B, charPair h (red h b) (red h x - red h y) * charPair r (digit r j b) t = 0 := by
  rw [← sum_fiberwise B (digit r j)]
  let f := fun s => gram h (B.filter fun z => digit r j z = s) x y
  have hu (s : ZMod r) :
      ∑ b ∈ B.filter (fun z => digit r j z = s),
        charPair h (red h b) (red h x - red h y) * charPair r (digit r j b) t =
      f 0 * charPair r s t := by
    have hh : f 0 = f s := equal_digit_sums hr he hc hij hs hx hy h0 h1 0 s
    rw [hh]
    unfold f gram
    rw [sum_mul]
    exact sum_congr rfl fun b hb => by rw [(mem_filter.mp hb).2]
  simp only [hu,← mul_sum,charPair_sum _ ht,mul_zero]

/-- Any replacement for the selected digit works if it preserves equality
and inequality within each parent prefix. -/
theorem strip_to_digit (hr : r.Prime) (he : N = h*r^n) (hc : r.Coprime h)
    (hij : i+j+1=n) (hs : IsSpectralPair N A B)
    (honly : ∀ k l, k+l+1=n → Link h r k l A B → k=i)
    (hx : x ∈ A) (hy : y ∈ A) (hne : x ≠ y) (t : ZMod r)
    (ht : red (r^i) x = red (r^i) y → (t = 0 ↔ red (r^(i+1)) x = red (r^(i+1)) y)) :
    ∑ b ∈ B, charPair h (red h b) (red h x - red h y) * charPair r (digit r j b) t = 0 := by
  by_cases hd : red (r^n) x = red (r^n) y
  · have h0 := (ht (subred (pow_dvd_pow r (by omega : i ≤ n)) hd)).mpr
      (subred (pow_dvd_pow _ (by omega)) hd)
    simpa only [h0,charPair_zero,mul_one,gram] using
      exact_zero hr he hc (by omega) hs hx hy hne hd
  obtain ⟨k,hk,h0,h1⟩ := first_split hd
  by_cases hki : k = i
  · subst k
    exact split_zero hr he hc hij hs hx hy h0 h1 (mt (ht h0).mp h1)
  let l := n-(k+1)
  have hkl : k+l+1=n := by unfold l; omega
  have hz (b) : gram h (fiber B (r^l) b) x y = 0 := by
    by_contra h
    exact hki (honly k l hkl ⟨x,hx,y,hy,h0,h1,b,h⟩)
  apply group_zero (pow_dvd he (by omega : l ≤ n) : r^l ∣ N)
    (fun b => charPair h (red h b) (red h x - red h y)) (fun b => charPair r (digit r j b) t)
    _ hz
  intro a b hab
  rcases lt_or_gt_of_ne hki with h|h
  · rw [digit_eq (subred (pow_dvd_pow _ (by omega : j+1 ≤ l)) hab)]
  · have htz := (ht (subred (pow_dvd_pow _ h.le) h0)).mpr
      (subred (pow_dvd_pow _ h) h0)
    rw [htz,charPair_zero,charPair_zero]

end Cofactor.Cubic
