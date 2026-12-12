module
public import Fuglede.Cells

/-! A non-saturated p-fiber supplies a shared representative. -/
@[expose] public section
namespace Independent.Sizes
open Finset FugledeCyclic OddReduction
variable {N h c p q r t d : ℕ} [NeZero N] [NeZero h] [NeZero r] {A B : Finset (ZMod N)}
variable {X Y : ZMod r → Finset (ZMod h)}

theorem private_cell (g : Axes p q r t) (hh : h = (p*q)^2)
    (ha : Avoid X q) {i : ZMod r} (hw : Whole (p*q^2) (exclusive X i))
    {x y : ZMod h} (hx : x ∈ exclusive X i) (hy : y ∈ X i)
    (h1 : red p x = red p y) (h2 : red q x = red q y) : y ∈ exclusive X i := by
  have : NeZero (p^2) := ⟨pow_ne_zero _ g.hp.ne_zero⟩
  have : NeZero (q^2) := ⟨pow_ne_zero _ g.hq.ne_zero⟩
  obtain ⟨z,hz1,hz2⟩ := crt_exists (hh.trans (mul_pow ..)) ((g.cop.pow_left 2).pow_right 2)
    (red (p^2) y) (red (q^2) x)
  have hz := hw x hx z ((red_mul_iff (g.cop.pow_right 2) z x).mpr
    ⟨(lesser hz1).trans h1.symm,hz2⟩)
  have heq : z = y := ha.inj g.hq (show h = q*(p^2*q) by rw [hh]; ring) i
    (mem_filter.mp hz).1 hy ((red_mul_iff (g.cop.pow_left 2) z y).mpr
      ⟨hz1,(lesser hz2).trans h2⟩)
  exact heq ▸ hz

theorem not_same_cell (g : Axes p q r t) (hh : h = (p*q)^2)
    (ha : Avoid X q) {i : ZMod r} (hw : Whole (p*q^2) (exclusive X i))
    {x y : ZMod h} (hx : x ∈ exclusive X i) (hy : ∀ j, y ∈ X j)
    (h1 : red p x = red p y) : red q x ≠ red q y := by
  have : Fact r.Prime := ⟨g.hr⟩
  obtain ⟨j,hj⟩ := exists_ne i
  intro h2
  have hy' := private_cell g hh ha hw hx (hy i) h1 h2
  exact (mem_filter.mp hy').2 j hj (hy j)

theorem cell_obstruction (g : Axes p q r t) (hh : h = (p*q)^2)
    (he : N = h*r^2) (hs : IsSpectralPair N A B) (hk : A.card = p*q*t*r)
    (hl : Low r A) (w : ZMod N) (ha : Avoid (rows h A (r := r)) q)
    (hm : Many (rows h A (r := r)) c)
    (hx : ∀ i j : ZMod r, Whole (p*q^2) (rows h A i \ rows h A j))
    (hy : ∀ i j : ZMod r, Whole (p^2*q) (cols h B w i \ cols h B w j)) :
    AvoidDiff (cols h B w (r := r)) p := by
  let u := g.params hh
  have hd : r ∣ N := (dvd_pow_self r (by decide : 2 ≠ 0)).trans
    (show r^2 ∣ N by rw [he]; exact dvd_mul_left ..)
  have hs' : h = p*(p*q^2) := by rw [hh]; ring
  have hd' : p*q ∣ p*q^2 := Nat.mul_dvd_mul_left p (dvd_pow_self _ (by decide))
  have hdiv := hd'.trans (show p*q^2 ∣ h by rw [hs']; exact dvd_mul_left ..)
  obtain ⟨x,hx'⟩ := card_pos.mp (g.hr.pos.trans_le (hm.2 0))
  by_contra hn
  have hcnt := joint_low g hh he hs hk w hy hn (x.val : ZMod N)
  rw [row_count hdiv (show h ∣ N from ⟨_,he⟩) hd
    (low_inj g.hr he u.hc hs (low_unique u he hs hk hl)) x] at hcnt
  have hv : ¬p ∣ ∑ i : ZMod r, (sectionAt (p*q) (rows h A i) x).card := by
    rw [hcnt]
    intro ht
    exact g.nondiv (by rw [mul_assoc]; exact dvd_mul_of_dvd_right ht _)
  obtain ⟨y,hy',hmem⟩ := common_point hs' hd' hx x hv
  obtain ⟨h1,h2⟩ := (red_mul_iff g.cop _ _).mp hy'.symm
  exact not_same_cell g hh ha (period_exclusive g.hr hx 0) hx' hmem h1 h2

theorem shared_pair (g : Axes p q r t) (hh : h = (p*q)^2)
    (he : N = h*r^2) (hs : IsSpectralPair N A B) (hk : A.card = p*q*t*r)
    (hl : Low r A) (hp : Low p A) (ha : Avoid (rows h A (r := r)) q)
    (hm : Many (rows h A (r := r)) c)
    (hx : ∀ i j : ZMod r, Whole (p*q^2) (rows h A i \ rows h A j)) :
    ∃ i j : ZMod r, i ≠ j ∧ ∃ x ∈ exclusive (rows h A) i, ∃ y ∈ rows h A j,
      red p x = red p y ∧ red q x ≠ red q y := by
  let u := g.params hh
  have hd : r ∣ N := (dvd_pow_self r (by decide : 2 ≠ 0)).trans
    (show r^2 ∣ N by rw [he]; exact dvd_mul_left ..)
  have hs' : h = p*(p*q^2) := by rw [hh]; ring
  have hdiv : p ∣ h := ⟨_,hs'⟩
  obtain ⟨x,hx'⟩ := card_pos.mp (g.hr.pos.trans_le (hm.2 0))
  have hpN : N = (q*r)^2*p^2 := by rw [he,hh]; ring
  have hc := (g.cop.mul_right ((Nat.coprime_primes g.hp g.hr).mpr g.hpr.ne)).pow_right 2
  have hcnt := size_low g.hp hpN hc (show A.card = q*t*r*p by rw [hk]; ac_rfl)
    hp (x.val : ZMod N)
  rw [row_count hdiv (show h ∣ N from ⟨_,he⟩) hd
    (low_inj g.hr he u.hc hs (low_unique u he hs hk hl)) x] at hcnt
  obtain ⟨y,hy',hmem⟩ := common_point hs' (dvd_mul_right p (q^2)) hx x (by
    rw [hcnt]; exact g.nondiv)
  have : Fact r.Prime := ⟨g.hr⟩
  obtain ⟨j,hj⟩ := exists_ne (0 : ZMod r)
  exact ⟨0,j,hj.symm,x,hx',y,hmem j,hy'.symm,
    not_same_cell g hh ha (period_exclusive g.hr hx 0) hx' hmem hy'.symm⟩

theorem full_cross (g : Axes p q r t) (hh : h = (p*q)^2) (hf : Hit X h)
    (hpair : ∃ i j, i ≠ j ∧ ∃ x ∈ exclusive X i, ∃ y ∈ X j,
      red p x = red p y ∧ red q x ≠ red q y)
    (hw : ∀ i, Whole (p*q^2) (exclusive X i))
    {z : ZMod h} (hz : ¬ addOrderOf z ∣ p^2*q) : Hit X (addOrderOf z) := by
  have hc := g.cop
  have he := hh.trans (mul_pow p q 2)
  have hpd : p^2 ∣ h := ⟨_,he⟩
  have hqd : q^2 ∣ h := by rw [he]; exact dvd_mul_left ..
  have : NeZero (q^2) := ⟨pow_ne_zero _ g.hq.ne_zero⟩
  have hq0 : red q z ≠ 0 := mt (red_zero (Nat.mul_pos (pow_pos g.hp.pos 2) g.hq.pos)
    (show h = p^2*q*q by rw [he,pow_two q,mul_assoc]) z).mp hz
  have hp' : p ∣ p^2 := dvd_pow_self p (by decide)
  have hq' : q ∣ q^2 := dvd_pow_self q (by decide)
  by_cases hp0 : red p z = 0
  case neg =>
    have heq : addOrderOf z = h := by
      simpa using full_order g.hp g.hq hh (x := z) (y := 0)
        (by rw [red_eq (hp'.trans hpd) 0,map_zero]; exact hp0)
        (by rw [red_eq (hq'.trans hqd) 0,map_zero]; exact hq0)
    rwa [heq]
  obtain ⟨i,j,hij,x,hx,y,hy,hxy,hneq⟩ := hpair
  obtain ⟨n,hn1,hn2⟩ := Nat.chineseRemainder ((hc.pow_left 2).pow_right 2) (y+z).val x.val
  let u := (n : ZMod h)
  have h1 : red (p^2) u = red (p^2) (y+z) := by
    rw [show u = _ from rfl,red_cast hpd]
    exact (ZMod.natCast_eq_natCast_iff ..).mpr hn1
  have h2 : red (q^2) u = red (q^2) x := by
    rw [show u = _ from rfl,red_cast hqd]
    exact (ZMod.natCast_eq_natCast_iff ..).mpr hn2
  have hp1 : red p u = red p y := by
    have ht := lesser h1
    rwa [red_eq (hp'.trans hpd) (y+z),map_add,← red_eq (hp'.trans hpd),
      ← red_eq (hp'.trans hpd),hp0,add_zero] at ht
  have hq1 : red q u ≠ red q y := (lesser h2).trans_ne hneq
  have hu := hw i _ hx u ((red_mul_iff (hc.pow_right 2) ..).mpr ⟨hp1.trans hxy.symm,h2⟩)
  refine ⟨i,j,hij,u,(mem_filter.mp hu).1,y,hy,?_⟩
  apply match_order g.hp g.hq hc he
  · exact iff_of_true hp1 hp0
  · rw [h1,red_eq hpd (y+z),map_add,← red_eq hpd,← red_eq hpd,add_eq_left]
  · exact iff_of_false hq1 hq0
  · exact iff_of_false (fun e => hq1 (lesser e)) (fun e => hq0 (by
      rw [← red_red hq' z,e,red_eq hq',map_zero]))

end Independent.Sizes
