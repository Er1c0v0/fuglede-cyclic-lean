module
public import Fuglede.SizeThin
public import Fuglede.SizeAvoid

@[expose] public section
namespace Independent.Sizes
open Matrix Finset FugledeCyclic
open scoped MatrixOrder ComplexOrder

variable {N h q r : ℕ} [NeZero N] [NeZero h] [NeZero r]
variable {A B : Finset (ZMod N)}

theorem no_parity (g : BinaryRange q r) (hh : h = (2*q)^2) (he : N = h*r^2)
    (hs : IsSpectralPair N A B) (hk : A.card = 3*q*r) (hl : Low r A)
    (a w : ZMod N) (hx : OneParity (rows h A (r := r))) (hy : OneParity (cols h B w (r := r)))
    (hw : ∀ t : ZMod r, ∃ E : Matrix (fiber A r a) (fiber A r a) ℂ,
      E ≠ 0 ∧ compress h A B a w t * E = (A.card : ℂ) • E ∧
      ∀ s : ZMod r, s ≠ t → compress h A B a w s * E = 0) : False := by
  have : NeZero (q^2) := ⟨pow_ne_zero _ g.hq.ne_zero⟩
  let Y := cols h B w (r := r)
  let F := fun t => (Y t).image (red (q^2))
  let U := fiber A r a
  let f := fun x : U => red h x.val
  have hc : r.Coprime h := hh.symm ▸ g.gap.cop.pow_right 2
  have hd : r ∣ N := (dvd_pow_self r (by decide : 2 ≠ 0)).trans
    (show r^2 ∣ N by rw [he]; exact dvd_mul_left ..)
  have hhi (t : ZMod r) : r ≤ (exclusive F t).card := by
    obtain ⟨E,hE,hE',hkill⟩ := hw t
    let S := (Y t).filter (fun z => red (q^2) z ∈ exclusive F t)
    have hsub : S.card ≤ (exclusive F t).card :=
      card_le_card_of_injOn (red (q^2)) (fun _ hz => (mem_filter.mp hz).2)
        ((parity_inj g hh he hs w hx hy t).mono (filter_subset ..))
    have hm : (∑ z ∈ S, atomGram f z) * E = (A.card : ℂ) • E := by
      rw [← hE',compress_sum he hc,Matrix.sum_mul,Matrix.sum_mul]
      apply sum_subset (filter_subset ..)
      intro z hz hn
      have hother : ∃ l, l ≠ t ∧ red (q^2) z ∈ F l := by
        by_contra! hu
        exact hn (mem_filter.mpr ⟨hz,mem_filter.mpr ⟨mem_image_of_mem _ hz,hu⟩⟩)
      obtain ⟨l,hl,hv⟩ := hother
      obtain ⟨v,hv',hvz⟩ := mem_image.mp hv
      have hEq : atomGram f z = atomGram f v := by
        ext i j
        have hp := hx _ (in_rows hd (mem_filter.mp i.property).1)
          _ (in_rows hd (mem_filter.mp j.property).1)
        exact parity_char g hh hp (hy z (pool_mem.mpr ⟨t,hz⟩) v
          (pool_mem.mpr ⟨l,hv'⟩)) hvz.symm
      have hle : atomGram f v ≤ compress h A B a w l := by
        rw [compress_sum he hc]
        exact single_le_sum (fun y _ => (atom_psd f y).nonneg) hv'
      rw [hEq]
      exact kill_smaller (atom_psd f v) hle (hkill l hl)
    have hle := support_bound f S A.card E hE hm
    rw [show Fintype.card U = 3*q by rw [Fintype.card_coe]; exact low_card g.hr he hc hk hl _,
      hk,mul_comm (3*q)] at hle
    exact (Nat.le_of_mul_le_mul_right hle (Nat.mul_pos (by decide) g.hq.pos)).trans hsub
  have hm : Many F (q^2) := ⟨fun t => by simpa only [ZMod.card] using card_le_univ (F t),hhi⟩
  have hc' := (pool_many hm).trans (card_le_univ (pool F))
  rw [ZMod.card] at hc'
  exact (Nat.pow_lt_pow_left g.hqr (by decide : 2 ≠ 0)).not_ge hc'

theorem match_three (g : BinaryRange q r) (u : Parameters h (3*q) r)
    (hh : h = (2*q)^2) (he : N = h*r^2)
    (hs : IsSpectralPair N A B) (hk : A.card = 3*q*r) (ha : Low r A) (hb : High r B)
    (hq : 3 < q) (hr : r+4 ≤ 2*q) (a w : ZMod N) :
    ∀ s t : ZMod r, compress h A B a w s = compress h A B a w t := by
  by_contra hm
  obtain ⟨hx,hy,hw⟩ := reciprocal u he hs hk ha hb a w hm
  obtain ⟨h1,h2⟩ := cross_families g.hr he u.hc hs (low_unique u he hs hk ha) w
  have hav := avoid_pair g.gap u hh he hs hk ha w g.hq Nat.prime_two
    (mul_comm ..) g.h2q.ne g.hqr (mul_comm 3 q)
    ((Nat.coprime_primes g.hq Nat.prime_three).mpr hq.ne') (hq.trans g.hqr)
  obtain ⟨hX,hY⟩ := binary_parity g hh hr hx hy h2 h1 hav
  exact no_parity g hh he hs hk ha a w hX hY hw

omit [NeZero h] [NeZero r] in
theorem odd_three (hq : q.Prime) (hr : r.Prime) (h3q : 3 < q) (hqr : q < r)
    (he : N = (2*q*r)^2) (hs : IsSpectralPair N A B) (hk : A.card = 3*q*r) :
    Tiles N A := by
  have : NeZero r := ⟨hr.ne_zero⟩
  have : NeZero ((2*q)^2) := ⟨pow_ne_zero _ (Nat.mul_pos (by decide) hq.pos).ne'⟩
  have h2q : 2 < q := by omega
  have hcop := (Nat.coprime_primes hr hq).mpr hqr.ne'
  have hcq := (Nat.coprime_primes hq Nat.prime_three).mpr h3q.ne'
  have g : Parameters ((2*q)^2) (3*q) r := ⟨hr,h2q.trans hqr,
    (((Nat.coprime_primes hr Nat.prime_two).mpr (h2q.trans hqr).ne').mul_right hcop).pow_right _,
    ((Nat.coprime_primes hr Nat.prime_three).mpr (h3q.trans hqr).ne').mul_right hcop,
    Nat.mul_pos (by decide) hq.pos⟩
  have hne : ¬q^2 ∣ 3*q*r := by
    rw [pow_two,mul_comm 3 q,mul_assoc]
    exact fun hh => hq.coprime_iff_not_dvd.mp (hcq.mul_right hcop.symm)
      (Nat.dvd_of_mul_dvd_mul_left hq.pos hh)
  have ht : Common ((2*q)^2) (3*q) := common_pair_square Nat.prime_two hq h2q rfl
  rw [mul_pow (2*q)] at he
  by_cases hbig : (2*q)^2 < 3*q*r
  · have hn : ¬ r^2 ∣ 3*q*r := by
      rw [pow_two]
      exact fun hh => hr.coprime_iff_not_dvd.mp g.hrc (Nat.dvd_of_mul_dvd_mul_right hr.pos hh)
    exact (common_large hr g.hr2 he g.hc (dvd_mul_left ..) hn hbig
      (common_pair_square Nat.prime_two hq h2q rfl)).tiles hk hs
  have hgap : 3*r ≤ 4*q := by
    push Not at hbig
    rw [mul_pow,show 2^2=4 by decide,pow_two,mul_comm 3 q,mul_assoc q,←mul_assoc 4,
      mul_comm 4 q,mul_assoc q] at hbig
    exact Nat.le_of_mul_le_mul_left hbig hq.pos
  have b : BinaryRange q r := ⟨hq,hr,h2q,hqr,by omega⟩
  have hsr : r+4 ≤ 2*q := by have := b.sep; omega
  rcases binary_orient g rfl he hq h2q hqr (by omega) le_rfl hne hs hk with ⟨ha,hb⟩|⟨hb,ha⟩
  · exact (mixed_of_match g ht he hs hk ha hb (match_three b g rfl he hs hk ha hb h3q hsr)).1
  · have hk' := hs.2.1.symm.trans hk
    exact (mixed_of_match g ht he hs.symm hk' hb ha (match_three b g rfl he hs.symm hk' hb ha h3q hsr)).2

end Independent.Sizes
