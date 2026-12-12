module
public import Fuglede.MultiResidual
public import Fuglede.Case210Axis
public import Fuglede.Case210Inner

/-! High digit balance for every residual cofactor, without a size
comparison between r and p². -/
@[expose] public section
namespace Independent.Case210
open Finset FugledeCyclic OddReduction Sizes
variable {N h p q r a b t c : ℕ} [NeZero N] [NeZero h] [NeZero r]
variable {A B : Finset (ZMod N)}

theorem rich_rows (u : Parameters h (p*q*t) r)
    (hp : p.Prime) (hq : q.Prime) (hc : p.Coprime q) (he : N = h*r^2)
    (hh : h = p^2*q^2) (hpr : p < r) (hqr : q < r)
    (ht : 1 < t) (ht' : t ≤ max p q)
    (hs : IsSpectralPair N A B) (hk : A.card = p*q*t*r) (ha : Low r A)
    (hi : Set.InjOn (red (N := N) h) ↑A) (hgood : Good h r q A B) (hn : ¬q^2 ∣ A.card) :
    ∃ tag : ZMod h → ZMod r, Rich p q (A.image (red h)) tag ∧
      ∀ x ∈ A.image (red h), x ∈ rows h A (tag x) := by
  have hdr : r ∣ N := (dvd_pow_self r (by decide : 2 ≠ 0)).trans
    (by rw [he]; exact dvd_mul_left ..)
  have hd : q^2 ∣ N := by rw [he,hh]; exact dvd_mul_of_dvd_left (dvd_mul_left ..) _
  let X := A.image (red h)
  have hex (x) (hx : x ∈ X) : ∃ i : ZMod r, x ∈ rows h A i := by
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
    exact pool_mem.mp (in_rows hdr hz)
  choose! tag htag using hex
  have hsub (V) (hv : V ⊆ X) (hfix : ∀ x ∈ V, ∀ y ∈ V, tag x = tag y) :
      ∃ i : ZMod r, V ⊆ rows h A i := by
    by_cases hem : V.Nonempty
    · obtain ⟨x,hx⟩ := hem
      exact ⟨tag x,fun y hy => by rw [hfix _ hx _ hy]; exact htag y (hv hy)⟩
    exact ⟨(0 : ZMod r),by rw [not_nonempty_iff_eq_empty.mp hem]; exact empty_subset _⟩
  refine ⟨tag,⟨hp,hq,hc,hh,?_,?_,?_⟩,htag⟩
  · rw [card_image_of_injOn hi,hk,show 2*(p*q*max p q) = p*q*(2*max p q) by ac_rfl,mul_assoc (p*q)]
    exact Nat.mul_lt_mul_of_pos_left
      ((Nat.mul_lt_mul_of_pos_left (max_lt hpr hqr) (by decide : 0 < 2)).trans_le
        (Nat.mul_le_mul_right r ht)) (Nat.mul_pos hp.pos hq.pos)
  · intro V hv hfix hv'
    obtain ⟨i,hv⟩ := hsub V hv hfix
    exact Covered.cap hq hd (hh.trans (mul_comm ..)) hc.symm (hs.2.1 ▸ hn)
      ((hgood i).mono hv) hv'
  · intro V hv hfix
    obtain ⟨i,hv⟩ := hsub V hv hfix
    exact (card_le_card hv).trans (card_image_le.trans
      ((size_low u.hr he u.hc hk ha _).le.trans (Nat.mul_le_mul_left _ ht')))

theorem balance_from_axis (g : Multi p q r t)
    (ha' : a.Prime) (hb' : b.Prime) (hab : a ≠ b)
    (har : a < r) (hbr : b < r) (heq : p*q = a*b)
    (hh : h = (p*q)^2) (he : N = h*r^2)
    (ht : 1 < t) (ht' : t ≤ max a b)
    (hs : IsSpectralPair N A B) (hk : A.card = p*q*t*r) (ha : Low r A)
    (hi : Set.InjOn (red (N := N) h) ↑A) (hgood : Good h r b A B) : High r B := by
  have u := g.params hh
  have hh' : h = a^2*b^2 := by rw [hh,heq,mul_pow]
  have hc := (Nat.coprime_primes ha' hb').mpr hab
  have hd : b^2 ∣ N := by rw [he,hh']; exact dvd_mul_of_dvd_left (dvd_mul_left ..) _
  have hn : ¬b^2 ∣ A.card := by
    rw [hk]; exact g.unsat (heq.trans (mul_comm ..)) hb' ha' hab.symm hbr
  have hk' : A.card = a*b*t*r := by rwa [← heq]
  have u' : Parameters h (a*b*t) r := by rwa [← heq]
  obtain ⟨tag,hR,htag⟩ := rich_rows u' ha' hb' hc he hh' har hbr ht ht' hs hk' ha hi hgood hn
  have hall (w : ZMod N) (i j : ZMod r) : cols h B w i ⊆ cols h B w j := by
    have hco : Covered b A (cols h B w i) := covered_exact u he hs.symm hb' hd _
    have hfac : h = b*(a^2*b) := by rw [hh']; ring
    apply hR.periodic
    · intro x hx y hy hxy
      exact (cross_families g.hr he u.hc hs (low_unique u he hs hk ha) w).1
        _ _ hxy _ (htag x hx) _ (htag y hy) i j
    · by_cases hl : Low b A
      case neg => exact Or.inr (hco.inj hb' hfac hl)
      have hbr' := (Nat.coprime_primes hb' g.hr).mpr hbr.ne
      have hN : N = (a*r)^2*b^2 := by rw [he,hh']; ring
      have hsize : A.card = a*t*r*b := by rw [hk']; ac_rfl
      have hlow := no_double hb' hN ((hc.symm.mul_right hbr').pow_right 2)
        hsize (Nat.mul_pos (Nat.mul_pos ha'.pos g.ht) g.hr.pos)
        ((g.factor (heq.trans (mul_comm ..)) hb' ha' hab.symm).mul_right hbr') hs hl
      left
      intro x hx y hy hxy hp hq
      exact (hgood (tag x)).inj hb' hfac hlow (htag x hx)
        (by rw [hxy]; exact htag y hy) ((red_mul_iff (hc.pow_left 2) ..).mpr ⟨hp,hq⟩)
    · intro T hT hfix
      exact Covered.cap hb' hd (hh'.trans (mul_comm ..)) hc.symm hn (hco.mono hT) hfix
  apply high_of_slices g.hr (by rw [he]; exact dvd_mul_left ..)
  intro w i
  have hv := congrArg card (Subset.antisymm (hall w i 0) (hall w 0 i))
  unfold cols slice at hv
  rwa [card_image_of_injOn (exact_inj he u.hc B _),
    card_image_of_injOn (exact_inj he u.hc B _)] at hv

theorem high_general (g : Multi p q r t) (hh : h = (p*q)^2) (he : N = h*r^2)
    (ht : 1 < t) (ht' : t < p)
    (hs : IsSpectralPair N A B) (hk : A.card = p*q*t*r) (ha : Low r A) : High r B := by
  by_contra hu
  have hi := inj_of_empty g.hr he hs (empty_levels (low_unique (g.params hh) he hs hk ha) hu)
  apply hu
  rcases one_good g hh he hs hk ha (ht'.trans g.hpr) with hp|hq
  · exact balance_from_axis g g.hq g.hp g.hpq.ne' g.hqr g.hpr (mul_comm ..) hh he
      ht (ht'.le.trans (le_max_right ..)) hs hk ha hi hp
  · exact balance_from_axis g g.hp g.hq g.hpq.ne g.hpr g.hqr rfl hh he
      ht (ht'.le.trans (le_max_left ..)) hs hk ha hi hq

end Independent.Case210
