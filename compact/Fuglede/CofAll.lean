module
public import Fuglede.CofProjection

/-! Exclusion of a nontrivial cofactor coprime to three distinct odd primes. -/
@[expose] public section
namespace Cofactor
open Independent FugledeCyclic Finset
open scoped Matrix

variable {N p q r t : ℕ} [NeZero N] {A B : Finset (ZMod N)} {w : ZMod N}

theorem no_star_aux (g : Data N p q r t) (hs : IsSpectralPair N A B)
    (hk : A.card = p*q*r*t) (ha : Axes A p q r w)
    (hp : (arm A p w).card ≤ (arm A r w).card)
    (hq : (arm A q w).card ≤ (arm A r w).card) : False := by
  obtain ⟨x,hx,y,hy,hne,hl⟩ := collision g (hs.2.1.symm.trans hk)
  have hl' : red (q*p*r) x = red (q*p*r) y := by rw [mul_comm q p]; exact hl
  have h1 := one_high g hs hk ha hp hq hx hy hl
  have h2 := one_high g.swap hs (by rw [hk]; ac_rfl) ha.swap hq hp hx hy hl'
  have h3 : red ((p*q)^2) x = red ((p*q)^2) y := by
    rw [mul_pow]
    exact (red_mult ((g.pq.pow_left 2).pow_right 2)).mpr ⟨h1,h2⟩
  have he := ((red_mult g.rc.symm).mp hl).2
  exact hne (low_inj g.hr g.eq g.params.hc hs.symm (notlow_dominant g hs hk ha) y
    (mem_filter.mpr ⟨hx,he⟩) (mem_filter.mpr ⟨hy,rfl⟩) h3)

theorem no_star (g : Data N p q r t) (hs : IsSpectralPair N A B)
    (hk : A.card = p*q*r*t) (ha : Axes A p q r w) : False := by
  have h1 := no_star_aux g hs hk ha
  have h2 := no_star_aux g.rot hs (by rw [hk]; ac_rfl) ha.rot
  have h3 := no_star_aux g.rot.rot hs (by rw [hk]; ac_rfl) ha.rot.rot
  by_cases hp : (arm A p w).card ≤ (arm A r w).card
  · by_cases hq : (arm A q w).card ≤ (arm A r w).card
    · exact h1 hp hq
    exact h3 (by omega) (by omega)
  by_cases hq : (arm A q w).card ≤ (arm A p w).card
  · exact h2 hq (by omega)
  exact h3 (by omega) (by omega)

theorem must_meet (g : Data N p q r t) (hs : IsSpectralPair N A B)
    (hk : A.card = p*q*r*t) : Meets A p q r := by
  by_contra hn
  obtain ⟨w,hw⟩ := axes g hs hk hn
  exact no_star g hs hk hw

theorem no_extra (g : Data N p q r t) (hs : IsSpectralPair N A B)
    (hk : A.card = p*q*r*t) : False :=
  full_both g hs hk (full g hs.symm (must_meet g hs.symm (hs.2.1.symm.trans hk)))
    (full g hs (must_meet g hs hk))

/-- Cofactors coprime to p q r are excluded, with no restrictions on the gaps. -/
theorem exclude_cofactor (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hp2 : 2 < p) (hpq : p < q) (hqr : q < r) (he : N = (p*q*r)^2)
    (ht : 1 < t) (hc : t.Coprime (p*q*r))
    (hs : IsSpectralPair N A B) (hk : A.card = p*q*r*t) : False :=
  no_extra ⟨hp,hq,hr,hp2,hp2.trans hpq,hp2.trans (hpq.trans hqr),
    (Nat.coprime_primes hp hq).mpr hpq.ne,
    (Nat.coprime_primes hp hr).mpr (hpq.trans hqr).ne,
    (Nat.coprime_primes hq hr).mpr hqr.ne,he,ht,hc⟩ hs hk

end Cofactor
