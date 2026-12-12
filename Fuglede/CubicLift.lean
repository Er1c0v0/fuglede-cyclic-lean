module
public import Fuglede.MultiResidual
public import Fuglede.CubicEncode

@[expose] public section
namespace Cofactor.Cubic
open Independent FugledeCyclic Finset
variable {N M h r n i j k l c p q : ℕ} [NeZero N] [NeZero M] [NeZero h] [NeZero r]
variable {A B : Finset (ZMod N)}

omit [NeZero M] [NeZero h] [NeZero r] in
theorem pull {T : Finset (ZMod M)} {F : ZMod N → ZMod M}
    (ha : A.Nonempty)
    (ht : ∀ g, Set.InjOn (rowCode F g) ↑A ∧ TilesWith M (A.image (rowCode F g)) T) :
    TilesWith N A (univ.filter fun z => F z ∈ T) := by
  let D := univ.filter fun z => F z ∈ T
  have point (g : ZMod N) : ∃! z : ZMod N × ZMod N, z.1 ∈ A ∧ z.2 ∈ D ∧ z.1 + z.2 = g := by
    obtain ⟨hi,hs⟩ := ht g
    obtain ⟨⟨u,v⟩,⟨hu,hv,he⟩,_⟩ := hs.2.2 (F g)
    obtain ⟨x,hx,hfx⟩ := mem_image.mp hu
    change u+v = F g at he
    have he' : F (g-x) = v := by
      change F g-F (g-x) = u at hfx
      rw [← hfx] at he
      apply add_left_cancel (a := F g-F (g-x))
      rw [sub_add_cancel,he]
    refine ⟨(x,g-x),⟨hx,mem_filter.mpr ⟨mem_univ _,by rwa [he']⟩,add_sub_cancel ..⟩,?_⟩
    rintro ⟨y,z⟩ ⟨hy,hz,hyz⟩
    change y+z = g at hyz
    have hyz' : g-y = z := by rw [← hyz,add_sub_cancel_left]
    have hsum : rowCode F g y + F z = F g := by rw [rowCode,hyz',sub_add_cancel]
    have hpair : (rowCode F g y,F z) = (u,v) := (hs.2.2 (F g)).unique
      ⟨mem_image_of_mem _ hy,(mem_filter.mp hz).2,hsum⟩ ⟨hu,hv,he⟩
    have hyx := hi hy hx ((congrArg Prod.fst hpair).trans hfx.symm)
    change y = x at hyx
    subst y
    exact Prod.ext rfl hyz'.symm
  obtain ⟨z,⟨_,hz,_⟩,_⟩ := point 0
  exact ⟨ha,⟨_,hz⟩,point⟩

omit [NeZero M] in
theorem at_cut (hr : r.Prime) (he : N = h*r^n) (hc : r.Coprime h)
    (hij : i+j+1=n) [NeZero (h*r)] (ht : Common (h*r) (c*r)) (B : Finset (ZMod N)) :
    ∃ D : Finset (ZMod N), ∀ A : Finset (ZMod N), A.card = c*r → IsSpectralPair N A B →
      (∀ k l, k+l+1=n → Link h r k l A B → k=i) → TilesWith N A D := by
  obtain ⟨F,hF⟩ := encoder (N := N) (rfl : h*r = h*r) hc i
  obtain ⟨T,hT⟩ := ht (B.image (colCode (h*r) h r j))
  refine ⟨univ.filter fun z => F z ∈ T,fun A hk hs honly => pull hs.1 ?_⟩
  intro g
  obtain ⟨hi,_,hp⟩ := collapse hr he hc rfl hij hs honly hF g
  exact ⟨hi,hT _ ((card_image_of_injOn hi).trans hk) hp⟩

omit [NeZero M] in
theorem tiles_of_cut (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hpq : p < q)
    (hqr : q < r) (he : N = h*r^n) (hc : r.Coprime h) (hn : 0 < n)
    [NeZero (h*r)] (ht : Common (h*r) (p*q*r)) (hs : IsSpectralPair N A B)
    (hk : A.card = p*q*r) : Tiles N A := by
  obtain ⟨i,j,hij,hi⟩ := single_cut hp hq hr hpq hqr he hc hn hs hk
  obtain ⟨D,hD⟩ := at_cut hr he hc hij ht B
  exact ⟨D,hD A hk hs hi⟩

omit [NeZero N] [NeZero M] [NeZero h] [NeZero r] in
theorem small_common (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p < q) (hqr : q < r) [NeZero ((p*q)^2*r)] : Common ((p*q)^2*r) (p*q*r) :=
  common_two_saturated hp hq hpq (s := r) (by ring)
    ((Nat.coprime_primes hp hr).mpr (hpq.trans hqr).ne)
    ((Nat.coprime_primes hq hr).mpr hqr.ne) (dvd_of_eq (by ac_rfl))

omit [NeZero M] [NeZero h] [NeZero r] in
theorem all_powers_tiles (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p < q) (hqr : q < r) (hn : 0 < n) (he : N = (p*q)^2*r^n)
    (hs : IsSpectralPair N A B) (hk : A.card = p*q*r) : Tiles N A := by
  have : NeZero r := ⟨hr.ne_zero⟩
  have : NeZero ((p*q)^2) := ⟨pow_ne_zero _ (Nat.mul_pos hp.pos hq.pos).ne'⟩
  have hc := ((Nat.coprime_primes hr hp).mpr (hpq.trans hqr).ne').mul_right
    ((Nat.coprime_primes hr hq).mpr hqr.ne')
  exact tiles_of_cut hp hq hr hpq hqr he (hc.pow_right _) hn
    (small_common hp hq hr hpq hqr) hs hk

end Cofactor.Cubic
