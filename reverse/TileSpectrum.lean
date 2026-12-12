import Fuglede.MultiResidual
import Mathlib.Data.Nat.GCD.BigOperators

/-! An explicit spectrum for any finite cyclic tile whose mask satisfies
the mixed cyclotomic divisibility property. The digit factors and the
pure-level partition come from FugledeCyclic. -/
namespace Independent.Reverse
open Finset Polynomial FugledeCyclic
variable {N p n : ℕ} [NeZero N] {A D : Finset (ZMod N)}

/-- No choice of a distinguished prime or of a period reduction. -/
def Mixed (A : Finset (ZMod N)) : Prop :=
  ∀ (S : Finset ℕ) (e : ℕ → ℕ), S.Nonempty →
    (∀ q ∈ S, q.Prime) → (∀ q ∈ S, 0 < e q) →
    (∀ q ∈ S, cyclotomic (q ^ e q) ℤ ∣ mask A) →
    cyclotomic (∏ q ∈ S, q ^ e q) ℤ ∣ mask A

omit [NeZero N] in
/-- Orders multiply on a sum of independent prime-power components. -/
theorem prime_sum_order (f : ℕ → ZMod N) (S : Finset ℕ) (e : ℕ → ℕ)
    (hp : ∀ p ∈ S, p.Prime) (ho : ∀ p ∈ S, addOrderOf (f p) = p ^ e p) :
    addOrderOf (∑ p ∈ S, f p) = ∏ p ∈ S, p ^ e p := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S hn ih =>
    have pp := hp p (mem_insert_self _ _)
    have hp' (q) (hq : q ∈ S) := hp q (mem_insert_of_mem hq)
    have hq := ih hp' (fun q hq => ho q (mem_insert_of_mem hq))
    have hp0 := ho p (mem_insert_self _ _)
    have hc : (addOrderOf (f p)).Coprime (addOrderOf (∑ q ∈ S, f q)) := by
      rw [hp0,hq]
      apply Nat.coprime_prod_right_iff.mpr
      intro q hmem
      have ne : p ≠ q := fun h => hn (h.symm ▸ hmem)
      exact (((Nat.coprime_primes pp (hp' q hmem)).mpr ne).pow_left _).pow_right _
    rw [sum_insert hn,prod_insert hn,(AddCommute.all ..).addOrderOf_add_eq_mul_addOrderOf_of_coprime hc,
      hp0,hq]

noncomputable def choices (D : Finset (ZMod N)) (p : ℕ) : Finset ℕ :=
  digitSet p (N.factorization p) (pureZeroLevels N p (N.factorization p) D)

def component (N p d : ℕ) : ZMod N := (N / p^(N.factorization p)) • (d : ZMod N)

theorem choices_card (h : TilesWith N A D) (hp : p.Prime) :
    (choices D p).card = p ^ A.card.factorization p := by
  let k := N.factorization p
  have hd : p^k ∣ N := Nat.ordProj_dvd .. 
  have hv : padicValNat p N = k := (Nat.factorization_def N hp).symm
  have ha := h.pure_card hp hd hv
  rw [h.partition hp hd hv,card_sdiff_of_subset (pureZeroLevels_subset ..),Nat.card_Icc] at ha
  unfold choices
  rw [digitSet_card hp.pos (pureZeroLevels_subset ..),Nat.factorization_def A.card hp]
  congr 1

theorem component_order (h : TilesWith N A D) (hp : p.Prime)
    {x y : ℕ} (hx : x ∈ choices D p) (hy : y ∈ choices D p) (hne : x ≠ y) :
    ∃ j, 0 < j ∧ cyclotomic (p^j) ℤ ∣ mask A ∧
      addOrderOf (component N p x - component N p y) = p^j := by
  let k := N.factorization p
  have hd : p^k ∣ N := Nat.ordProj_dvd ..
  have he : N = (N / p^k)*p^k := (Nat.div_mul_cancel hd).symm
  have : NeZero (p^k) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have hn : N / p^k ≠ 0 := left_ne_zero_of_mul (he ▸ NeZero.ne N : N / p^k * p^k ≠ 0)
  have hx' : (x : ZMod (p^k)).val = x := ZMod.val_natCast_of_lt (mem_digitSet.mp hx).1
  have hy' : (y : ZMod (p^k)).val = y := ZMod.val_natCast_of_lt (mem_digitSet.mp hy).1
  have hxy : (x : ZMod (p^k)) ≠ y := fun e =>
    hne (hx'.symm.trans ((congrArg ZMod.val e).trans hy'))
  obtain ⟨j,hj,ho⟩ := diff_order hp (mul_one (p^k)).symm hxy (by simp [Nat.ModEq,Nat.mod_one])
  have hz : addOrderOf (component N p x - component N p y) = p^j := by
    unfold component
    rw [← smul_sub]
    exact (FugledeCyclic.scaled_order he hn x y).trans ho
  refine ⟨j,(mem_Icc.mp hj).1,?_,hz⟩
  have hdiff := nonzero_at_digit_diff hp he h.2.1 hx hy
  have hzn : component N p x - component N p y ≠ 0 := by
    intro h0
    rw [h0,addOrderOf_zero] at hz
    exact (Nat.one_lt_pow (by have := (mem_Icc.mp hj).1; omega) hp.one_lt).ne hz
  have hz' := (h.vanish _ hzn).resolve_right (by unfold component; rw [← smul_sub]; exact hdiff)
  rwa [charSum_zero_iff,hz] at hz'

/-- One natural digit choice per prime of the size of A. -/
abbrev Labels (A D : Finset (ZMod N)) :=
  (p : A.card.primeFactors) → ↥(choices D p.val)

def digit (x : Labels A D) (p : ℕ) : ℕ :=
  if hp : p ∈ A.card.primeFactors then (x ⟨p,hp⟩).val else 0

def frequency (x : Labels A D) : ZMod N :=
  ∑ p ∈ A.card.primeFactors, component N p (digit x p)

theorem label_card (h : TilesWith N A D) : A.card = Fintype.card (Labels A D) := by
  have hp (p : A.card.primeFactors) : (choices D p.val).card = p.val ^ A.card.factorization p.val :=
    choices_card h (Nat.prime_of_mem_primeFactors p.property)
  unfold Labels
  rw [Fintype.card_pi]
  simp only [Fintype.card_coe,hp]
  rw [prod_coe_sort A.card.primeFactors (fun p => p ^ A.card.factorization p)]
  exact (Nat.prod_factorization_pow_eq_self (card_pos.mpr h.1).ne').symm

theorem frequency_zero (h : TilesWith N A D) (hm : Mixed A)
    (x y : Labels A D) (hne : x ≠ y) :
    ∑ z ∈ A, charPair N z (frequency x - frequency y) = 0 := by
  let S := A.card.primeFactors.filter (fun p => digit x p ≠ digit y p)
  have hS : S.Nonempty := by
    by_contra hn
    apply hne
    funext p
    apply Subtype.ext
    have he : digit x p.val = digit y p.val := by
      by_contra he
      exact hn ⟨_,mem_filter.mpr ⟨p.property,he⟩⟩
    simpa only [digit,dite_eq_left p.property] using he
  have hp (p) (hp : p ∈ S) := Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1
  let f := fun p => component N p (digit x p) - component N p (digit y p)
  have hsum : frequency x - frequency y = ∑ p ∈ S, f p := by
    unfold frequency
    rw [← sum_sub_distrib]
    symm
    apply sum_subset (filter_subset ..)
    intro p hmem hn
    have he : digit x p = digit y p := by_contra fun he => hn (mem_filter.mpr ⟨hmem,he⟩)
    unfold f; rw [he,sub_self]
  have hex (p) (hmem : p ∈ S) : ∃ j, 0 < j ∧ cyclotomic (p^j) ℤ ∣ mask A ∧ addOrderOf (f p) = p^j := by
    obtain ⟨hp',hn⟩ := mem_filter.mp hmem
    apply component_order h (Nat.prime_of_mem_primeFactors hp') _ _ hn
    · unfold digit; rw [dite_eq_left hp']; exact Subtype.property _
    · unfold digit; rw [dite_eq_left hp']; exact Subtype.property _
  choose! e he using hex
  rw [charSum_zero_iff,hsum,prime_sum_order f S e hp (fun p h => (he p h).2.2)]
  exact hm S e hS hp (fun p h => (he p h).1) (fun p h => (he p h).2.1)

theorem spectrum_of_mixed (h : TilesWith N A D) (hm : Mixed A) :
    IsSpectralPair N A (univ.image (frequency (A := A) (D := D))) := by
  have hi : Function.Injective (frequency (A := A) (D := D)) := by
    intro x y he
    by_contra hn
    have hz := frequency_zero h hm _ _ hn
    rw [he,sub_self] at hz
    exact (Nat.cast_ne_zero.mpr (card_pos.mpr h.1).ne' : (A.card : ℂ) ≠ 0) (by simpa using hz)
  refine ⟨h.1,?_,?_⟩
  · rw [card_image_of_injective _ hi,card_univ]; exact label_card h
  intro u hu v hv huv
  obtain ⟨x,_,rfl⟩ := mem_image.mp hu
  obtain ⟨y,_,rfl⟩ := mem_image.mp hv
  exact frequency_zero h hm x y (fun he => huv (congrArg _ he))

end Independent.Reverse
