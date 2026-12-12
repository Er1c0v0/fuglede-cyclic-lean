module
public import Fuglede.SizeBase

@[expose] public section
namespace Independent.Sizes
open Finset FugledeCyclic Matrix
open scoped MatrixOrder ComplexOrder

variable {N h c q K r : ℕ} [NeZero N] [NeZero h] [NeZero r] {A B : Finset (ZMod N)}

omit [NeZero r] in
theorem cap (hq : q.Prime) (he : N = h*r^2) (hh : h = q^2*K)
    (hcop : q.Coprime K) (_han : A.Nonempty) (ha : ¬q^2 ∣ A.card)
    (hi : Set.InjOn (red (N := N) h) ↑B)
    (hz : ∀ x ∈ B, ∀ y ∈ B, x ≠ y →
      addOrderOf (red h x-red h y) ∣ q^2 →
      ∑ z ∈ A, charPair N z (r^2 • (x-y)) = 0) : B.card ≤ q*K := by
  have : NeZero K := ⟨right_ne_zero_of_mul (hh ▸ NeZero.ne h : q^2*K ≠ 0)⟩
  have hd : q^2 ∣ N := by rw [he,hh]; exact dvd_mul_of_dvd_left (dvd_mul_right ..) _
  let J := pureZeroLevels N q 2 A
  have hj : J.card ≤ 1 := by
    by_contra! h
    exact ha ((pow_dvd_pow q (show 2 ≤ J.card from h)).trans (pureZeroLevels_dvd hq hd A))
  let f : B → (J → Fin q) × ZMod K := fun x =>
    (digitCode hq.pos 2 J (red h x.val).val, red K (red h x.val))
  have hin : Function.Injective f := by
    intro x y hxy
    apply Subtype.ext
    by_contra hne
    have hv : red h x.val ≠ red h y.val := fun e => hne (hi x.property y.property e)
    have hrem := (red_eq_iff (red h x.val) (red h y.val) (M := K)).mp (congrArg Prod.snd hxy)
    obtain ⟨l,hl,ho⟩ := diff_order hq hh hv hrem
    have horder : addOrderOf (r^2 • (x.val-y.val)) = q^l := by
      rw [scaled_order (he.trans (mul_comm ..)),red_sub (show h ∣ N from ⟨_,he⟩),ho]
    have hzero := hz _ x.property _ y.property hne (by rw [ho]; exact pow_dvd_pow q (mem_Icc.mp hl).2)
    have hjl : l ∈ J := (pureZero_iff hd hl horder).mpr hzero
    exact diff_digit hq hh hcop hl ho
      (congrArg Fin.val (congrFun (congrArg Prod.fst hxy) ⟨l,hjl⟩))
  have hle := Fintype.card_le_of_injective f hin
  rw [Fintype.card_prod,Fintype.card_coe,Fintype.card_fun,Fintype.card_coe,
    Fintype.card_fin,ZMod.card] at hle
  exact hle.trans (Nat.mul_le_mul_right _ (by simpa using Nat.pow_le_pow_right hq.pos hj))

theorem gram_columns {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (W : Matrix ι κ ℂ) (m : ℕ)
    (hs : W*Wᴴ*(W*Wᴴ) = (m : ℂ) • (W*Wᴴ))
    (hd : ∀ x, (Wᴴ*W) x x = m) : Wᴴ*W = (m : ℂ) • 1 := by
  let G := Wᴴ*W
  let E := G - (m : ℂ) • (1 : Matrix κ κ ℂ)
  have hh : Eᴴ = E := by simp [E,G]
  have ht : (G*G).trace = (m : ℂ)*G.trace := by
    unfold G
    rw [← Matrix.mul_assoc,trace_mul_cycle,← Matrix.mul_assoc W Wᴴ W,
      Matrix.mul_assoc (W*Wᴴ) W Wᴴ,hs,trace_smul,smul_eq_mul,trace_mul_comm]
  have hzero : (Eᴴ * E).trace = 0 := by
    rw [hh]
    have h1 : E.trace = 0 := by
      simp [Matrix.trace,E,G,hd]
    rw [show E * E = E * G - (m : ℂ) • E by
      conv_lhs => rhs; unfold E
      rw [Matrix.mul_sub,Matrix.mul_smul,Matrix.mul_one],
      trace_sub,trace_smul,h1,smul_zero,sub_zero]
    rw [show E * G = G * G - (m : ℂ) • G by
      unfold E; rw [Matrix.sub_mul,Matrix.smul_mul,Matrix.one_mul],
      trace_sub,trace_smul,smul_eq_mul,ht,sub_self]
  exact sub_eq_zero.mp (Matrix.conjTranspose_mul_self_eq_zero.mp
    ((posSemidef_conjTranspose_mul_self E).trace_eq_zero_iff.mp hzero))

omit [NeZero r] in
theorem unphase_free (hr : r.Prime) (he : N = h*r^2) (hc : r.Coprime h)
    (hs : IsSpectralPair N A B) (hf : Free h r A B)
    (w : ZMod N) (x) (hx : x ∈ fiber B r w) (y) (hy : y ∈ fiber B r w) (hne : x ≠ y) :
    ∑ z ∈ A, charPair N z (r^2 • (x-y)) = 0 := by
  let V := fiber B r w
  let W := strip h A V
  have hd : h ∣ N := ⟨_,he⟩
  have col (i j : V) : (Wᴴ * W) i j =
      ∑ z ∈ A, charPair N z (r^2 • (j.val-i.val)) := by
    rw [Matrix.mul_apply,← sum_coe_sort A]
    refine sum_congr rfl fun z _ => ?_
    rw [charPair_red (he.trans (mul_comm ..)),red_sub hd,charPair_sub,mul_comm]; rfl
  let S := rectangle A B r 2 h 1 w
  have row : W * Wᴴ = S := by
    ext i j
    have ht : (W * Wᴴ) i j =
        ∑ z ∈ V, charPair h (red h z) (red h i.val - red h j.val) := by
      rw [Matrix.mul_apply,← sum_coe_sort V]
      refine sum_congr rfl fun z _ => ?_
      rw [charPair_sub,charPair_comm (red h z.val) (red h i.val),
        charPair_comm (red h z.val) (red h j.val)]; rfl
    rw [ht]
    change _ = piece B r 2 h 1 w (i.val-j.val)
    rw [piece]
    split
    next ho =>
      rw [pow_one]
      simp only [charPair_red (he.trans (mul_comm ..)),red_sub hd,V]
    next ho =>
      have hlo : red r i.val ≠ red r j.val := by
        intro hle
        apply ho
        rw [block_iff hr he (by decide : 1 ≤ 2)]
        change red (r^1) i.val = red (r^1) j.val
        rwa [pow_one]
      exact hf _ i.property _ j.property hlo w
  have hsq : W * Wᴴ * (W * Wᴴ) = (A.card : ℂ) • (W * Wᴴ) := by
    rw [row]
    ext i j
    exact piece_mul hr he hc (by decide) hs.symm w 1 1 i j
  have hg := gram_columns W A.card hsq (fun i => by rw [col]; simp)
  rw [← col ⟨y,hy⟩ ⟨x,hx⟩,hg,Matrix.smul_apply,Matrix.one_apply,
    ite_eq_right (show (⟨y,hy⟩ : V) ≠ ⟨x,hx⟩ from
      fun e => hne (congrArg Subtype.val e.symm)),smul_zero]

end Independent.Sizes
