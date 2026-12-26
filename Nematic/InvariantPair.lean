module

public import Nematic.IsotropicDrude

/-!
# The fourth-order invariant tensor in three real dimensions
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic.Components

open Matrix OrderMean

abbrev RankFour := C → C → C → C → ℝ

/-- Simultaneous change of all four indices, without any independence
or site-exchange assumption. -/
def Fixed (f : RankFour) : Prop :=
  ∀ (R : RMat), Frame R → ∀ a b c d, f a b c d =
    ∑ i, ∑ j, (R a i * R b j) * ∑ k, ∑ l, (R c k * R d l) * f i j k l

def pair (ω : State) (x y : Cell) : RankFour :=
  fun a b c d => (ω [(x,a,b),(y,c,d)]).re

theorem fixed {ω : State} (hi : Isotropic ω) (x y : Cell) :
    Fixed (pair ω x y) := by
  intro R hR a b c d
  have h := congrArg (fun m : State => (m [(x,a,b),(y,c,d)]).re) (hi R hR).symm
  simpa only [pair,turn,Fintype.sum_prod_type,Complex.re_sum,entry,
    Complex.re_ofReal_mul] using h

variable {f : RankFour}

def signed (σ : Equiv.Perm C) (s : C → ℝ) : RMat :=
  Matrix.of fun i j => if σ i = j then s i else 0

theorem signed_frame (σ : Equiv.Perm C) {s : C → ℝ} (hs : ∀ i, s i ^ 2 = 1) :
    Frame (signed σ s) := by
  rw [Frame,mul_eq_one_comm]
  ext i j
  rw [Matrix.mul_apply]
  by_cases hij : i = j
  · subst j
    simpa [signed,Matrix.one_apply,ite_mul,mul_ite,sq] using hs i
  simp [signed,ite_mul,mul_ite,hij]

theorem Fixed.permute (h : Fixed f) (σ : Equiv.Perm C) (a b c d) :
    f a b c d = f (σ a) (σ b) (σ c) (σ d) := by
  simpa [signed,ite_mul,mul_ite] using
    h _ (signed_frame σ (s:=fun _ => 1) (by simp)) a b c d

def parity (i j : C) : ℝ := if i=j then -1 else 1

theorem Fixed.sign (h : Fixed f) (i a b c d : C) :
    f a b c d =
      (parity i a * parity i b) * ((parity i c * parity i d) * f a b c d) := by
  have hs (j) : (parity i j)^2 = 1 := by unfold parity; split <;> norm_num
  let R := signed (Equiv.refl _) (parity i)
  have hz (p q u v : C) (w : ℝ) :
      R p u * R q v * w =
        if q=v then if p=u then parity i p * parity i q * w else 0 else 0 := by
    by_cases hp : p=u <;> by_cases hq : q=v <;> simp [R,signed,hp,hq]
  have hm := h R (signed_frame (Equiv.refl _) hs) a b c d
  simpa only [hz,Finset.sum_ite_eq,Finset.mem_univ,ite_true] using hm

theorem carry {a b : C} (hab : a ≠ b) :
    ∃ σ : Equiv.Perm C, σ 0 = a ∧ σ 1 = b := by
  let τ := Equiv.swap (0:C) a
  have hz : τ 0 = a := by simp [τ]
  have he : a ≠ τ 1 := fun h => (by decide : (0:C) ≠ 1) (τ.injective (hz.trans h))
  refine ⟨τ.trans (Equiv.swap (τ 1) b),?_,?_⟩
  · simp only [Equiv.trans_apply,hz,Equiv.swap_apply_of_ne_of_ne he hab]
  simp

def coeff (f : RankFour) (a b c d : C) : ℝ :=
  (if a=b then if c=d then f 0 0 1 1 else 0 else 0) +
  (if a=c then if b=d then f 0 1 0 1 else 0 else 0) +
  (if a=d then if b=c then f 0 1 1 0 else 0 else 0)

theorem Fixed.table (h : Fixed f) (a b c d : C) :
    f a b c d = if a=b ∧ a=c ∧ a=d then f 0 0 0 0 else coeff f a b c d := by
  by_cases hab : a = b
  · subst b
    by_cases hcd : c = d
    · subst d
      by_cases hac : a = c
      · subst c
        simpa using (h.permute (Equiv.swap 0 a) 0 0 0 0).symm
      obtain ⟨σ,e₀,e₁⟩ := carry hac
      simpa [coeff,e₀,e₁,hac] using (h.permute σ 0 0 1 1).symm
    have he := h.sign c a a c d
    by_cases ha : c = a
    · subst a
      simp [parity,hcd] at he
      simp [coeff,hcd]
      linarith
    simp [parity,hcd,ha] at he
    simp [coeff,hcd,Ne.symm ha]
    linarith
  obtain ⟨σ,e₀,e₁⟩ := carry hab
  by_cases hac : a=c
  · subst c
    by_cases hbd : b=d
    · subst d
      simpa [coeff,e₀,e₁,hab] using (h.permute σ 0 1 0 1).symm
    have he := h.sign b a b a d
    simp [parity,hbd,Ne.symm hab] at he
    simp [coeff,hab,hbd,Ne.symm hab]
    linarith
  by_cases had : a=d
  · subst d
    by_cases hbc : b=c
    · subst c
      simpa [coeff,e₀,e₁,hab] using (h.permute σ 0 1 1 0).symm
    have he := h.sign b a b c a
    simp [parity,hbc,Ne.symm hab] at he
    simp [coeff,hab,hac,hbc]
    linarith
  have he := h.sign a a b c d
  simp [parity,hab,hac,had] at he
  simp [coeff,hab,hac,had]
  linarith

set_option maxHeartbeats 1000000 in
theorem Fixed.diagonal (h : Fixed f) : f 0 0 0 0 = coeff f 0 0 0 0 := by
  obtain ⟨R,hR,h0⟩ := Response.frame_row
    (a:=![3/5,4/5,0]) (by norm_num [C,Fin.sum_univ_three]) 0
  have he := h R hR 0 0 0 0
  have aux : f = fun i j k l => if i=j ∧ i=k ∧ i=l then f 0 0 0 0 else coeff f i j k l := by
    funext i j k l
    exact h.table i j k l
  conv_rhs at he =>
    rw [aux]
  simp only [h0,C,Fin.sum_univ_three] at he
  norm_num [coeff] at he ⊢
  linarith

theorem Fixed.expand (h : Fixed f) (a b c d) :
    f a b c d = coeff f a b c d := by
  rw [h.table]
  split
  · rename_i hp
    obtain ⟨rfl,rfl,rfl⟩ := hp
    simpa [coeff] using h.diagonal
  rfl

end Nematic.Components
