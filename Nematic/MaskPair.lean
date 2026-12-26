module

public import Nematic.MaskBonds
public import Nematic.ReflectedSpin

/-!
# Reading static and bond-reflected tests with one site per word
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic.Mask

open Finset Spectral
open RP


def pol (t : Bool) : ℝ := if t then 1 else -1
def probe (z : Cell) (a : Ind) (k : C) : Word Cell :=
  if k=0 then [(z,a)] else if k=1 then [(z,a.swap)] else []

def load (t : Bool) (a : Ind) (k : C) : ℝ :=
  if k=0 then 1 else if k=1 then pol t else if t && a.1 == a.2 then -2/3 else 0

def base (ω : State) (t : Bool) (x y : Cell) :=
  if t then 20*qCorr ω x y else 12*dCorr ω x y

variable {ω : State}

theorem trace_id (h : Local ω) (x : Cell) :
    ∑ a : C, (ω [(x,a,a)]).re = 1 := by
  simpa using congrArg Complex.re ((Diagram.erase h [] [] x).trans h.unit)

theorem term_pair (ω : State) (t : Bool) (a : Ind) (x y : Cell) :
    ∑ u, ∑ v, load t a u * load t a v * (ω (probe x a u ++ probe y a v)).re =
    (ω [(x,a),(y,a)]).re + (ω [(x,a.swap),(y,a.swap)]).re +
    pol t * ((ω [(x,a),(y,a.swap)]).re + (ω [(x,a.swap),(y,a)]).re) +
    (if t ∧ a.1 = a.2 then
      4/9 * (ω []).re - 4/3 * ((ω [(x,a)]).re + (ω [(y,a)]).re) else 0) := by
  rcases a with ⟨i,j⟩
  by_cases h : i=j
  · subst j
    cases t <;> norm_num [load,probe,pol,C,Fin.sum_univ_three]; ring
  cases t <;> norm_num [load,probe,pol,C,Fin.sum_univ_three,h] <;> ring

theorem all_pair (h : Local ω) (t : Bool) (x y : Cell) :
    (∑ a, ∑ u, ∑ v, load t a u * load t a v *
      (ω (probe x a u ++ probe y a v)).re) = base ω t x y := by
  let f (a b : Ind) := (ω [(x,a),(y,b)]).re
  have he : (∑ a : Ind, f a.swap a) = ∑ a : Ind, f a a.swap :=
    Mirror.sum_swap (fun a => f a a.swap)
  have hh : (∑ a : Ind, f a.swap a.swap) = ∑ a : Ind, f a a :=
    Mirror.sum_swap (fun a => f a a)
  simp only [f] at he hh
  simp only [term_pair,sum_add_distrib,← mul_sum,hh,he]
  cases t <;> simp [Fintype.sum_prod_type,h.unit,pol,base,qCorr_local h,dCorr,
    repaintMean,transMean,sum_sub_distrib,sum_add_distrib,← mul_sum,trace_id h,C] <;> ring


def firstWord (m : Bool) (x : Cell) (a : Ind) (u : C) :=
  if m then probe x a u else adjW (probe x a u)

def secondSite (m : Bool) (x : Cell) := if m then RP.reflect x else x

def factor (m t : Bool) : ℝ := if m then 1 else pol t

theorem weighted (m t : Bool) (a : Ind) (x y : Cell) (v : C) :
    ∑ u, load t a u * load t a v * (ω (firstWord m x a u ++ probe y a v)).re =
    factor m t * ∑ u, load t a u * load t a v * (ω (probe x a u ++ probe y a v)).re := by
  generalize load t a v = c
  generalize probe y a v = z
  cases m
  · cases t <;> simp only [Fin.sum_univ_three,firstWord,factor,probe,load,pol,
      Bool.false_eq_true,ite_false,ite_true] <;>
      norm_num [adjW,flipW,load,pol]; ring
  · simp [factor,firstWord]

theorem measured (h : Local ω) (m t : Bool) (x y : Cell) (s r : ℝ) :
    (∑ a, ∑ u, ∑ v, s * load t a u * (r * load t a v) *
      (ω (firstWord m x a u ++ probe y a v)).re) = s*r*(factor m t * base ω t x y) := by
  rw [← all_pair h]
  have hs (a : Ind) (u v : C) (z : ℝ) :
      s*load t a u * (r*load t a v) * z = s*r*(load t a u * load t a v * z) := by ring
  simp only [hs,← mul_sum]
  congr 1
  rw [mul_sum]
  apply sum_congr rfl
  intro a _
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  simp only [weighted,← mul_sum]

variable {J : ℝ} {I : Type} [Fintype I]

theorem one_test (h : Minimizes J 1 ω) (ht : 0 ≤ 1+2*J) (hu : 0 ≤ -J)
    (m t : Bool) (a : Ind) (x : I → Cell) (p : I → ℝ)
    (hx : ∀ i, 0 ≤ (x i).1) :
    0 ≤ ∑ i, ∑ j, ∑ u, ∑ v, p i * load t a u * (p j * load t a v) *
      (ω (firstWord m (x i) a u ++ probe (secondSite m (x j)) a v)).re := by
  let w : I × C → Word Cell := fun z => probe (x z.1) a z.2
  let f : I × C → ℝ := fun z => p z.1 * load t a z.2
  have hp :
      0 ≤ ∑ i : I × C, ∑ j : I × C, f i * f j *
        (ω (firstWord m (x i.1) a i.2 ++ probe (secondSite m (x j.1)) a j.2)).re := by
    cases m
    · exact Diagram.words_nn h.1.1 w f
    let T : RP.Packet := ⟨I × C,univ,f,w,by
      intro z _
      unfold w probe
      split_ifs <;> simp [RP.north,hx]⟩
    have hr (z : I × C) :
        relabel RP.reflect (w z) = probe (RP.reflect (x z.1)) a z.2 := by
      unfold w probe
      split_ifs <;> rfl
    have hv := RP.reflect_pos (u:=-J) (by linarith) hu
      (by simpa using h : Minimizes (- -J) 1 ω) T
    simp only [RP.Packet.pairing,T,hr] at hv
    exact hv
  simp only [Fintype.sum_prod_type (α₁:=I) (α₂:=C)] at hp
  refine hp.trans_eq (sum_congr rfl fun i _ => ?_)
  exact sum_comm

theorem reflection_test (h : Minimizes J 1 ω) (ht : 0 ≤ 1+2*J) (hu : 0 ≤ -J)
    (m t : Bool) (x : I → Cell) (p : I → ℝ) (hx : ∀ i, 0 ≤ (x i).1) :
    0 ≤ ∑ i, ∑ j, p i * p j *
      (factor m t * base ω t 0 (secondSite m (x j) - x i)) := by
  have hp := sum_nonneg (s:=univ) fun a _ => one_test h ht hu m t a x p hx
  rw [sum_comm] at hp
  refine hp.trans_eq (sum_congr rfl fun i _ => ?_)
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [measured h.1.1]
  simp only [base,← h.1.qdiff (x i) (secondSite m (x j)),
    ← h.1.ddiff (x i) (secondSite m (x j))]

end Nematic.Mask
