module

public import Nematic.BatchGram
public import Nematic.WireReflect

/-!
# Parallel evaluation of bond-reflected Gram forms
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic.Batch

open Radix
open Diagram

variable {n d w b p q r k : ℕ} {ω : State} {u : ℝ} {v : ℕ → ℝ}

def placed (back : Bool) (x : Data n) :=
  let z := x.bits 0 5
  ((x.bits 6 4).up 6).plus (if back then (Data.num _ 31).sub z else (Data.num _ 32).plus z)

theorem placed_eq (back : Bool) (x : Data n) (i : Fin n) :
    (placed back x).atRow i = projectSite back (x.atRow i) := by
  have hv : ((x.bits 6 4).atRow i) = x.atRow i / 64 % 16 := Data.at_bits i x (by decide)
  have hx : ((x.bits 0 5).atRow i) = x.atRow i % 32 := by
    rw [Data.at_bits _ _ (by decide),pow_zero,Nat.div_one]; rfl
  cases back <;> simp only [placed,Data.at_plus,Data.at_up i (x.bits 6 4) 6 (by decide),hv,hx,Data.at_sub,
    Data.at_num,projectSite,Bool.false_eq_true,ite_false,ite_true] <;> norm_num <;> omega

def acrossSide (back : Bool) (a : Input n) : Input n :=
  let w := a.word.map fun z => {z with a := placed back z.a}
  ⟨a.size, if back then w else reverse w⟩

theorem side_eq (back : Bool) (a : Input n) (i : Fin n) :
    (acrossSide back a).atRow i = projected back (a.atRow i) := by
  have he (w : List (Edge n)) :
      read i (w.map fun z => {z with a := placed back z.a}) =
        (read i w).map fun x => (projectSite back x.1,x.2) := by
    induction w with
    | nil => rfl
    | cons z w ih =>
      by_cases h : z.on.atRow i <;> simp [Edge.part,h,Edge.item,placed_eq,ih]
  cases back <;> simp only [Input.atRow,acrossSide,projected,Bool.false_eq_true,
    ite_false,ite_true,read_reverse,he]

def reflected (w b p q k r d : ℕ) (xs : List ℕ) (a : Input (2^d)) (z : Ticket (2^(d+d))) :=
  applyRows w b p k (matrix d q w p xs)
    (gridPair d d r (acrossSide false a) (acrossSide true a)) z

def reflectedOK (w b p q k r d : ℕ) (xs : List ℕ) (a : Input (2^d)) (z : Ticket (2^(d+d))) :=
  decide (Room q p w xs ∧ r ≤ 1023 ∧ b+16*(k+1) ≤ w) &&
  (acrossSide false a).safe.test && (acrossSide true a).safe.test &&
  ready b p k (gridPair d d r (acrossSide false a) (acrossSide true a)) z

theorem reflected_spec (ht : 0 ≤ 1-2*u) (hu : 0 ≤ u) (h : Minimizes (-u) 1 ω)
    (hs : PointGroup.Symmetric ω) (hv : Reads ω k v)
    {xs : List ℕ} {a : Input (2^d)} {z : Ticket (2^(d+d))}
    (hz : reflectedOK w b p q k r d xs a z = true) :
    0 ≤ tally w b (d+d) (reflected w b p q k r d xs a z) v := by
  simp only [reflectedOK,Bool.and_eq_true,decide_eq_true_eq] at hz
  obtain ⟨⟨⟨⟨hm,hr,hw⟩,ha⟩,hc⟩,hz⟩ := hz
  rw [reflected,pair_tally h.1 hs hv hr ha hc (stores_matrix d hm) hm.1 hw z hz]
  have he (i j : Fin (2^d)) : ((i:ℕ)+2^d*(j:ℕ))%2^d = i := (address i.isLt j).1
  have hf (i j : Fin (2^d)) : ((i:ℕ)+2^d*(j:ℕ))/2^d = j := (address i.isLt j).2
  simp only [he,hf,side_eq]
  exact matrix_sum (reflected_nn ht hu h r a.atRow) q xs

end Nematic.Batch
