module

public import Nematic.WireCharge
public import Nematic.CrateSum

/-!
# Signed mixtures of six coefficient tables
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic.Batch

open Radix
open Diagram
open Crate Crate.Shape Diagram.Square Finset


variable {X : Type} [Fintype X] [Shape X] {w p : ℕ}

/-- The two planar components only use the relevant permutation of the columns. -/
structure Six (X : Type) where
  line : Sign → Pack X
  plane : Bool → Pack X

def six (a : Sign → ℤ) (b : Bool → ℤ) :=
  ((a (true,true)+a (true,false))+(a (false,true)+a (false,false))) +
    (b true+b false)

theorem six_eq (a : Sign → ℤ) (b : Bool → ℤ) : six a b = (∑ i, a i) + ∑ j, b j := by
  simp only [six,Fintype.sum_prod_type,Fintype.sum_bool]

namespace Six

def narrow (p : ℕ) (x : Six X) :=
  let a := fun i => (x.line i).width+5 ≤ p
  let b := fun i => (x.plane i).width+5 ≤ p
  decide (a (true,true) ∧ a (true,false) ∧ a (false,true) ∧ a (false,false) ∧
    b true ∧ b false)

omit [Fintype X] [Shape X] in
theorem narrow_spec {x : Six X} (h : x.narrow p = true) :
    (∀ i, (x.line i).width+5 ≤ p) ∧ (∀ i, (x.plane i).width+5 ≤ p) := by
  simp only [narrow,decide_eq_true_eq] at h
  constructor
  · rintro ⟨(_|_),(_|_)⟩ <;> tauto
  · rintro (_|_) <;> tauto

def digit (a : Pack X) (i : ℕ) := signed a.width a.data i

def item (x : Six X) (g : G) (i : ℕ) :=
  six (fun s => char g s * digit (x.line s) i) (fun j => coeff g j * digit (x.plane j) i)

def blend (x : Six X) (w p : ℕ) (g : G) :=
  write w p (Shape.size X) <| six (fun s => char g s * (x.line s).expand w)
    (fun i => coeff g i * (x.plane i).expand w)

theorem mul_bit (u : Bool) (v : ℤ) : |bit u * v| = |v| := by cases u <;> simp [bit]

variable {x : Six X}

omit [Fintype X] [Shape X] in
theorem small (h : x.narrow p = true) (g : G) (i : ℕ) :
    |x.item g i| < 2^(p-1) := by
  obtain ⟨ha,hb⟩ := narrow_spec h
  have hn := hb true
  have ht (a : Pack X) (v : Bool) (h : a.width+5 ≤ p) :
      |bit v * digit a i| ≤ (2:ℤ)^(p-5) := by
    rw [mul_bit]
    exact (signed_bound ..).trans (pow_le_pow_right₀ (by decide) (by omega))
  unfold item
  rw [six_eq]
  refine (abs_add_le ..).trans_lt ((add_le_add (abs_sum_le_sum_abs ..)
    (abs_sum_le_sum_abs ..)).trans_lt ?_)
  refine (add_le_add (sum_le_sum fun s _ => ht _ _ (ha s))
    (sum_le_sum fun j _ => ht _ _ (hb j))).trans_lt ?_
  rw [show p-1 = (p-5)+4 by omega,pow_add]
  have hz : 0 < (2:ℤ)^(p-5) := by positivity
  simp
  linarith

theorem stores (h : x.narrow p = true) (hp : 0 < p) (hw : p ≤ w) (g : G) :
    Stores w p (Shape.size X) (x.blend w p g) (x.item g) := by
  obtain ⟨ha,hb⟩ := narrow_spec h
  have e (a : Pack X) (u : ℤ) (h : a.width+5 ≤ p) :
      u * a.expand w = Radix.encode w (Shape.size X) (fun z => u * digit a z) := by
    rw [Pack.expand,line_spec (hp.trans_le hw) (by omega)]
    simp [Radix.encode,digit,mul_sum,mul_assoc]
  have he : x.blend w p g = write w p (Shape.size X) (Radix.encode w (Shape.size X) (x.item g)) := by
    unfold blend six
    simp only [e _ _ (ha _),e _ _ (hb _),← encode_add]
    rfl
  rw [he]
  exact stores_of_encode hp hw (fun i _ => small h g i)

end Six
end Nematic.Batch
