module

public import Nematic.RadixCancel

/-!
# Short lists of explicit coefficients for the final inequality
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic.Batch

open Radix

abbrev Account := List (ℕ × ℤ)

def cash (v : ℕ → ℝ) (a : Account) :=
  (a.map fun z => (z.2:ℝ) * v z.1).sum

def printRow (b : ℕ) (z : ℕ × ℤ) : Panel :=
  ⟨1,(z.2 + 2^(b-1)).toNat + (z.1 <<< b)⟩

def pack (w b : ℕ) (a : Account) :=
  Panel.sum w (a.map (printRow b))

def inRange (w b : ℕ) (a : Account) := ∀ z ∈ a, |z.2| < 2^(b-1) ∧ z.1 < 2^(w-b)
instance (w b : ℕ) (a : Account) : Decidable (inRange w b a) := by unfold inRange; infer_instance

variable {w b : ℕ} {a : Account} {v : ℕ → ℝ}

@[simp] theorem cash_nil (v : ℕ → ℝ) : cash v [] = 0 := by simp [cash]
@[simp] theorem cash_cons (v : ℕ → ℝ) (z : ℕ × ℤ) (a : Account) :
    cash v (z::a) = (z.2:ℝ)*v z.1 + cash v a := by simp [cash]
@[simp] theorem cash_append (v : ℕ → ℝ) (a c : Account) :
    cash v (a++c) = cash v a + cash v c := by simp [cash]

theorem single_cost (hb : 0 < b) (hw : b ≤ w) (v : ℕ → ℝ)
    (z : ℕ × ℤ) (hz : |z.2| < 2^(b-1)) (hx : z.1 < 2^(w-b)) :
    (printRow b z).cost w b v = (z.2:ℝ) * v z.1 := by
  rw [abs_lt] at hz
  let t := (z.2 + 2^(b-1)).toNat
  have h₁ : (t:ℤ) = z.2 + 2^(b-1) := Int.toNat_of_nonneg (by omega)
  have h₂ : t < 2^b := by
    have he : (2:ℤ)^b = 2^(b-1)*2 := by rw [← pow_succ,Nat.sub_add_cancel hb]
    have hu : (t:ℤ) < 2^b := by omega
    exact_mod_cast hu
  have ht : t+2^b*z.1 < 2^w :=
    (fits h₂ hx).trans_eq (by rw [← pow_add,Nat.add_sub_of_le hw])
  have he : limb w (printRow b z).data 0 = t+2^b*z.1 := by
    rw [limb_eq,pow_zero,Nat.div_one,printRow,Nat.shiftLeft_eq,mul_comm z.1,Nat.mod_eq_of_lt ht]
  have hh : (t:ℝ) - 2^(b-1) = z.2 := by
    rw [sub_eq_iff_eq_add]
    exact_mod_cast h₁
  unfold Panel.cost
  rw [show (printRow b z).n = 1 from rfl,Finset.sum_range_one,he,
    (address h₂ z.1).1,(address h₂ z.1).2,hh]

theorem pack_cost (hb : 0 < b) (hw : b ≤ w) (v : ℕ → ℝ)
    (h : inRange w b a) :
    (pack w b a).cost w b v = cash v a := by
  rw [pack,Panel.sum_cost,List.map_map,cash]
  congr 1
  exact List.map_congr_left fun z hz => single_cost hb hw v z (h z hz).1 (h z hz).2

def Account.ok (w b : ℕ) (a : Account) := decide (0 < b ∧ b ≤ w ∧ inRange w b a)

theorem paid (v : ℕ → ℝ) (h : Account.ok w b a = true) :
    (pack w b a).cost w b v = cash v a := by
  simp only [Account.ok,decide_eq_true_eq] at h
  exact pack_cost h.1 h.2.1 v h.2.2

end Nematic.Batch
