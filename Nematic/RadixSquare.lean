module

public import Nematic.RadixOuter

/-!
# Exact positive semidefinite blocks from packed integer factors
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic.Radix

open Finset

def fromRows (d p w : ℕ) (xs : List ℕ) :=
  (xs.map fun x => line d p w x * line d p (w * (1 <<< d)) x).sum

def entry (p : ℕ) (xs : List ℕ) (i j : ℕ) :=
  (xs.map fun x => signed p x i * signed p x j).sum

def matrix (d p w b : ℕ) (xs : List ℕ) :=
  write w b (1 <<< (d+d)) (fromRows d p w xs)

variable {w n p b c i j d : ℕ} {xs : List ℕ}

theorem fromRows_eq (hw : 0 < w) (hp : p ≤ w) (d : ℕ) (xs : List ℕ) :
    fromRows d p w xs =
      encode w (2^d*2^d) (fun t => entry p xs (t%2^d) (t/2^d)) := by
  induction xs with
  | nil => simp [fromRows,entry,encode]
  | cons x xs ih =>
    have hg : 0 < w * 2^d := by positivity
    have he : p ≤ w * 2^d := hp.trans (Nat.le_mul_of_pos_right _ (by positivity))
    rw [fromRows,List.map_cons,List.sum_cons,← fromRows,Nat.shiftLeft_eq,one_mul,
      line_eq hw hp,line_eq hg he,outer,ih,← encode_add]
    simp only [entry,List.map_cons,List.sum_cons]

theorem entry_le (p i j : ℕ) (xs : List ℕ) :
    |entry p xs i j| ≤ (xs.length:ℤ) * (2^p*2^p) := by
  induction xs with
  | nil => simp [entry]
  | cons x xs ih =>
    have he := mul_le_mul (signed_bound p x i) (signed_bound p x j) (abs_nonneg _) (by positivity)
    rw [entry,List.map_cons,List.sum_cons,← entry,List.length_cons,Nat.cast_add,Nat.cast_one,
      add_comm (xs.length:ℤ),add_mul,one_mul]
    exact (abs_add_le _ _).trans (add_le_add (by rw [abs_mul]; exact he) ih)

def Room (p b w : ℕ) (xs : List ℕ) :=
  0 < b ∧ b ≤ w ∧ p ≤ w ∧ xs.length * ((2:ℕ)^p*2^p) < 2^(b-1)

instance (p b w : ℕ) (xs : List ℕ) : Decidable (Room p b w xs) := by unfold Room; infer_instance

theorem matrix_eq (h : Room p b w xs) (hi : i < 2^d) (hj : j < 2^d) :
    (limb w (matrix d p w b xs) (i+2^d*j):ℤ) =
      entry p xs i j + 2^(b-1) := by
  obtain ⟨hb,hb',hp,hx⟩ := h
  have hw := hb.trans_le hb'
  rw [matrix,Nat.shiftLeft_eq,one_mul,pow_add,fromRows_eq hw hp,
    recover hw hb hb' (fun t _ => (entry_le _ _ _ xs).trans_lt (by exact_mod_cast hx))
      (fits hi hj),(address hi j).1,(address hi j).2]

/-- The kernel may itself depend on the unknown state. -/
def Nonneg (n : ℕ) (m : ℕ → ℕ → ℝ) :=
  ∀ v : ℕ → ℝ, 0 ≤ ∑ i ∈ range n, ∑ j ∈ range n, v i * v j * m i j

theorem fromRows_nonneg {m : ℕ → ℕ → ℝ} (h : Nonneg n m) (p : ℕ) (xs : List ℕ) :
    0 ≤ ∑ i ∈ range n, ∑ j ∈ range n, (entry p xs i j:ℝ) * m i j := by
  induction xs with
  | nil => simp [entry]
  | cons x xs ih =>
    have he (i j : ℕ) : entry p (x::xs) i j = signed p x i * signed p x j + entry p xs i j := rfl
    simp only [he,Int.cast_add,Int.cast_mul,add_mul,sum_add_distrib]
    exact add_nonneg (h fun i => signed p x i) ih

theorem matrix_nonneg {m : ℕ → ℕ → ℝ} (hm : Nonneg (2^d) m) (h : Room p b w xs) :
    0 ≤ ∑ t ∈ range (2^(d+d)),
      ((limb w (matrix d p w b xs) t:ℝ) - 2^(b-1)) * m (t%2^d) (t/2^d) := by
  rw [pow_add,rectangle,sum_comm]
  apply (fromRows_nonneg hm p xs).trans_eq
  refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
  have he := matrix_eq h (mem_range.mp hi) (mem_range.mp hj)
  have hr : (limb w (matrix d p w b xs) (i+2^d*j):ℝ) - 2^(b-1) = (entry p xs i j:ℝ) := by
    rw [sub_eq_iff_eq_add]
    exact_mod_cast he
  rw [hr,(address (mem_range.mp hi) j).1,(address (mem_range.mp hi) j).2]

end Nematic.Radix
