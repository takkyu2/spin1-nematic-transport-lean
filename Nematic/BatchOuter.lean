module

public import Nematic.BatchFrame

/-!
# Rectangular integer products for unequal numbers of columns
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic.Batch

open Radix

open Finset

variable {w p q t d e : ℕ} {xs ys : List ℕ}

def dots (q : ℕ) (xs ys : List ℕ) (i j : ℕ) :=
  (List.zipWith (fun x y => signed q x i * signed q y j) xs ys).sum

def extend (d e q w : ℕ) (xs ys : List ℕ) :=
  (List.zipWith (fun x y => line d q w x * line e q (w*(1 <<< d)) y) xs ys).sum

def across (d e q w p : ℕ) (xs ys : List ℕ) :=
  write w p (1 <<< (d+e)) (extend d e q w xs ys)

def intensity (q : ℕ) (xs : List ℕ) (z i : ℕ) := (signed q (xs[z]?.getD 0) i : ℝ)

theorem dots_eq (hx : xs.length = t) (hy : ys.length = t) (q i j : ℕ) :
    (dots q xs ys i j:ℝ) = ∑ z ∈ range t, intensity q xs z i * intensity q ys z j := by
  induction t generalizing xs ys with
  | zero =>
    simp [List.length_eq_zero_iff.mp hx,List.length_eq_zero_iff.mp hy,dots]
  | succ t ih =>
    cases xs with
    | nil => simp at hx
    | cons x xs =>
      cases ys with
      | nil => simp at hy
      | cons y ys =>
        simp only [List.length_cons,Nat.succ.injEq] at hx hy
        rw [sum_range_succ',dots,List.zipWith_cons_cons,List.sum_cons,← dots,Int.cast_add,
          Int.cast_mul,ih hx hy,add_comm]
        simp [intensity]

theorem dots_le (xs ys : List ℕ) (q i j : ℕ) :
    |dots q xs ys i j| ≤ (xs.length:ℤ) * (2^q * 2^q) := by
  induction xs generalizing ys with
  | nil => simp [dots]
  | cons x xs ih =>
    cases ys with
    | nil => simp [dots]
    | cons y ys =>
      have he := mul_le_mul (signed_bound q x i) (signed_bound q y j) (abs_nonneg _) (by positivity)
      rw [dots,List.zipWith_cons_cons,List.sum_cons,← dots,List.length_cons,Nat.cast_add,
        Nat.cast_one,add_comm (xs.length:ℤ),add_mul,one_mul]
      exact (abs_add_le _ _).trans (add_le_add (by rw [abs_mul]; exact he) (ih ys))

theorem extend_eq (hw : 0 < w) (hq : q ≤ w) (d e : ℕ) (xs ys : List ℕ) :
    extend d e q w xs ys =
      encode w (2^d*2^e) (fun j => dots q xs ys (j%2^d) (j/2^d)) := by
  induction xs generalizing ys with
  | nil => simp [extend,encode,dots]
  | cons x xs ih =>
    cases ys with
    | nil => simp [extend,encode,dots]
    | cons y ys =>
      have hg : 0 < w * 2^d := by positivity
      have he : q ≤ w * 2^d := hq.trans (Nat.le_mul_of_pos_right _ (by positivity))
      rw [extend,List.zipWith_cons_cons,List.sum_cons,← extend,Nat.shiftLeft_eq,one_mul,
        line_eq hw hq,line_eq hg he,outer,ih,← encode_add]
      simp only [dots,List.zipWith_cons_cons,List.sum_cons]

theorem stores_across (d e : ℕ) (h : Room q p w xs) (ys : List ℕ) :
    Stores w p (2^(d+e)) (across d e q w p xs ys)
      (fun j => dots q xs ys (j%2^d) (j/2^d)) := by
  obtain ⟨hp,hw,hq,ht⟩ := h
  rw [across,Nat.shiftLeft_eq,one_mul,pow_add,extend_eq (hp.trans_le hw) hq]
  exact stores_of_encode hp hw (fun j _ => (dots_le ..).trans_lt (by exact_mod_cast ht))

end Nematic.Batch
