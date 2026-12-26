module

public import Nematic.CrateFold

/-!
# Transpose of packed matrices and their contiguous subblocks
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic.Crate

open Radix Finset


variable {w i j n m k : ℕ}

def columns (w n m x r : ℕ) :=
  widen (layers n) w (w*m) (limb (w*n) x r)

def turn (w n m x : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => turn w n m x k ||| (columns w n m x k <<< (w*k))

theorem columns_limb (hi : i < n) (hj : j < m) (w x r : ℕ) :
    limb w (columns w n m x r) (j+m*i) =
      if j=0 then limb w x (i+n*r) else 0 := by
  by_cases hw : w = 0
  · simp [hw,limb_eq,Nat.mod_one]
  have hm : 0 < m := by omega
  rw [← digit hj,columns,widen_eq (Nat.mul_pos (by omega) hm)
    (Nat.le_mul_of_pos_right w hm) (hi.trans_le (deep _)),digit hi]
  have hl := Radix.lt w x (i+n*r)
  by_cases he : j=0
  · simp [he,limb_eq w (limb w x (i+n*r)) 0,Nat.mod_eq_of_lt hl]
  · have hz : limb w x (i+n*r) < (2^w)^j := hl.trans_le
      (le_self_pow₀ (show 1 ≤ (2:ℕ)^w from Nat.one_le_pow _ _ (by decide)) he)
    rw [ite_eq_right he,limb_eq w (limb ..),Nat.div_eq_of_lt hz,Nat.zero_mod]

theorem spread_column (hi : i < n) (hj : j < m) (hk : k < m) (w x : ℕ) :
    limb w (columns w n m x k <<< (w*k)) (j+m*i) =
      if j=k then limb w x (i+n*j) else 0 := by
  rw [limb_left]
  rcases le_or_gt k j with h|h
  · rw [ite_eq_left (by omega : k ≤ j+m*i),show j+m*i-k=j-k+m*i by omega,
      columns_limb hi (by omega : j-k < m)]
    by_cases e : j=k
    · simp [e]
    · rw [ite_eq_right e,ite_eq_right (by omega : j-k≠0)]
  rw [ite_eq_right h.ne]
  cases i with
  | zero => simp [not_le.mpr h]
  | succ i =>
    rw [Nat.mul_succ,ite_eq_left (by omega : k ≤ j+(m*i+m)),
      show j+(m*i+m)-k=j+m-k+m*i by omega,
      columns_limb (by omega : i<n) (by omega : j+m-k < m),ite_eq_right (by omega : j+m-k≠0)]

theorem turn_aux (hi : i < n) (hj : j < m) (hk : k ≤ m) (w x : ℕ) :
    limb w (turn w n m x k) (j+m*i) = if j<k then limb w x (i+n*j) else 0 := by
  induction k with
  | zero => simp [turn]
  | succ k ih =>
    rw [turn,limb_or,ih (by omega),spread_column hi hj hk]
    rcases lt_trichotomy j k with h|h|h
    · simp [h,h.ne,show j<k+1 by omega]
    · simp [h]
    · simp [h.ne',not_lt.mpr h.le,show ¬ j<k+1 by omega]

def transpose (w n m x : ℕ) := turn w n m x m

theorem transpose_eq (hi : i < n) (hj : j < m) (w x : ℕ) :
    limb w (transpose w n m x) (j+m*i) = limb w x (i+n*j) := by
  rw [transpose,turn_aux hi hj le_rfl,ite_eq_left hj]
open Shape

variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z] [Shape X] [Shape Y] [Shape Z]


def Pack.flip (p : Pack (X × Y)) : Pack (Y × X) :=
  ⟨p.width,transpose p.width (size X) (size Y) p.data⟩

theorem Pack.flip_eq (p : Pack (X × Y)) (x : X) (y : Y) :
    p.flip.get (y,x) = p.get (x,y) := by
  exact congrArg (fun z : ℕ => (z:ℤ) - 2^(p.width-1))
    (transpose_eq (Shape.lt x) (Shape.lt y) p.width p.data)


def fold (w n m e x : ℕ) :=
  let b := n*(m*m)
  joinRows (w*b) (fun j => transpose (w*n) m m (col w b x j)) e

theorem fold_eq {a b c h e : ℕ} (ha : a < n) (hb : b < m) (hc : c < m) (hh : h < e)
    (w x : ℕ) :
    limb w (fold w n m e x) (a+n*c+n*m*(b+m*h)) =
      limb w x (a+n*b+n*m*(c+m*h)) := by
  rw [fold,show a+n*c+n*m*(b+m*h) = a+n*(c+m*b) + n*(m*m)*h by ring,
    joinRows_get (fits ha (fits hc hb)) hh,← digit ha,transpose_eq hb hc,digit ha,col,
    digit (fits ha (fits hb hc))]
  congr 1
  ring

def Pack.foldLegs (p : Pack ((X × Y) × (Y × Z))) : Pack ((X × Y) × (Y × Z)) :=
  ⟨p.width,fold p.width (size X) (size Y) (size Z) p.data⟩

theorem Pack.foldLegs_eq (p : Pack ((X × Y) × (Y × Z))) (x : X) (y u : Y) (z : Z) :
    p.foldLegs.get ((x,u),(y,z)) = p.get ((x,y),(u,z)) := by
  exact congrArg (fun t : ℕ => (t:ℤ) - 2^(p.width-1))
    (fold_eq (Shape.lt x) (Shape.lt y) (Shape.lt u) (Shape.lt z) p.width p.data)

end Nematic.Crate
