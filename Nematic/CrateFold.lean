module

public import Nematic.CrateOuter

/-!
# Column extraction and verified assembly of rectangular tensors
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic.Crate

open Radix Finset


def joinRows (w : ℕ) (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => joinRows w f n ||| ((f n &&& ones w) <<< (w*n))

theorem and_self (w x : ℕ) : x &&& ones w = limb w x 0 := by simp [limb,ones]

theorem limb_ones (w x i : ℕ) :
    limb w (x &&& ones w) i = if i=0 then limb w x 0 else 0 := by
  rw [show x &&& ones w = trim w 1 x by simp [ones,trim],limb_trim]
  cases i <;> simp

theorem joinRows_limb (w : ℕ) (f : ℕ → ℕ) (n i : ℕ) :
    limb w (joinRows w f n) i = if i < n then limb w (f i) 0 else 0 := by
  induction n with
  | zero => simp [joinRows]
  | succ n ih =>
    rw [joinRows,limb_or,ih,limb_left,limb_ones]
    rcases lt_trichotomy i n with h|h|h
    · simp [h,show i < n+1 by omega,not_le.mpr h]
    · simp [h]
    · simp [not_lt.mpr h.le,h.le,show ¬i < n+1 by omega,show i-n≠0 by omega]

theorem digit {i n : ℕ} (hi : i < n) (w x k : ℕ) :
    limb w (limb (w*n) x k) i = limb w x (i+n*k) := by
  change limb w (trim w n (x >>> (w*n*k))) i = _
  rw [limb_mod hi,mul_assoc w n k,limb_right]

theorem joinRows_get {i j n m : ℕ} (hi : i < n) (hj : j < m) (w : ℕ) (f : ℕ → ℕ) :
    limb w (joinRows (w*n) f m) (i+n*j) = limb w (f j) i := by
  rw [← digit hi,joinRows_limb,ite_eq_left hj,digit hi,mul_zero,add_zero]

def testAll (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n+1 => testAll f n && f n

theorem all_spec {f : ℕ → Bool} {n : ℕ} (h : testAll f n = true) (i : ℕ) (hi : i < n) :
    f i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [testAll,Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|he
    · exact h.2
    · exact ih h.1 he

open Shape

variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z] [Shape X] [Shape Y] [Shape Z]

namespace Pack

def column (p : Pack (X × Y)) (y : Y) : Pack X :=
  ⟨p.width,col p.width (size X) p.data (pos y)⟩

theorem column_eq (p : Pack (X × Y)) (x : X) (y : Y) :
    (column p y).get x = p.get (x,y) := col_spec (Shape.lt x) ..

def tab (w : ℕ) (f : ℕ → ℕ) : Pack (X × Y) :=
  ⟨w,joinRows (w*size X) f (size Y)⟩

theorem tab_eq (w : ℕ) (f : ℕ → ℕ) (x : X) (y : Y) :
    (tab w f : Pack (X × Y)).get (x,y) = signed w (f (pos y)) (pos x) := by
  change signed w (joinRows (w*size X) f (size Y)) (pos x+size X*pos y) = _
  rw [signed,signed,joinRows_get (Shape.lt x) (Shape.lt y)]

end Pack
end Nematic.Crate
