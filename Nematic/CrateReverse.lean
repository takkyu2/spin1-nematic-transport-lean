module

public import Nematic.CrateOuter

/-!
# Reversal of a signed vector by swapping pairs of adjacent blocks
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic.Crate

open Radix Finset


variable {w i n : ℕ}

def shuffle (w n x : ℕ) :=
  let m := splash (w*2) n (ones w)
  ((x &&& m) <<< w) ||| ((x >>> w) &&& m)

theorem shuffle_eq (hw : 0 < w) (hi : i < n) (x : ℕ) :
    limb w (shuffle w n x) (2*i) = limb w x (2*i+1) ∧
    limb w (shuffle w n x) (2*i+1) = limb w x (2*i) := by
  let m := splash (w*2) n (ones w)
  have hm (y j) (hj : j < n) :
      limb w (y &&& m) (2*j) = limb w y (2*j) ∧
      limb w (y &&& m) (2*j+1) = 0 := by
    rw [even,odd,even,limb_and]
    dsimp [m]
    rw [limb_splash (by omega) (ones_lt (by omega)) hj,ones_eq,
      Nat.and_two_pow_sub_one_eq_mod]
    exact ⟨Nat.mod_eq_of_lt (Nat.mod_lt _ (by positivity)),Nat.div_eq_of_lt
      (Nat.mod_lt _ (by positivity))⟩
  have hs (y j : ℕ) : limb w (y <<< w) j = if 1 ≤ j then limb w y (j-1) else 0 := by
    simpa using limb_left w y j 1
  have ht (y j : ℕ) : limb w (y >>> w) j = limb w y (j+1) := by
    simpa using limb_right w y j 1
  change limb w (((x &&& m) <<< w) ||| ((x >>> w) &&& m)) (2*i) = _ ∧
    limb w (((x &&& m) <<< w) ||| ((x >>> w) &&& m)) (2*i+1) = _
  rw [limb_or,limb_or,(hm _ i hi).1,(hm _ i hi).2,ht,hs,hs,
    ite_eq_left (by omega : 1 ≤ 2*i+1),Nat.add_sub_cancel,(hm x i hi).1,Nat.or_zero]
  refine ⟨?_,rfl⟩
  cases i with
  | zero => simp
  | succ i =>
    rw [ite_eq_left (by omega : 1 ≤ 2*(i+1)),show 2*(i+1)-1=2*i+1 by omega,
      (hm x i (by omega)).2,Nat.zero_or]

def backward (x : ℕ) : ℕ → ℕ → ℕ
  | 0,_ => x
  | d+1,w => shuffle w (1 <<< d) (backward x d (w*2))

theorem backward_eq (hw : 0 < w) {d : ℕ} (hi : i < 2^d) (x : ℕ) :
    limb w (backward x d w) i = limb w x (2^d-1-i) := by
  induction d generalizing i w with
  | zero => simp [show i=0 by simpa using hi,backward]
  | succ d ih =>
    rw [backward,Nat.shiftLeft_eq,one_mul,pow_succ]
    rw [pow_succ] at hi
    have ht := shuffle_eq hw (by omega : i/2 < 2^d) (backward x d (w*2))
    have hn := ih (w:=w*2) (i:=i/2) (by omega) (by omega)
    rcases show i = 2*(i/2) ∨ i = 2*(i/2)+1 by omega with he|he
    · conv_lhs => arg 3; rw [he]
      rw [ht.1,show 2^d*2-1-i=2*(2^d-1-i/2)+1 by omega,odd,hn,odd]
    · conv_lhs => arg 3; rw [he]
      rw [ht.2,show 2^d*2-1-i=2*(2^d-1-i/2) by omega,even,hn,even]

def reverse (w n x : ℕ) :=
  backward x (layers n) w >>> (w*((1 <<< layers n)-n))

theorem reverse_eq (hw : 0 < w) (hi : i < n) (x : ℕ) :
    signed w (reverse w n x) i = signed w x (n-1-i) := by
  have := deep n
  rw [signed,signed,reverse,limb_right,Nat.shiftLeft_eq,one_mul,
    backward_eq hw (by omega),show 2^layers n-1-(i+(2^layers n-n))=n-1-i by omega]

end Nematic.Crate
