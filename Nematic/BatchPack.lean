module

public import Nematic.BatchCheck
public import Nematic.RadixSquare

/-!
# Encoding the surviving words as exact integer keys
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic.Batch

open Radix
open Diagram

variable {n d w k : ℕ}

def Edge.ok (z : Edge n) : Flag n :=
  z.on.inv.either (((z.a.ge (Data.num n 1)).both ((Data.num n 1023).ge z.a)).both
    (((Data.num n 7).ge z.r).both ((Data.num n 7).ge z.c)))

def Edge.code (z : Edge n) :=
  select z.on.x (extract 16 n z.a.x 0 10 + 1024 * extract 16 n z.r.x 0 3 +
    8192 * extract 16 n z.c.x 0 3) 0

def letter (x : ℕ) : Wires :=
  if x = 0 then [] else [(x%1024,x/1024%8,x/8192)]

variable (i : Fin n) (z : Edge n)

theorem Edge.code_eq :
    limb 16 z.code i = if z.on.atRow i then z.a.atRow i % 1024 +
      1024 * (z.r.atRow i%8) + 8192 * (z.c.atRow i%8) else 0 := by
  have he (x : Data n) (b : ℕ) (hb : b ≤ 15) (j) (hj : j < n) :
      limb 16 (extract 16 n x.x 0 b) j = x.atRow ⟨j,hj⟩ % 2^b := by
    rw [Radix.slice hj (by decide) (by omega),Data.atRow,show 32768 = (2:ℕ)^15 by decide,
      Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow _ hb)]
    simp
  have hr (j) (hj : j<n) : 1024 * limb 16 (extract 16 n z.r.x 0 3) j < 2^16 := by
    rw [he z.r 3 (by decide) j hj]; omega
  have hc (j) (hj : j<n) : 8192 * limb 16 (extract 16 n z.c.x 0 3) j < 2^16 := by
    rw [he z.c 3 (by decide) j hj]; omega
  have hu (j) (hj : j<n) : limb 16 (extract 16 n z.a.x 0 10) j +
      limb 16 (1024 * extract 16 n z.r.x 0 3) j < 8192 := by
    rw [limb_mul hr hj,he _ _ (by decide) _ hj,he _ _ (by decide) _ hj]; omega
  have hu' (j) (hj : j<n) := (hu j hj).trans (by decide : (8192:ℕ) < 2^16)
  have hv (j) (hj : j<n) : limb 16 (extract 16 n z.a.x 0 10 + 1024 * extract 16 n z.r.x 0 3) j +
      limb 16 (8192 * extract 16 n z.c.x 0 3) j < 2^16 := by
    rw [limb_add hu' hj,limb_mul hc hj,he z.c _ (by decide) _ hj]; have := hu j hj; omega
  unfold code
  split
  next h =>
    rw [when_set (show limb 16 z.on.x i = _ from h),limb_add hv i.isLt,limb_add hu' i.isLt,
      limb_mul hr i.isLt,limb_mul hc i.isLt,he _ _ (by decide) _ i.isLt,
      he _ _ (by decide) _ i.isLt,he _ _ (by decide) _ i.isLt]
    rfl
  next h => rw [when_clear (z.on.unset i h)]; simp [limb]

theorem Edge.letter_eq (h : z.ok.atRow i) :
    letter (limb 16 z.code i) = z.part i := by
  by_cases hz : z.on.atRow i
  · simp [ok,hz] at h
    simp only [code_eq,letter,part,hz,ite_true,item]
    split <;> simp <;> omega
  · simp [letter,code_eq,part,hz]

def gather (w d : ℕ) : List ℕ → ℕ
  | [] => 0
  | a::xs => widen d 16 w a + 65536 * gather w d xs

theorem gather_cons (hw : 16 ≤ w) (a : ℕ) (xs : List ℕ) (h : 16*xs.length+16 ≤ w)
    (ht : ∀ j : Fin (2^d), limb w (gather w d xs) j < 2^(16*xs.length))
    (j : Fin (2^d)) :
    limb w (gather w d (a::xs)) j = limb 16 a j + 65536 * limb w (gather w d xs) j ∧
      limb w (gather w d (a::xs)) j < 2^(16*xs.length+16) := by
  have h₁ (k) (hk : k < 2^d) : 65536 * limb w (gather w d xs) k < 2^w := by
    apply lt_of_lt_of_le _ (Nat.pow_le_pow_right (by decide : 0 < 2) h)
    rw [pow_add,mul_comm]
    exact Nat.mul_lt_mul_of_pos_right (ht ⟨k,hk⟩) (by decide : 0 < (2:ℕ)^16)
  have h₂ (k) (hk : k < 2^d) :
      limb w (widen d 16 w a) k + limb w (65536 * gather w d xs) k < 2^(16*xs.length+16) := by
    rw [widen_eq (by omega) hw hk,limb_mul h₁ hk,pow_add]
    have := Radix.lt 16 a k
    have : limb w (gather w d xs) k < 2^(16*xs.length) := ht ⟨k,hk⟩
    omega
  rw [gather,limb_add (fun k hk => (h₂ k hk).trans_le (Nat.pow_le_pow_right (by decide) h)) j.isLt]
  refine ⟨?_,h₂ j j.isLt⟩
  rw [widen_eq (by omega) hw j.isLt,limb_mul h₁ j.isLt]

theorem gather_lt (hw : 16 ≤ w) (xs : List ℕ) (h : 16*xs.length ≤ w) (j : Fin (2^d)) :
    limb w (gather w d xs) j < 2^(16*xs.length) := by
  induction xs generalizing j with
  | nil => simp [gather,limb]
  | cons a xs ih =>
    rw [List.length_cons,Nat.mul_succ] at h ⊢
    exact (gather_cons hw a xs h (ih (by omega)) j).2

theorem gather_eq (hw : 16 ≤ w) (a : ℕ) (xs : List ℕ) (h : 16*(xs.length+1) ≤ w)
    (j : Fin (2^d)) :
    limb w (gather w d (a::xs)) j = limb 16 a j + 65536 * limb w (gather w d xs) j := by
  rw [Nat.mul_succ] at h
  exact (gather_cons hw a xs h (gather_lt hw xs (by omega)) j).1

end Nematic.Batch
