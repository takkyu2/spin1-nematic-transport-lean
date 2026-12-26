module

public import Nematic.RadixSelect

/-!
# Constant-width simultaneous operations on finite tables
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic.Batch

open Radix

/-- A sign mask has a whole word for each comparison result. -/
structure Flag (n : ℕ) where
  x : ℕ
  spec : ∀ i < n, limb 16 x i = 0 ∨ limb 16 x i = ones 16

/-- The low 15 bits of each word hold data. -/
structure Data (n : ℕ) where
  x : ℕ

variable {n : ℕ}

def Flag.atRow (b : Flag n) (j : Fin n) := limb 16 b.x j = ones 16
def Data.atRow (a : Data n) (j : Fin n) := limb 16 a.x j % 32768

def Data.num (n q : ℕ) : Data n := ⟨splash 16 n (q % 32768)⟩

def Flag.both (a b : Flag n) : Flag n :=
  ⟨a.x &&& b.x, by
    intro i hi
    rw [limb_and]
    rcases a.spec i hi with h|h <;> rcases b.spec i hi with g|g <;> simp [h,g]⟩

def Flag.either (a b : Flag n) : Flag n :=
  ⟨a.x ||| b.x, by
    intro i hi
    rw [limb_or]
    rcases a.spec i hi with h|h <;> rcases b.spec i hi with g|g <;> simp [h,g]⟩

def Flag.inv (a : Flag n) : Flag n :=
  ⟨a.x ^^^ splash 16 n (ones 16), by
    intro i hi
    rw [limb_xor,limb_splash (by decide) (ones_lt le_rfl) hi]
    rcases a.spec i hi with h|h <;> simp [h]⟩

def Data.ge (a b : Data n) : Flag n :=
  ⟨geMask 15 n a.x b.x, by
    intro i hi
    rw [geMask_eq hi]
    split <;> simp⟩

def Data.same (a b : Data n) : Flag n :=
  Data.ge ⟨0⟩ ⟨a.x ^^^ b.x⟩

def Flag.pick (a : Flag n) (x y : Data n) : Data n := ⟨select a.x x.x y.x⟩

def Flag.test (b : Flag n) := trim 16 n b.x == splash 16 n (ones 16)

variable (i : Fin n) (u v : Flag n) (x y : Data n)

theorem Flag.unset (h : ¬ u.atRow i) : limb 16 u.x i = 0 :=
  (u.spec i i.isLt).resolve_right h

@[simp] theorem Flag.at_both : (u.both v).atRow i ↔ u.atRow i ∧ v.atRow i := by
  unfold atRow both
  simp only [limb_and]
  rcases u.spec i i.isLt with h|h <;> rcases v.spec i i.isLt with g|g <;> rw [h,g] <;> decide

@[simp] theorem Flag.at_either : (u.either v).atRow i ↔ u.atRow i ∨ v.atRow i := by
  unfold atRow either
  simp only [limb_or]
  rcases u.spec i i.isLt with h|h <;> rcases v.spec i i.isLt with g|g <;> rw [h,g] <;> decide

@[simp] theorem Flag.at_inv : u.inv.atRow i ↔ ¬u.atRow i := by
  unfold atRow inv
  simp only [limb_xor,limb_splash (show 0 < 16 by decide) (ones_lt le_rfl) i.isLt]
  rcases u.spec i i.isLt with h|h <;> rw [h] <;> decide

@[simp] theorem Flag.at_pick :
    (u.pick x y).atRow i = if u.atRow i then x.atRow i else y.atRow i := by
  unfold pick Data.atRow
  split
  next h => rw [when_set (show limb 16 u.x i = _ from h)]
  next h => rw [when_clear (unset i u h)]

theorem Flag.of_test (h : u.test = true) : u.atRow i := by
  have hu := eq_of_beq h
  unfold atRow
  rw [← limb_mod i.isLt,hu,limb_splash (by decide) (ones_lt le_rfl) i.isLt]

@[simp] theorem Data.at_ge : (x.ge y).atRow i ↔ y.atRow i ≤ x.atRow i := by
  unfold Flag.atRow ge atRow
  simp only [geMask_eq i.isLt,show (2:ℕ)^15 = 32768 by decide]
  split <;> simp_all [ones,Nat.shiftLeft_eq]

@[simp] theorem Data.at_same : (x.same y).atRow i ↔ x.atRow i = y.atRow i := by
  rw [same,at_ge]
  simp only [atRow,limb_xor,show 32768 = (2:ℕ)^15 by decide,Nat.xor_mod_two_pow]
  simp [limb]

@[simp] theorem Data.at_num (q : ℕ) : (num n q).atRow i = q%32768 := by
  have hx : q%32768 < 2^16 := (Nat.mod_lt _ (by decide : 0<32768)).trans (by decide)
  rw [atRow,num,limb_splash (by decide) hx i.isLt,Nat.mod_mod]

theorem Data.bound : x.atRow i < 32768 := Nat.mod_lt _ (by decide)

def Flag.yes (n : ℕ) : Flag n := (Data.num n 0).ge (Data.num n 0)
def Flag.no (n : ℕ) : Flag n := (yes n).inv

@[simp] theorem Flag.at_yes : (yes n).atRow i := by simp [yes]
@[simp] theorem Flag.at_no : ¬ (no n).atRow i := by simp [no]

def Data.plus (a b : Data n) : Data n := ⟨low 15 n a.x + low 15 n b.x⟩
def Data.sub (a b : Data n) : Data n :=
  ⟨trim 16 n (splash 16 n 32768 + low 15 n a.x) - trim 16 n (low 15 n b.x)⟩
def Data.dec (a : Data n) : Data n := (a.ge (num n 1)).pick (a.sub (num n 1)) (num n 0)
def Data.bits (a : Data n) (k b : ℕ) : Data n := ⟨extract 16 n a.x k b⟩

theorem Data.at_low {j : ℕ} (hj : j < n) : limb 16 (low 15 n x.x) j = x.atRow ⟨j,hj⟩ :=
  low_eq hj 15 x.x

@[simp] theorem Data.at_plus :
    (x.plus y).atRow i = (x.atRow i + y.atRow i)%32768 := by
  have h (j : ℕ) (hj : j<n) : limb 16 (low 15 n x.x) j + limb 16 (low 15 n y.x) j < 2^16 := by
    rw [at_low x hj,at_low y hj]
    have := x.bound ⟨j,hj⟩
    have := y.bound ⟨j,hj⟩
    omega
  rw [atRow,plus,limb_add h i.isLt,at_low x i.isLt,at_low y i.isLt]

@[simp] theorem Data.at_sub :
    (x.sub y).atRow i = (32768 + x.atRow i - y.atRow i)%32768 := by
  have hh (j : ℕ) (hj : j<n) : limb 16 (splash 16 n 32768) j + limb 16 (low 15 n x.x) j < 2^16 := by
    rw [at_low x hj,limb_splash (by decide) (by decide) hj]
    have := x.bound ⟨j,hj⟩
    omega
  have ht (j : ℕ) (hj : j<n) :
      limb 16 (low 15 n y.x) j ≤ limb 16 (splash 16 n 32768 + low 15 n x.x) j := by
    rw [limb_add hh hj,at_low y hj,limb_splash (by decide) (by decide) hj]
    exact (y.bound ⟨j,hj⟩).le.trans (Nat.le_add_right ..)
  rw [atRow,sub,limb_sub ht i.isLt,limb_add hh i.isLt,at_low x i.isLt,
    at_low y i.isLt,limb_splash (by decide) (by decide) i.isLt]

@[simp] theorem Data.at_dec : x.dec.atRow i = x.atRow i - 1 := by
  have := x.bound i
  simp [dec]
  split <;> omega

theorem Data.at_bits {k b : ℕ} (h : k+b ≤ 15) :
    (x.bits k b).atRow i = x.atRow i / 2^k % 2^b := by
  have hb : limb 16 x.x i / 2^k % 2^b < 32768 := by
    rw [show 32768 = (2:ℕ)^15 by decide]
    exact (Nat.mod_lt _ (by positivity : 0 < (2:ℕ)^b)).trans_le
      (Nat.pow_le_pow_right (by decide) (by omega))
  rw [atRow,bits,slice i.isLt (by decide) (by omega),atRow,Nat.mod_eq_of_lt hb,
    show 32768 = (2:ℕ)^15 by decide]
  have he : limb 16 x.x i % 2^15 % 2^(k+b) = limb 16 x.x i % 2^(k+b) :=
    Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow _ h)
  rw [pow_add] at he
  rw [← Nat.mod_mul_right_div_self,← Nat.mod_mul_right_div_self,he]

end Nematic.Batch
