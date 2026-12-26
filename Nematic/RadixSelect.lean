module

public import Nematic.Radix

/-!
# Extraction, tag comparison and multiplexing of bounded lanes
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic.Radix

open Finset

variable {w n i x y r a : ℕ}

def ones (a : ℕ) := (1 <<< a)-1

def extract (w n x r a : ℕ) := (x >>> r) &&& splash w n (ones a)

theorem ones_eq (a : ℕ) : ones a = 2^a-1 := by simp [ones,Nat.shiftLeft_eq]
theorem ones_lt (ha : a ≤ w) : ones a < 2^w := by
  have hm : (2:ℕ)^a ≤ 2^w := Nat.pow_le_pow_right (by decide) ha
  rw [ones_eq]
  have : (0:ℕ) < 2^a := by positivity
  omega

theorem slice (hi : i < n) (hw : 0 < w) (ha : r+a ≤ w) (x : ℕ) :
    limb w (extract w n x r a) i = (limb w x i / 2^r) % 2^a := by
  rw [extract,limb_and,limb_splash hw (ones_lt (by omega)) hi,ones_eq,
    Nat.and_two_pow_sub_one_eq_mod,limb_eq,limb_eq,Nat.shiftRight_eq_div_pow,
    Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow _ (by omega)),Nat.div_div_eq_div_mul,
    mul_comm (2^r),← Nat.div_div_eq_div_mul,
    ← Nat.mod_mul_right_div_self,← pow_add]
  have he : (x/(2^w)^i) % 2^(r+a) = (x/(2^w)^i) % 2^w % 2^(r+a) :=
    (Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow _ ha)).symm
  rw [he,pow_add,Nat.mod_mul_right_div_self]

theorem limb_sub (h : ∀ i < n, limb w y i ≤ limb w x i) (hi : i < n) :
    limb w (trim w n x - trim w n y) i = limb w x i - limb w y i := by
  have he : trim w n x =
      row w n (fun j => limb w x j - limb w y j) + trim w n y := by
    simp only [mod_row,row,← sum_add_distrib,← add_mul]
    exact sum_congr rfl fun j hj => by rw [Nat.sub_add_cancel (h j (mem_range.mp hj))]
  rw [he,Nat.add_sub_cancel,limb_row (fun j _ => Nat.lt_of_le_of_lt (Nat.sub_le ..) (lt w x j)) hi]

def low (b n x : ℕ) := x &&& splash (b+1) n (ones b)

theorem low_eq (hi : i < n) (b x : ℕ) :
    limb (b+1) (low b n x) i = limb (b+1) x i % 2^b := by
  rw [low,limb_and,limb_splash (Nat.succ_pos _) (ones_lt (Nat.le_succ _)) hi,
    ones_eq,Nat.and_two_pow_sub_one_eq_mod]

/-- Every sign mask consists of whole limbs; values use the lower b bits. -/
def geMask (b n x y : ℕ) :=
  let m := splash (b+1) n (1 <<< b)
  let t := trim (b+1) n (m + low b n x) - trim (b+1) n (low b n y)
  ones (b+1) * ((t >>> b) &&& splash (b+1) n 1)

theorem geMask_eq (hi : i < n) (b x y : ℕ) :
    limb (b+1) (geMask b n x y) i =
    if limb (b+1) y i % 2^b ≤ limb (b+1) x i % 2^b then ones (b+1) else 0 := by
  let m := splash (b+1) n (1 <<< b)
  let t := trim (b+1) n (m + low b n x) - trim (b+1) n (low b n y)
  let f := t >>> b &&& splash (b+1) n 1
  have hp : 0 < (2:ℕ)^b := by positivity
  have hq : (1:ℕ) <<< b < 2^(b+1) := by rw [Nat.shiftLeft_eq,one_mul,pow_succ]; omega
  have hs (j : ℕ) (hj : j < n) : limb (b+1) m j = 2^b := by
    rw [show m = _ from rfl,limb_splash (Nat.succ_pos _) hq hj,Nat.shiftLeft_eq,one_mul]
  have hh (j : ℕ) (hj : j < n) : limb (b+1) m j + limb (b+1) (low b n x) j < 2^(b+1) := by
    rw [hs _ hj,low_eq hj,pow_succ]; have := Nat.mod_lt (limb (b+1) x j) hp; omega
  have hg (j : ℕ) (hj : j < n) :
      limb (b+1) (low b n y) j ≤ limb (b+1) (m+low b n x) j := by
    rw [limb_add hh hj,hs _ hj,low_eq hj]
    exact (Nat.mod_lt _ hp).le.trans (Nat.le_add_right ..)
  have hf (j : ℕ) (hj : j < n) : limb (b+1) f j ≤ 1 := by
    dsimp only [f]
    rw [limb_and,limb_splash (Nat.succ_pos _) (one_lt_pow₀ (by decide) (Nat.succ_ne_zero b)) hj]
    exact Nat.and_le_right
  have hy (j : ℕ) (hj : j < n) : ones (b+1) * limb (b+1) f j < 2^(b+1) :=
    (Nat.mul_le_mul_left _ (hf j hj)).trans_lt (by rw [mul_one]; exact ones_lt le_rfl)
  have hf' : f = extract (b+1) n t b 1 := by rfl
  change limb (b+1) (ones (b+1) * f) i = _
  rw [limb_mul hy hi,hf',slice hi (Nat.succ_pos _) le_rfl]
  dsimp only [t]
  rw [limb_sub hg hi,limb_add hh hi,hs _ hi,low_eq hi,low_eq hi]
  have h₁ := Nat.mod_lt (limb (b+1) x i) hp
  have h₂ := Nat.mod_lt (limb (b+1) y i) hp
  split
  · rw [Nat.div_eq_of_lt_le (k:=1) (by omega) (by omega)]
    simp
  rw [Nat.div_eq_of_lt (by omega)]
  simp

def select (b x y : ℕ) := y ^^^ (b &&& (x ^^^ y))

theorem when_set (h : limb w r i = ones w) (x y : ℕ) :
    limb w (select r x y) i = limb w x i := by
  rw [select,limb_xor,limb_and,limb_xor,h,ones_eq,Nat.and_comm (2^w-1),
    Nat.and_two_pow_sub_one_eq_mod,Nat.mod_eq_of_lt (Nat.xor_lt_two_pow (lt ..) (lt ..)),
    Nat.xor_comm (limb w x i),← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]

theorem when_clear (h : limb w r i = 0) (x y : ℕ) :
    limb w (select r x y) i = limb w y i := by
  simp [select,limb_xor,limb_and,h]

end Nematic.Radix
