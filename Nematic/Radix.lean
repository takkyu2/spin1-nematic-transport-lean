module

public import Mathlib

/-!
# Packed integer columns with a proved bound for every digit
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic.Radix

open Finset

def limb (w x i : ℕ) := (x >>> (w*i)) &&& ((1 <<< w) - 1)
def trim (w n x : ℕ) := x &&& ((1 <<< (w*n))-1)
def row (w n : ℕ) (f : ℕ → ℕ) := ∑ i ∈ range n, f i * (2^w)^i

variable {w n i x y z : ℕ} {f g : ℕ → ℕ}

theorem limb_eq (w x i : ℕ) : limb w x i = (x / (2^w)^i) % 2^w := by
  rw [limb,Nat.shiftRight_eq_div_pow,Nat.shiftLeft_eq,one_mul,
    Nat.and_two_pow_sub_one_eq_mod,pow_mul]

theorem lt (w x i : ℕ) : limb w x i < 2^w := by
  rw [limb_eq]
  exact Nat.mod_lt _ (by positivity)

theorem trim_eq (w n x : ℕ) : trim w n x = x % (2^w)^n := by
  rw [trim,Nat.shiftLeft_eq,one_mul,Nat.and_two_pow_sub_one_eq_mod,pow_mul]

theorem row_succ (w n : ℕ) (f : ℕ → ℕ) :
    row w (n+1) f = row w n f + f n * (2^w)^n :=
  sum_range_succ _ _

theorem row_lt (h : ∀ i < n, f i < 2^w) : row w n f < (2^w)^n := by
  induction n with
  | zero => simp [row]
  | succ n ih =>
    rw [row_succ,pow_succ]
    calc
      _ < (2^w)^n + f n * (2^w)^n :=
        Nat.add_lt_add_right (ih fun i hi => h i (by omega)) _
      _ = (f n+1)*(2^w)^n := by ring
      _ ≤ _ := by rw [mul_comm]; exact Nat.mul_le_mul_left _ (h n (by omega))

theorem mod_row (w n x : ℕ) : trim w n x = row w n (limb w x) := by
  induction n with
  | zero => simp [row,trim_eq,Nat.mod_one]
  | succ n ih =>
    rw [row_succ,← ih,limb_eq,trim_eq,trim_eq,pow_succ,Nat.mod_mul,mul_comm (_ ^ n)]

theorem limb_mod (hi : i < n) (w x : ℕ) : limb w (trim w n x) i = limb w x i := by
  rw [trim_eq,limb_eq,limb_eq]
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le (show i+1 ≤ n from hi)
  rw [pow_add,pow_succ,mul_assoc,Nat.mod_mul_right_div_self]
  exact Nat.mod_mod_of_dvd _ (dvd_mul_right ..)

theorem limb_row (h : ∀ i < n, f i < 2^w) (hi : i < n) : limb w (row w n f) i = f i := by
  induction n with
  | zero => omega
  | succ n ih =>
    have h' : ∀ i < n, f i < 2^w := fun i hi => h i (by omega)
    rw [row_succ]
    rcases (Nat.lt_succ_iff.mp hi).eq_or_lt with rfl|hl
    · rw [limb_eq,mul_comm (f i),Nat.add_mul_div_left _ _ (by positivity),
        Nat.div_eq_of_lt (row_lt h'),zero_add,Nat.mod_eq_of_lt (h i hi)]
    rw [← limb_mod hl,trim_eq,Nat.add_mul_mod_self_right,
      Nat.mod_eq_of_lt (row_lt h'),ih h' hl]

theorem limb_add (h : ∀ i < n, limb w x i + limb w y i < 2^w)
    (hi : i < n) : limb w (x+y) i = limb w x i + limb w y i := by
  have he : trim w n x + trim w n y = row w n (fun j => limb w x j + limb w y j) := by
    simp only [mod_row,row,add_mul,sum_add_distrib]
  rw [← limb_mod hi,trim_eq,Nat.add_mod,← trim_eq w n x,← trim_eq w n y,he,
    Nat.mod_eq_of_lt (row_lt h),limb_row h hi]

theorem limb_mul (h : ∀ i < n, z * limb w x i < 2^w)
    (hi : i < n) : limb w (z*x) i = z * limb w x i := by
  have he : z * trim w n x = row w n (fun j => z * limb w x j) := by
    simp only [mod_row,row,mul_sum,mul_assoc]
  rw [← limb_mod hi,trim_eq,← Nat.mul_mod_mod,← trim_eq w n x,he,
    Nat.mod_eq_of_lt (row_lt h),limb_row h hi]

theorem limb_and (w x y i : ℕ) : limb w (x &&& y) i = limb w x i &&& limb w y i := by
  simp only [limb_eq,← pow_mul,Nat.and_div_two_pow,Nat.and_mod_two_pow]

theorem limb_or (w x y i : ℕ) : limb w (x ||| y) i = limb w x i ||| limb w y i := by
  simp only [limb_eq,← pow_mul,Nat.or_div_two_pow,Nat.or_mod_two_pow]

theorem limb_xor (w x y i : ℕ) : limb w (x ^^^ y) i = limb w x i ^^^ limb w y i := by
  simp only [limb_eq,← pow_mul,Nat.xor_div_two_pow,Nat.xor_mod_two_pow]

def geometric (w n x : ℕ) := x * (((1 <<< (w*n))-1) / ((1 <<< w)-1))

theorem row_const (w n : ℕ) :
    ((2^w:ℕ)^n - 1) = row w n (fun _ => 1) * (2^w - 1) := by
  induction n with
  | zero => simp [row]
  | succ n ih =>
    have h₁ : 0 < (2^w:ℕ)^n := by positivity
    have h₂ : (2^w:ℕ)^n ≤ (2^w)^n * 2^w := Nat.le_mul_of_pos_right _ (by positivity)
    rw [row_succ,add_mul,← ih,one_mul,Nat.mul_sub_one,pow_succ]
    omega

theorem geometric_eq (hw : 0 < w) (n x : ℕ) :
    geometric w n x = row w n (fun _ => x) := by
  have h : 0 < (2^w:ℕ)-1 := Nat.sub_pos_of_lt (one_lt_pow₀ (by decide) hw.ne')
  rw [geometric,Nat.shiftLeft_eq,Nat.shiftLeft_eq,one_mul,one_mul,pow_mul,row_const,
    Nat.mul_div_cancel _ h]
  simp only [row,one_mul,mul_sum]

theorem row_append (w x n m : ℕ) : row w (n+m) (fun _ => x) =
    row w n (fun _ => x) + (row w m (fun _ => x) <<< (w*n)) := by
  simp only [row,sum_range_add,Nat.shiftLeft_eq,pow_mul,Finset.sum_mul]
  refine congrArg₂ (·+·) rfl (sum_congr rfl fun i _ => ?_)
  simp only [pow_add]
  ring

/-- Wide tiles are filled by doubling. This avoids dividing two large
integers even on kernels with quadratic long division. -/
def repeatWords (w x : ℕ) : ℕ → ℕ → ℕ
  | 0, n => geometric w n x
  | k+1, n =>
    if n ≤ 1 then n*x else
    let j := n/2
    let y := repeatWords w x k j
    let z := y + (y <<< (w*j))
    if n%2 = 0 then z else z + (x <<< (w*(j+j)))

theorem repeatWords_eq (hw : 0 < w) (x k n : ℕ) :
    repeatWords w x k n = row w n (fun _ => x) := by
  induction k generalizing n with
  | zero => exact geometric_eq hw n x
  | succ k ih =>
    rw [repeatWords]
    split
    next ht => interval_cases n <;> simp [row]
    simp only [ih,← row_append]
    split
    · exact congrArg (fun a => row w a (fun _ => x)) (by omega)
    · have he : n/2+n/2+1=n := by omega
      have hu := row_succ w (n/2+n/2) (fun _ => x)
      rw [he] at hu
      rw [hu,Nat.shiftLeft_eq,pow_mul]

def splash (w n x : ℕ) :=
  if w ≤ 32 then geometric w n x else repeatWords w x 28 n

theorem splash_eq (hw : 0 < w) (n x : ℕ) :
    splash w n x = row w n (fun _ => x) := by
  rw [splash]
  split
  · exact geometric_eq hw n x
  · exact repeatWords_eq hw x 28 n

theorem limb_splash (hw : 0 < w) (hx : x < 2^w) (hi : i < n) :
    limb w (splash w n x) i = x := by
  rw [splash_eq hw,limb_row (fun _ _ => hx) hi]

end Nematic.Radix
