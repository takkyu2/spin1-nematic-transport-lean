module

public import Nematic.RadixLedger

/-!
# Signed radix evaluation and two-dimensional addressing
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic.Radix

open Finset

def signed (b x i : ℕ) := (limb b x i:ℤ) - (2:ℤ)^(b-1)
def encode (w n : ℕ) (f : ℕ → ℤ) := ∑ i ∈ range n, f i * ((2:ℤ)^w)^i
def bias (w b n : ℕ) := splash w n (1 <<< (b-1))
def write (w b n : ℕ) (x : ℤ) := (x + bias w b n).toNat

variable {w n p b c i j d : ℕ}

theorem encode_nat (w n : ℕ) (f : ℕ → ℕ) :
    encode w n (fun i => (f i:ℤ)) = row w n f := by
  simp [encode,row]

theorem encode_add (w n : ℕ) (f g : ℕ → ℤ) :
    encode w n (fun i => f i + g i) = encode w n f + encode w n g := by
  simp [encode,add_mul,sum_add_distrib]

theorem encode_sub (w n : ℕ) (f g : ℕ → ℤ) :
    encode w n (fun i => f i - g i) = encode w n f - encode w n g := by
  simp [encode,sub_mul,sum_sub_distrib]

theorem bias_eq (hw : 0 < w) (b n : ℕ) :
    (bias w b n:ℤ) = encode w n (fun _ => (2:ℤ)^(b-1)) := by
  rw [bias,splash_eq hw,Nat.shiftLeft_eq,one_mul,← encode_nat]
  simp

theorem signed_bound (b x i : ℕ) : |signed b x i| ≤ (2:ℤ)^b := by
  have h : (limb b x i:ℤ) < (2:ℤ)^b := by exact_mod_cast lt b x i
  have he : (2:ℤ)^(b-1) ≤ 2^b := pow_le_pow_right₀ (by decide) (by omega)
  have hh : (0:ℤ) < (2:ℤ)^(b-1) := by positivity
  rw [signed,abs_le]; omega

theorem recover (hw : 0 < w) (hb : 0 < b) (h : b ≤ w) {f : ℕ → ℤ}
    (hf : ∀ j < n, |f j| < 2^(b-1)) (hi : i < n) :
    (limb w (write w b n (encode w n f)) i:ℤ) = f i + 2^(b-1) := by
  let g := fun j => (f j + 2^(b-1)).toNat
  have h0 (j) (hj : j < n) : (g j:ℤ) = f j + 2^(b-1) := by
    have := abs_lt.mp (hf j hj)
    exact Int.toNat_of_nonneg (by omega)
  have h1 (j) (hj : j < n) : g j < 2^w := by
    have he := (abs_lt.mp (hf j hj)).2
    have hz : (2:ℤ)^b = 2^(b-1)*2 := by rw [← pow_succ,Nat.sub_add_cancel hb]
    apply lt_of_lt_of_le _ (Nat.pow_le_pow_right (by decide : 0 < 2) h)
    have hh : (g j:ℤ) < 2^b := by rw [h0 j hj]; omega
    exact_mod_cast hh
  have h2 : encode w n f + bias w b n = (row w n g:ℤ) := by
    rw [bias_eq hw,← encode_add,← encode_nat]
    exact sum_congr rfl fun j hj => by simp only [h0 j (mem_range.mp hj)]
  rw [write,h2,Int.toNat_natCast,limb_row h1 hi,h0 i hi]

/-- Flatten a rectangular array in column-major order. -/
theorem rectangle {M : Type} [AddCommMonoid M] (n p : ℕ) (f : ℕ → M) :
    ∑ t ∈ range (n*p), f t = ∑ j ∈ range p, ∑ i ∈ range n, f (i+n*j) := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [Nat.mul_succ,sum_range_add,ih,sum_range_succ]
    congr 1
    exact sum_congr rfl fun _ _ => by rw [add_comm]

theorem address (hi : i < n) (j : ℕ) :
    (i+n*j) % n = i ∧ (i+n*j) / n = j := by
  rw [Nat.add_mul_mod_self_left,Nat.add_mul_div_left _ _ (by omega),Nat.mod_eq_of_lt hi,
    Nat.div_eq_of_lt hi,zero_add]
  exact ⟨rfl,rfl⟩

theorem fits (hi : i < n) (hj : j < p) : i+n*j < n*p :=
  calc
    i+n*j < n+n*j := by omega
    _ = n*(j+1) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ hj

theorem outer (w n p : ℕ) (f g : ℕ → ℤ) :
    encode w n f * encode (w*n) p g =
    encode w (n*p) (fun t => f (t%n) * g (t/n)) := by
  rw [mul_comm,encode,encode,encode,rectangle,sum_mul]
  refine sum_congr rfl fun j _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [(address (mem_range.mp hi) j).1,(address (mem_range.mp hi) j).2,pow_add,
    pow_mul (2:ℤ) w n,pow_mul ((2:ℤ)^w) n]
  ring

def line (d p w x : ℕ) : ℤ :=
  (trim w (1 <<< d) (widen d p w x):ℤ) - bias w p (1 <<< d)

theorem line_eq (hw : 0 < w) (hp : p ≤ w) (d x : ℕ) :
    line d p w x = encode w (2^d) (signed p x) := by
  rw [line,Nat.shiftLeft_eq,one_mul,mod_row,← encode_nat,bias_eq hw,← encode_sub]
  exact sum_congr rfl fun i hi => by simp only [widen_eq hw hp (mem_range.mp hi),signed]

end Nematic.Radix
