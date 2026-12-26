module

public import Nematic.GreenCheck

/-!
# Integer receipts for arbitrary harmonics on the Brillouin torus
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic.Spectral

open Finset

namespace Enclosure

/- Use the factorial form of the walk counts from the strip project. -/
def fact : ℕ → ℕ
  | 0 => 1
  | n+1 => (n+1) * fact n

def chooseF (n k : ℕ) : ℕ := if k ≤ n then fact n / (fact k * fact (n-k)) else 0

def walkF (n a : ℕ) : ℕ := if (a+n)%2 = 0 then chooseF n ((a+n)/2) else 0
def cb (n : ℕ) : ℕ := chooseF (2*n) n

theorem fact_eq (n : ℕ) : fact n = Nat.factorial n := by
  induction n <;> simp [fact,Nat.factorial_succ, *]

theorem chooseF_eq (n k : ℕ) : chooseF n k = Nat.choose n k := by
  simp only [chooseF,fact_eq]
  split
  · exact (Nat.choose_eq_factorial_div_factorial ‹_›).symm
  · exact (Nat.choose_eq_zero_of_lt (by omega)).symm

theorem cb_eq (n : ℕ) : cb n = Nat.centralBinom n := chooseF_eq _ _

theorem walks_neg (n : ℕ) (a : ℤ) : walks n (-a) = walks n a := by
  induction n generalizing a with
  | zero => simp
  | succ n ih =>
    rw [walks_step,walks_step,show -a+1 = -(a-1) by abel,
      show -a-1 = -(a+1) by abel,ih,ih,add_comm]

theorem walkF_eq (n : ℕ) (a : ℤ) : walkF n a.natAbs = walks n a := by
  have hs (m : ℕ) : walkF n m = walks n (m:ℤ) := by
    unfold walkF walks
    rw [chooseF_eq,show ((m:ℤ)+n).toNat=m+n by omega]
    split_ifs <;> first | rfl | omega
  rw [hs,Int.natCast_natAbs]
  rcases le_total 0 a with h|h
  · rw [abs_of_nonneg h]
  · rw [abs_of_nonpos h,walks_neg]


def piece (x : Cell) (n : ℕ) : ℕ :=
  cb n * walkF n (x.1+x.2).natAbs * walkF n (x.1-x.2).natAbs

def upto (x : Cell) (δ : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => 256 * (upto x δ k + piece x (2*k+δ))

def val (l : ℕ) : Coeff → ℤ
  | [] => 0
  | a::p => a + l*val l p

theorem piece_spec (x : Cell) (n : ℕ) :
    (piece x n : ℝ) = weight n x * 16^n := by
  rw [piece,cb_eq,walkF_eq,walkF_eq,weight,bin]
  push_cast
  rw [show (16:ℝ)^n=4^n*4^n by rw [← mul_pow]; norm_num]
  field_simp

theorem upto_spec (x : Cell) (δ k : ℕ) :
    (upto x δ k:ℝ) = initial x k δ * 16^(2*k+δ) := by
  induction k with
  | zero => simp [upto,initial]
  | succ k ih =>
    rw [upto,Nat.cast_mul,Nat.cast_add,ih,piece_spec,show initial x (k+1) δ =
      initial x k δ + weight (2*k+δ) x by rw [initial,initial,sum_range_succ],
      show 2*(k+1)+δ=2*k+δ+2 by omega,pow_add]
    push_cast
    ring

theorem val_spec (l : ℕ) (p : Coeff) : (val l p:ℝ) = ev l p := by
  induction p with
  | nil => simp [val,ev]
  | cons a p ih => simp only [val,ev,Int.cast_add,Int.cast_mul,Int.cast_natCast,ih]

def check (x : Cell) (δ k : ℕ) (s : ℤ) (r : Major) (v : ℤ) (B : ℕ) :=
  let l := 2*k+δ
  let z := r.D*l^r.d
  decide (0 < B ∧ δ ≤ 1 ∧ (x.1+x.2+δ)%2=0) &&
    test x l s r &&
    decide (v * (16:ℤ)^l * z ≤ B * (s * upto x δ k * z + piece x l * val l r.p))

theorem check_sound (x : Cell) (δ k : ℕ) (s : ℤ) (r : Major) (v : ℤ) (B : ℕ)
    (h : check x δ k s r v B) : (v:ℝ)/B ≤ s * green (cs x) := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨hB,hδ,hp⟩,ht⟩,hu⟩ := h
  have hr := test_sound _ _ _ _ ht
  simp only [test,Bool.and_eq_true,decide_eq_true_eq] at ht
  have h0 := ht.1.1
  have hD := ht.1.2.1
  apply le_trans _ (hr.total hδ hp)
  have hh := (Int.cast_le (R:=ℝ)).mpr hu
  push_cast at hh
  rw [upto_spec,piece_spec,val_spec] at hh
  push_cast at hh
  have hL : (0:ℝ) < 2*k+δ := by exact_mod_cast h0
  rw [ratio]
  push_cast
  field_simp
  apply le_of_mul_le_mul_left _ (show (0:ℝ)<16^(2*k+δ) by positivity)
  linear_combination hh

end Enclosure
end Nematic.Spectral
