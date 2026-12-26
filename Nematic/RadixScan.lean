module

public import Nematic.RadixSpread

/-!
# Parallel prefix sums and a conservation check for keyed coefficients
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic.Radix

open Finset

variable {b w n d i x : ℕ}

/-- Accumulate by shifted copies. The input can span many digits. -/
def scan (w n x : ℕ) := splash w n x

theorem scan_product (hw : 0 < w) (n x : ℕ) : scan w n x = x * splash w n 1 := by
  rw [scan,splash_eq hw,splash_eq hw]
  simp only [row,Finset.mul_sum,one_mul]

theorem scan_congr (hw : 0 < w) (n x : ℕ) :
    scan w n x ≡ row w n (fun i => ∑ j ∈ range (i+1), limb w x j) [MOD (2^w)^n] := by
  have h : x ≡ row w n (limb w x) [MOD (2^w)^n] := by
    rw [← mod_row,trim_eq]; exact (Nat.mod_mod ..).symm
  rw [scan_product hw,splash_eq hw]
  apply (h.mul_right _).trans
  let B := (2:ℕ)^w
  have he : row w n (fun i => ∑ j ∈ range (i+1), limb w x j) =
      ∑ j ∈ range n, ∑ i ∈ range (n-j), limb w x j * B^(j+i) := by
    simp only [row,sum_mul]
    rw [sum_comm' (t':=range n) (s':=fun j => Ico j n)
      (by intro i j; simp only [mem_range,mem_Ico]; omega)]
    exact sum_congr rfl fun j _ => by rw [sum_Ico_eq_sum_range]
  rw [he,row,sum_mul]
  apply Nat.ModEq.sum
  intro j hj
  rw [row,Finset.mul_sum]
  change (∑ i ∈ range n, limb w x j * B^j * (1*B^i)) ≡ _ [MOD B^n]
  simp only [one_mul,mul_assoc,← pow_add]
  rw [← show n-j+j=n from Nat.sub_add_cancel (mem_range.mp hj).le] -- restrict each inner sum
  rw [sum_range_add]
  simp only [Nat.sub_add_cancel (mem_range.mp hj).le]
  have ht : (∑ k ∈ range j, limb w x j * B ^ (j+(n-j+k))) ≡ 0 [MOD B^n] :=
    Nat.modEq_zero_iff_dvd.mpr (dvd_sum fun k _ => dvd_mul_of_dvd_right
      (pow_dvd_pow B (by omega : n ≤ j+(n-j+k))) _)
  simpa only [add_zero] using ht.add_left (∑ i ∈ range (n-j), limb w x j * B^(j+i))

def small (b w n x : ℕ) := extract w n x 0 b

theorem small_eq (hw : 0 < w) (hb : b ≤ w) (hi : i < n) (x : ℕ) :
    limb w (small b w n x) i = limb w x i % 2^b := by
  simpa [small] using slice hi hw (by omega : 0+b ≤ w) x

theorem sum_lt {f : ℕ → ℕ} (hi : i ≤ 2^d) (hf : ∀ j < i, f j < 2^b) (hd : b+d ≤ w) :
    ∑ j ∈ range i, f j < 2^w := by
  by_cases hz : i = 0
  · simp [hz]
  apply (sum_lt_sum_of_nonempty (s:=range i) (nonempty_range_iff.mpr hz)
    (fun j hj => hf j (mem_range.mp hj))).trans_le
  rw [sum_const,card_range,smul_eq_mul,mul_comm]
  exact (Nat.mul_le_mul_left _ hi).trans (by rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) hd)

theorem scan_eq (hw : 0 < w) (hb : b+d ≤ w) (hi : i < 2^d)
    (h : ∀ j < 2^d, limb w x j < 2^b) :
    limb w (scan w (2^d) x) i = ∑ j ∈ range (i+1), limb w x j := by
  have hh (k : ℕ) (hk : k < 2^d) : ∑ j ∈ range (k+1), limb w x j < 2^w :=
    sum_lt hk (fun j hj => h _ (by omega)) hb
  have he := scan_congr hw (2^d) x
  unfold Nat.ModEq at he
  rw [← limb_mod hi,trim_eq,he,Nat.mod_eq_of_lt (row_lt hh),limb_row hh hi]


/-- Scan returns both the full prefix vector and its last entry. -/
def balance (w n k x y : ℕ) : Bool :=
  let e := scan w n x ^^^ scan w n y
  let cross := k ^^^ (k >>> w)
  let f := geMask (w-1) n e (splash w n 1)
  limb w e (n-1) == 0 && trim w n (cross &&& f) == 0

theorem balance_spec {y k : ℕ} (hw : b+d < w) (hpos : 1 < w)
    (hx : ∀ j < 2^d, limb w x j < 2^b)
    (hy : ∀ j < 2^d, limb w y j < 2^b)
    (hb : balance w (2^d) k x y = true) (hi : i < 2^d) :
    (∑ j ∈ range (i+1), limb w x j) = (∑ j ∈ range (i+1), limb w y j) ∨
    (i+1 < 2^d ∧ limb w k i = limb w k (i+1)) := by
  cases w with
  | zero => omega
  | succ w =>
    have h₁ := scan_eq (by omega : 0 < w+1) hw.le hi hx
    have h₂ := scan_eq (by omega : 0 < w+1) hw.le hi hy
    simp only [balance,Bool.and_eq_true,beq_iff_eq] at hb
    rw [← h₁,← h₂]
    by_cases he : limb (w+1) (scan (w+1) (2^d) x) i = limb (w+1) (scan (w+1) (2^d) y) i
    · exact Or.inl he
    right
    constructor
    · by_contra! h
      apply he
      have ht := hb.1
      rw [show 2^d-1=i by omega,limb_xor,Nat.xor_eq_zero_iff] at ht
      exact ht
    have ht := congrArg (fun u => limb (w+1) u i) hb.2
    rw [limb_mod hi,limb_and,limb_xor,Nat.add_sub_cancel,geMask_eq hi,limb_xor,limb_zero,
      limb_splash (by omega) (one_lt_pow₀ (by decide) (by omega)) hi] at ht
    have hl : 0 < w := by omega
    have hlt : (limb (w+1) (scan (w+1) (2^d) x) i ^^^
        limb (w+1) (scan (w+1) (2^d) y) i) < 2^w := by
      rw [h₁,h₂]
      exact Nat.xor_lt_two_pow (sum_lt hi (fun _ hj => hx _ (by omega)) (by omega))
        (sum_lt hi (fun _ hj => hy _ (by omega)) (by omega))
    rw [Nat.mod_eq_of_lt hlt,Nat.mod_eq_of_lt (one_lt_pow₀ (by decide) hl.ne'),
      ite_eq_left (Nat.one_le_iff_ne_zero.mpr (mt Nat.xor_eq_zero_iff.mp he)),ones_eq,
      Nat.and_two_pow_sub_one_eq_mod,Nat.mod_eq_of_lt (Nat.xor_lt_two_pow (lt ..) (lt ..)),
      Nat.xor_eq_zero_iff] at ht
    exact ht.trans (by simpa using limb_right (w+1) k i 1)


theorem telescope {k x y : ℕ → ℕ}
    (h : ∀ i < n, (∑ j ∈ range (i+1), x j) = (∑ j ∈ range (i+1), y j) ∨
       (i+1 < n ∧ k i = k (i+1))) (f : ℕ → ℝ) :
    ∑ i ∈ range n, ((x i:ℝ) - (y i:ℝ)) * f (k i) = 0 := by
  let D (i : ℕ) := (∑ j ∈ range i, (x j:ℝ)) - ∑ j ∈ range i, (y j:ℝ)
  have he (i : ℕ) (hi : i < n) : D (i+1) = 0 ∨ (i+1 < n ∧ k i = k (i+1)) := by
    refine (h i hi).imp_left fun hh => sub_eq_zero.mpr ?_
    exact_mod_cast hh
  have hd : D n = 0 := by
    cases n with
    | zero => simp [D]
    | succ n => exact (he n (by omega)).resolve_right (fun hn => lt_irrefl _ hn.1)
  calc
    _ = ∑ i ∈ range n, (D (i+1) * f (k (i+1)) - D i * f (k i)) := by
      refine sum_congr rfl fun i hi => ?_
      have hs : D (i+1) * f (k (i+1)) = D (i+1) * f (k i) := by
        rcases he i (mem_range.mp hi) with hl|hr
        · rw [hl,zero_mul,zero_mul]
        rw [hr.2]
      rw [hs]
      simp only [D,sum_range_succ]
      ring
    _ = _ := by rw [sum_range_sub (fun i => D i * f (k i)),hd]; simp [D]

theorem balanced {y k : ℕ} (hw : b+d < w) (hpos : 1 < w)
    (hx : ∀ j < 2^d, limb w x j < 2^b)
    (hy : ∀ j < 2^d, limb w y j < 2^b)
    (hb : balance w (2^d) k x y = true) (f : ℕ → ℝ) :
    ∑ i ∈ range (2^d), ((limb w x i:ℝ) - (limb w y i:ℝ)) * f (limb w k i) = 0 :=
  telescope (fun _ hi => balance_spec hw hpos hx hy hb hi) f

end Nematic.Radix
