module

public import Nematic.BatchSlate

/-!
# Spreading a short column by repeated copies
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic.Batch

open Radix
open Diagram

open Crate Diagram.Square

/-- Replicate a small input column with stride one digit shorter than
the output stride. The resulting diagonal contains exactly the required
widely separated entries. -/
def fan (w b n x : ℕ) :=
  splash (w-b) n (trim b n x) &&& splash w n (ones b)

theorem fan_eq {w b n i : ℕ} (h : b*(n+1) ≤ w) (hw : b < w) (hi : i < n) (x : ℕ) :
    limb w (fan w b n x) i = limb b x i := by
  have hj : b*n ≤ w-b := by rw [mul_add, mul_one] at h; omega
  have h₀ : 0 < w-b := by omega
  have ht : trim b n x < 2^(w-b) := by
    rw [trim_eq,← pow_mul]
    exact (Nat.mod_lt _ (by positivity)).trans_le (Nat.pow_le_pow_right (by decide) hj)
  have hv := limb_splash h₀ ht hi
  let y := splash (w-b) n (trim b n x)
  have ha : b*i+b ≤ w-b := by
    rw [← Nat.mul_succ]
    exact (Nat.mul_le_mul_left _ hi).trans hj
  have he : limb w y i % 2^b = limb b (limb (w-b) y i) i := by
    rw [limb_eq,limb_eq,limb_eq,← pow_mul,← pow_mul,← pow_mul,
      Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow _ hw.le)]
    have hz (v : ℕ) : v % 2^(w-b) / 2^(b*i) % 2^b = v / 2^(b*i) % 2^b := by
      have hh : v % 2^(w-b) % 2^(b*i+b) = v % 2^(b*i+b) :=
        Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow _ ha)
      rw [pow_add] at hh
      rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self, hh]
    rw [hz,Nat.div_div_eq_div_mul,← pow_add,← add_mul,Nat.sub_add_cancel hw.le]
  rw [fan,limb_and,limb_splash (by omega : 0 < w) (ones_lt hw.le) hi,
    ones_eq,Nat.and_two_pow_sub_one_eq_mod,he]
  dsimp [y]
  rw [hv,limb_mod hi]

def spreadColumn (w n b x : ℕ) : ℤ :=
  if b*(n+1) ≤ w ∧ b < w then
    (trim w n (fan w b n x):ℤ) - bias w b n
  else signedLine w n b x

theorem spreadColumn_eq (w n b x : ℕ) :
    spreadColumn w n b x = signedLine w n b x := by
  rw [spreadColumn]
  split
  next hc =>
    rw [line_spec (by omega) hc.2.le,mod_row,← encode_nat,bias_eq (by omega),← encode_sub]
    exact Finset.sum_congr rfl fun i hi => by
      simp only [signed,fan_eq hc.1 hc.2 (Finset.mem_range.mp hi)]
  rfl

variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z] [Shape X] [Shape Y] [Shape Z]

def direct (a : Pack (X × Z)) (c : Pack (Y × Z)) : Pack (X × Y) :=
  let w := a.width+c.width+layers (Shape.size Z)+2
  let n := Shape.size X
  let m := Shape.size Y
  ⟨w,write w w (n*m) <| addUp (fun i =>
    signedLine w n a.width (col a.width n a.data i) *
      spreadColumn (w*n) m c.width (col c.width m c.data i)) (Shape.size Z)⟩

theorem direct_eq (a : Pack (X × Z)) (c : Pack (Y × Z)) : direct a c = a.mm c := by
  simp only [direct,spreadColumn_eq,Pack.mm,Pack.rows,sliced,mul_one,add_zero]

variable {u : Heights} {d e : ℕ}

def fast (a : Sheet u d) (c : Sheet u e) : Table8 d e :=
  ⟨fun s => direct (a.line s) (c.line s),fun i j => direct (a.plane i) (c.plane j)⟩

theorem fast_ok (a : Sheet u d) (c : Sheet u e) : (fast a c).Correct a c := by
  simp only [fast,direct_eq]
  exact table_ok a c

end Nematic.Batch
