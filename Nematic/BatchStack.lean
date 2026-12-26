module

public import Nematic.BatchPress

/-!
# Reusing padded blocks of columns
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic.Batch

open Radix
open Diagram

open Crate Diagram.Square


/-- One padded array is shared across consecutive columns. -/
def bank (p n a j i : ℕ) : ℕ :=
  col p n (col p (n*32) a j) i

theorem digit_col {i n : ℕ} (hi : i<n) (p a k : ℕ) :
    limb p (col p n a k) i = limb p a (i+n*k) := by
  change limb p (trim p n (a >>> (p*n*k))) i = _
  rw [limb_mod hi,mul_assoc p n k,limb_right]

theorem digit_bank {i n k : ℕ} (hi : i<n) (hk : k<32) (p a j : ℕ) :
    limb p (bank p n a j k) i = limb p (col p n a (32*j+k)) i := by
  have h : i+n*k < n*32 := fits hi hk
  rw [bank,digit_col hi,digit_col h,digit_col hi,add_assoc,mul_assoc n,
    ← mul_add,add_comm k]

def stack (w n p a j i : ℕ) : ℤ :=
  let u := col p (n*32) a j
  let v := widen (layers (n*32)) p w u
  (col w n v i : ℤ) - bias w p n

theorem stack_eq {w p : ℕ} (hw : 0<w) (hp : p ≤ w) (n a j : ℕ) {k : ℕ} (hk : k<32) :
    stack w n p a j k = signedLine w n p (col p n a (32*j+k)) := by
  rw [stack,line_spec hw hp]
  let u := col p (n*32) a j
  let v := widen (layers (n*32)) p w u
  change (trim w n (v >>> (w*n*k)) : ℤ) - bias w p n = _
  rw [mod_row,← encode_nat,bias_eq hw,← encode_sub]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hx := Finset.mem_range.mp hi
  have h : i+n*k < n*32 := fits hx hk
  have hu : limb w (v >>> (w*n*k)) i = limb p (col p n a (32*j+k)) i := by
    unfold v
    rw [mul_assoc w n,limb_right,
      widen_eq hw hp (h.trans_le (deep _)),← digit_col hx]
    exact digit_bank hx hk p a j
  simp only [hu,signed]

def sample (w n b a j k : ℕ) : ℤ :=
  if b*(n+1) ≤ w ∧ b < w then
    let x := bank b n a j k
    let y := (x * splash (w-b) n 1) &&& splash w n (ones b)
    (trim w n y:ℤ) - bias w b n
  else signedLine w n b (col b n a (32*j+k))

theorem sample_eq (w n b a j : ℕ) {k : ℕ} (hk : k<32) :
    sample w n b a j k = signedLine w n b (col b n a (32*j+k)) := by
  rw [sample]
  split
  next hc =>
    let x := bank b n a j k
    have hx : trim b n x = x := by
      unfold x bank col
      rw [trim,limb,Nat.and_assoc,Nat.and_self]
    have he : (x * splash (w-b) n 1) &&& splash w n (ones b) = fan w b n x := by
      have hh : 0 < w-b := by omega
      rw [fan,hx,splash_eq hh,splash_eq hh]
      simp only [row,Finset.mul_sum,one_mul]
    change (trim w n ((x * splash (w-b) n 1) &&& splash w n (ones b)):ℤ) - _ = _
    rw [he,line_spec (by omega) hc.2.le,mod_row,← encode_nat,bias_eq (by omega),← encode_sub]
    exact Finset.sum_congr rfl fun i hi => by
      simp only [x,signed,fan_eq hc.1 hc.2 (Finset.mem_range.mp hi),digit_bank (Finset.mem_range.mp hi) hk]
  rfl

/-- The block number itself is shared by each group of 32 terms. -/
def groupsOf32 (f : ℕ → ℕ → ℤ) (n : ℕ) :=
  addUp (fun j => addUp (f j) 32) (n/32) + addUp (f (n/32)) (n%32)

theorem groupsOf32_eq {f : ℕ → ℕ → ℤ} {g : ℕ → ℤ}
    (ok : ∀ j, ∀ i < 32, f j i = g (32*j+i)) (n : ℕ) :
    groupsOf32 f n = addUp g n := by
  have full (a : ℕ) : addUp (fun j => addUp (f j) 32) a = addUp g (32*a) := by
    induction a with
    | zero => simp [addUp_spec]
    | succ a ih =>
      rw [addUp,ih,Nat.mul_succ,addUp_spec,addUp_spec,addUp_spec,Finset.sum_range_add]
      exact congrArg (_ + ·) <| Finset.sum_congr rfl fun i hi => ok a i (Finset.mem_range.mp hi)
  rw [groupsOf32,full,addUp_spec,addUp_spec,addUp_spec]
  conv_rhs => rw [← Nat.div_add_mod n 32,Finset.sum_range_add]
  exact congrArg (_ + ·) <| Finset.sum_congr rfl fun i hi =>
    ok _ i ((Finset.mem_range.mp hi).trans (Nat.mod_lt _ (by decide)))

variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z] [Shape X] [Shape Y] [Shape Z]

def stackedMM (a : Pack (X × Z)) (c : Pack (Y × Z)) : Pack (X × Y) :=
  let w := a.width+c.width+layers (Shape.size Z)+2
  let n := Shape.size X
  let m := Shape.size Y
  ⟨w,write w w (n*m) <| groupsOf32 (fun j i =>
    stack w n a.width a.data j i *
      sample (w*n) m c.width c.data j i) (Shape.size Z)⟩

theorem stackedMM_eq (a : Pack (X × Z)) (c : Pack (Y × Z)) : stackedMM a c = a.mm c := by
  have hp : a.width ≤ a.width+c.width+layers (Shape.size Z)+2 := by omega
  have hw : 0 < a.width+c.width+layers (Shape.size Z)+2 := by omega
  have he : groupsOf32 (fun j i => stack (a.width+c.width+layers (Shape.size Z)+2) (Shape.size X)
      a.width a.data j i *
      sample ((a.width+c.width+layers (Shape.size Z)+2)*Shape.size X)
        (Shape.size Y) c.width c.data j i) (Shape.size Z) =
      sliced (a.width+c.width+layers (Shape.size Z)+2) (Shape.size X) (Shape.size Y)
        a.width c.width (Shape.size Z) a.data c.data (fun _ => 1) := by
    apply groupsOf32_eq
    intro j i hi
    rw [stack_eq hw hp _ _ _ hi,sample_eq _ _ _ _ _ hi,mul_one]
  simp only [stackedMM,he,Pack.mm,Pack.rows,add_zero]

variable {u : Heights} {d e : ℕ}

def press (a : Sheet u d) (c : Sheet u e) : Table8 d e :=
  ⟨fun s => stackedMM (a.line s) (c.line s),fun i j => stackedMM (a.plane i) (c.plane j)⟩

theorem press_ok (a : Sheet u d) (c : Sheet u e) : (press a c).Correct a c := by
  simp only [press,stackedMM_eq]
  exact table_ok a c

end Nematic.Batch
