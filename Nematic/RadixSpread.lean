module

public import Nematic.RadixSwap

/-!
# Bit spreading for columns of short integers and control masks
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic.Radix

open Finset

variable {a b i j n d x : ℕ}

theorem even (b x i : ℕ) :
    limb b x (2*i) = limb (b*2) x i % 2^b := by
  rw [limb_eq,limb_eq,← pow_mul (2:ℕ) b,← pow_mul (2:ℕ) (b*2),mul_assoc,
    Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow _ (by omega))]

theorem odd (b x i : ℕ) :
    limb b x (2*i+1) = limb (b*2) x i / 2^b := by
  rw [limb_eq,limb_eq,pow_succ,← pow_mul (2:ℕ) b,← pow_mul (2:ℕ) (b*2),mul_assoc,
    ← Nat.div_div_eq_div_mul,show (2:ℕ)^(b*2) = 2^b*2^b by rw [mul_two,pow_add],
    Nat.mod_mul_right_div_self]

def weave (a b n x : ℕ) :=
  let mask := splash (b*2) n (ones a)
  (x &&& mask) ||| (((x >>> a) &&& mask) <<< b)

theorem weave_eq (hi : i < n) (hb : 0 < b) (hab : a ≤ b) (x : ℕ) :
    limb b (weave a b n x) (2*i) = limb (b*2) x i % 2^a ∧
    limb b (weave a b n x) (2*i+1) = (limb (b*2) x i / 2^a) % 2^a := by
  let m := splash (b*2) n (ones a)
  have ht (x : ℕ) (j : ℕ) (hj : j < n) :
      limb b (x &&& m) (2*j) = limb (b*2) x j % 2^a ∧
      limb b (x &&& m) (2*j+1) = 0 := by
    rw [even,odd,limb_and]
    dsimp [m]
    rw [limb_splash (by omega) (ones_lt (by omega)) hj,ones_eq,
      Nat.and_two_pow_sub_one_eq_mod]
    have hp : limb (b*2) x j % 2^a < 2^b :=
      (Nat.mod_lt _ (by positivity)).trans_le (Nat.pow_le_pow_right (by decide) hab)
    exact ⟨Nat.mod_eq_of_lt hp,Nat.div_eq_of_lt hp⟩
  unfold weave
  rw [limb_or,limb_or]
  have hs (y j : ℕ) : limb b (y <<< b) j = if 1 ≤ j then limb b y (j-1) else 0 := by
    simpa using limb_left b y j 1
  change limb b (x &&& m) (2*i) ||| limb b (((x >>> a) &&& m) <<< b) (2*i) = _ ∧
    limb b (x &&& m) (2*i+1) ||| limb b (((x >>> a) &&& m) <<< b) (2*i+1) = _
  rw [(ht x i hi).1,(ht x i hi).2,hs,hs,ite_eq_left (by omega : 1 ≤ 2*i+1),
    Nat.add_sub_cancel,(ht _ i hi).1,Nat.zero_or]
  constructor
  · cases i with
    | zero => simp
    | succ i =>
      rw [ite_eq_left (by omega : 1 ≤ 2*(i+1)),show 2*(i+1)-1=2*i+1 by omega,
        (ht _ i (by omega)).2,Nat.or_zero]
  have h := slice hi (by omega : 0 < b*2) (by omega : a+a ≤ b*2) x
  rw [extract,limb_and,limb_splash (by omega) (ones_lt (by omega)) hi,ones_eq,
    Nat.and_two_pow_sub_one_eq_mod] at h
  exact h

def spread (a b : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, n, x => extract b n x 0 a
  | d+1, n, x => spread a b d (2*n) (weave (a*(1 <<< d)) (b*(1 <<< d)) n x)

theorem spread_eq (hb : 0 < b) (hab : a ≤ b) (hi : i < n) (hj : j < 2^d) (x : ℕ) :
    limb b (spread a b d n x) (i*2^d+j) = limb a (limb (b*2^d) x i) j := by
  induction d generalizing i j n x with
  | zero =>
    have hz : j = 0 := by simpa using hj
    simp only [hz,pow_zero,mul_one,add_zero,spread,slice hi hb (show 0+a ≤ b by omega)]
    simp [limb_eq]
  | succ d ih =>
    have hs : (1:ℕ) <<< d = 2^d := by rw [Nat.shiftLeft_eq,one_mul]
    have hw := weave_eq hi (by positivity : 0 < b*2^d) (Nat.mul_le_mul_right _ hab) x
    rw [spread,hs,pow_succ,← mul_assoc b]
    rw [pow_succ] at hj
    rcases lt_or_ge j (2^d) with he | he
    · rw [show i*(2^d*2)+j=2*i*2^d+j by ring,ih (by omega : 2*i<2*n) he,hw.1,pow_mul (2:ℕ) a,
        ← trim_eq]
      exact limb_mod he _ _
    let k := j-2^d
    have hk : k < 2^d := by dsimp [k]; omega
    rw [show i*(2^d*2)+j=(2*i+1)*2^d+k by
          dsimp [k]; rw [add_mul,one_mul,mul_comm 2 i,← mul_assoc,mul_right_comm]; omega,
      ih (by omega : 2*i+1<2*n) hk,hw.2,pow_mul (2:ℕ) a,← trim_eq,limb_mod hk]
    rw [limb_eq,limb_eq,Nat.div_div_eq_div_mul,← pow_add,show 2^d+k=j by dsimp [k]; omega]

    rw [limb_eq]

def widen (d a b x : ℕ) := spread a b d 1 x

theorem widen_eq (hb : 0 < b) (hab : a ≤ b) (hi : i < 2^d) (x : ℕ) :
    limb b (widen d a b x) i = limb a x i := by
  have hs := spread_eq hb hab (by decide : 0 < 1) hi x
  rw [zero_mul,zero_add,limb_eq (b*2^d) x,pow_zero,Nat.div_one] at hs
  apply hs.trans
  rw [limb_eq,limb_eq]
  have he := Nat.mul_le_mul_right (2^d) hab
  have hg := Nat.mul_le_mul_left a (show i+1 ≤ 2^d from hi)
  have hh := Nat.mod_mod_of_dvd x (Nat.pow_dvd_pow 2 (hg.trans he))
  rw [pow_mul (2:ℕ) a,pow_succ] at hh
  rw [← Nat.mod_mul_right_div_self,hh,Nat.mod_mul_right_div_self]

/-- The lower end of each pair records the outward move. The upper
    end records the return move at the same stride. Unused bits are ignored. -/
def woven (w d a : ℕ) : List (ℕ × ℕ) :=
  let x := widen d d w a
  let step := fun (j : ℕ) (back : Bool) =>
    let k : ℕ := 1 <<< j
    let mask := splash (2*k*w) (1 <<< (d-(j+1))) (splash w k 1)
    (k, (x >>> (if back then j+w*k else j)) &&& mask)
  (List.range d).map (fun j => step j false) ++
    (List.range (d-1)).reverse.map (fun j => step j true)

/-- A single instruction with offset zero denotes the whole network.
    Other lists specify the swaps one layer at a time. -/
def orders (w d : ℕ) : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [(0, a)] => woven w d a
  | s => s.map fun p => (p.1, widen d 1 w p.2)

/-- Every list is safe, even with out-of-range offsets. -/
def route (w d : ℕ) (s : List (ℕ × ℕ)) (x : ℕ) :=
  (orders w d s).foldl (fun y g => swap w (1 <<< d) g.1 g.2 y) x

theorem route_sum {w : ℕ} {M : Type} [AddCommMonoid M] (hw : 0 < w) (d : ℕ)
    (s : List (ℕ × ℕ)) (x : ℕ) (f : ℕ → M) :
    ∑ i ∈ range (2^d), f (limb w (route w d s x) i) =
      ∑ i ∈ range (2^d), f (limb w x i) := by
  unfold route
  generalize orders w d s = t
  induction t generalizing x with
  | nil => rfl
  | cons a t ih => rw [List.foldl_cons,ih,Nat.shiftLeft_eq,one_mul,swap_sum hw]

end Nematic.Radix
