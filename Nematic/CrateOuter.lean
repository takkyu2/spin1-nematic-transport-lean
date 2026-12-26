module

public import Nematic.CrateShape

/-!
# Signed tensor products in arbitrary finite dimensions
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic.Crate

open Radix Finset

def layers (n : ℕ) := (n-1).log2 + 1

theorem deep (n : ℕ) : n ≤ 2^layers n := by
  unfold layers
  have : n-1 < 2^((n-1).log2+1) := Nat.lt_log2_self
  omega

def signedLine (w n b x : ℕ) : ℤ :=
  (trim w n (if w=b then x else widen (layers n) b w x):ℤ) - bias w b n

theorem line_spec {w b : ℕ} (hw : 0 < w) (hb : b ≤ w) (n x : ℕ) :
    signedLine w n b x = encode w n (signed b x) := by
  rw [signedLine,mod_row,← encode_nat,bias_eq hw,← encode_sub]
  refine sum_congr rfl fun i hi => ?_
  have he : limb w (if w=b then x else widen (layers n) b w x) i = limb b x i := by
    split
    · subst w; rfl
    · exact widen_eq hw hb ((mem_range.mp hi).trans_le (deep n)) _
  simp only [he,signed]

def col (p n x k : ℕ) := limb (p*n) x k

theorem col_spec {i n : ℕ} (hi : i < n) (p x k : ℕ) :
    signed p (col p n x k) i = signed p x (i+n*k) := by
  change signed p (trim p n (x >>> (p*n*k))) i = _
  rw [signed,signed,limb_mod hi,mul_assoc p n k,limb_right]

def addUp (f : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | n+1 => addUp f n + f n

theorem addUp_spec (f : ℕ → ℤ) (n : ℕ) : addUp f n = ∑ k ∈ range n, f k := by
  induction n with
  | zero => simp [addUp]
  | succ n ih => rw [addUp,ih,sum_range_succ]

def sliced (w n m p q k a b : ℕ) (r : ℕ → ℤ) : ℤ :=
  addUp (fun i => (signedLine w n p (col p n a i) * r i) *
    signedLine (w*n) m q (col q m b i)) k

def sliceSum (n m p q k a b : ℕ) (r : ℕ → ℤ) (j : ℕ) :=
  ∑ i ∈ range k, signed p a (j%n+n*i) * r i * signed q b (j/n+m*i)

theorem sliced_spec {w n m p q : ℕ} (hw : 0<w) (hn : 0<n) (hp : p ≤ w) (hq : q ≤ w)
    (k a b : ℕ) (r : ℕ → ℤ) :
    sliced w n m p q k a b r = encode w (n*m) (sliceSum n m p q k a b r) := by
  have hm := Nat.le_mul_of_pos_right w hn
  rw [sliced,addUp_spec]
  unfold sliceSum encode
  simp_rw [sum_mul]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [line_spec hw hp,line_spec (hw.trans_le hm) (hq.trans hm)]
  have hz : encode w n (signed p (col p n a i)) * r i =
      encode w n (fun j => signed p (col p n a i) j * r i) := by
    simp [encode,sum_mul,mul_right_comm]
  rw [hz,outer,encode]
  refine sum_congr rfl fun j hj => ?_
  exact congrArg (· * ((2:ℤ)^w)^j) (by
    rw [col_spec (Nat.mod_lt j hn),col_spec ((Nat.div_lt_iff_lt_mul hn).mpr
      (by rw [mul_comm]; exact mem_range.mp hj) : j/n < m)])

variable {n m p q k t w : ℕ}

theorem abs_sliced (a b : ℕ) (r : ℕ → ℤ) (hr : ∀ i < k, |r i| ≤ 2^t)
    (j : ℕ) : |sliceSum n m p q k a b r j| ≤ (k:ℤ) * 2^(p+t+q) := by
  refine (abs_sum_le_sum_abs ..).trans ?_
  have hu : ∑ _i ∈ range k, (2:ℤ)^(p+t+q) = (k:ℤ)*2^(p+t+q) := by simp
  rw [← hu]
  refine sum_le_sum fun i hi => ?_
  rw [abs_mul,abs_mul,pow_add,pow_add]
  exact mul_le_mul (mul_le_mul (signed_bound ..) (hr i (mem_range.mp hi))
    (abs_nonneg _) (by positivity)) (signed_bound ..) (abs_nonneg _) (by positivity)

theorem sliced_field (h : p+t+q+layers k+2 ≤ w) (a b : ℕ) (r : ℕ → ℤ)
    (hr : ∀ i < k, |r i| ≤ 2^t) {i j : ℕ} (hi : i < n) (hj : j < m) :
    signed w (write w w (n*m) (sliced w n m p q k a b r)) (i+n*j) =
      ∑ l ∈ range k, signed p a (i+n*l)*r l*signed q b (j+m*l) := by
  have hw : 0 < w := by omega
  rw [sliced_spec hw (by omega) (by omega) (by omega),signed,
    recover hw hw le_rfl _ (fits hi hj),add_sub_cancel_right,sliceSum,
    (address hi j).1,(address hi j).2]
  intro z _
  refine (abs_sliced a b r hr z).trans_lt ?_
  calc
    _ ≤ (2:ℤ)^layers k * 2^(p+t+q) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast deep k) (by positivity)
    _ < _ := by rw [← pow_add]; exact pow_lt_pow_right₀ (by decide) (by omega)

open Shape

variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z] [Shape X] [Shape Y] [Shape Z]


namespace Pack
open Shape


def rows (u : Pack (X × Z)) (v : Pack (Y × Z)) (t : ℕ) (r : ℕ → ℤ) : Pack (X × Y) :=
  let w := u.width+t+v.width+layers (size Z)+2
  ⟨w,write w w (size X * size Y) (sliced w (size X) (size Y) u.width v.width
    (size Z) u.data v.data r)⟩

theorem rows_eq (u : Pack (X × Z)) (v : Pack (Y × Z)) (t : ℕ) (r : ℕ → ℤ)
    (hr : ∀ i < size Z, |r i| ≤ 2^t) (x : X) (y : Y) :
    (rows u v t r).get (x,y) = ∑ z, u.get (x,z) * r (pos z) * v.get (y,z) := by
  exact (sliced_field le_rfl u.data v.data r hr (Shape.lt x) (Shape.lt y)).trans
    (Shape.sum (X:=Z) (fun i => signed u.width u.data (pos x+size X*i)*r i*
      signed v.width v.data (pos y+size Y*i))).symm

def mm (u : Pack (X × Z)) (v : Pack (Y × Z)) : Pack (X × Y) :=
  rows u v 0 (fun _ => 1)

theorem mm_eq (u : Pack (X × Z)) (v : Pack (Y × Z)) (x : X) (y : Y) :
    (mm u v).get (x,y) = ∑ z, u.get (x,z) * v.get (y,z) := by
  rw [mm,rows_eq _ _ _ _ (by simp)]
  simp

end Pack

end Nematic.Crate
