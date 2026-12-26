module

public import Nematic.CompletionC

/-!
# Real quadratic forms for the reflection argument
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic.RP

open Matrix
open scoped ComplexOrder MatrixOrder


structure Positive {V : Type} [AddCommGroup V] [Module ℝ V] (b : V → V → ℝ) : Prop where
  sym : ∀ x y, b x y = b y x
  nn : ∀ x, 0 ≤ b x x
  add : ∀ x y z, b (x+y) z = b x z + b y z
  scale : ∀ (t : ℝ) x y, b (t • x) y = t * b x y

namespace Positive

variable {V : Type} [AddCommGroup V] [Module ℝ V] {b : V → V → ℝ}

theorem add' (h : Positive b) (x y z : V) : b x (y+z) = b x y + b x z := by
  rw [h.sym,h.add,h.sym y,h.sym z]

theorem scale' (h : Positive b) (t : ℝ) (x y : V) : b x (t • y) = t * b x y := by
  rw [h.sym,h.scale,h.sym]

theorem neg (h : Positive b) (x y : V) : b (-x) y = -b x y := by
  simpa using h.scale (-1) x y

theorem sub (h : Positive b) (x y z : V) : b (x-y) z = b x z - b y z := by
  rw [sub_eq_add_neg,h.add,h.neg,sub_eq_add_neg]

theorem sub' (h : Positive b) (x y z : V) : b x (y-z) = b x y - b x z := by
  rw [h.sym,h.sub,h.sym y,h.sym z]

theorem diff (h : Positive b) (x y : V) : b (x-y) (x-y) = b x x + b y y - 2*b x y := by
  rw [h.sub,h.sub',h.sub',h.sym y x]
  ring

theorem sum_le (h : Positive b) (x y : V) : b (x+y) (x+y) ≤ 2 * b x x + 2 * b y y := by
  rw [h.add,h.add',h.add',h.sym y x]
  have hh := h.nn (x-y)
  rw [h.diff] at hh
  linarith

theorem diff_le (h : Positive b) (x y : V) : b (x-y) (x-y) ≤ 2 * b x x + 2 * b y y := by
  rw [sub_eq_add_neg]
  simpa only [h.neg,h.sym y (-y),neg_neg] using h.sum_le x (-y)

theorem cs (h : Positive b) (x y : V) : b x y ^ 2 ≤ b x x * b y y := by
  have hh (t : ℝ) : 0 ≤ b x x * (t*t) + 2*b x y * t + b y y := by
    have hp := h.nn (t • x + y)
    rw [h.add,h.add',h.add',h.scale,h.scale',h.scale,h.scale',h.sym y x] at hp
    linarith
  have he := discrim_le_zero hh
  unfold discrim at he
  linarith

theorem abs_le (h : Positive b) (x y : V) : |b x y| ≤ b x x + b y y := by
  apply abs_le_of_sq_le_sq _ (add_nonneg (h.nn x) (h.nn y))
  nlinarith only [h.cs x y,sq_nonneg (b x x),sq_nonneg (b y y),mul_nonneg (h.nn x) (h.nn y)]

end Positive

abbrev M (I : Type) := Matrix I I ℂ

variable {I : Type} [Fintype I]

def hs (X Y : M I) : ℝ := (X * Yᴴ).trace.re

theorem hs_pos : Positive (hs (I:=I)) where
  sym X Y := by
    have hh := trace_conjTranspose (X * Yᴴ)
    simp only [conjTranspose_mul,conjTranspose_conjTranspose] at hh
    rw [hs,hs,hh,Complex.star_def,Complex.conj_re]
  nn X := (posSemidef_self_mul_conjTranspose X).trace_nonneg.1
  add X Y Z := by simp [hs,add_mul]
  scale t X Y := by simp [hs]

theorem hs_adj (X Y : M I) : hs Xᴴ Yᴴ = hs X Y := by
  rw [hs,conjTranspose_conjTranspose,trace_mul_comm,← hs,hs_pos.sym]

theorem hs_pos_pair {X Y : M I} (hx : X.PosSemidef) (hy : Y.PosSemidef) : 0 ≤ hs X Y := by
  rw [hs,hy.isHermitian.eq]
  exact Mirror.trace_nonneg hx hy

theorem hs_left (A X Y : M I) : hs (A * X) Y = hs X (Aᴴ * Y) := by
  rw [hs,hs,conjTranspose_mul,conjTranspose_conjTranspose,← Matrix.mul_assoc X,trace_mul_cycle X]

theorem hs_right (A X Y : M I) : hs (X * A) Y = hs X (Y * Aᴴ) := by
  rw [hs,hs,conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc]

def sandwich (A X B : M I) := A * X * Bᴴ
def gram (X A B : M I) := hs (sandwich A X B) X

theorem hs_sandwich (A B X Y : M I) :
    hs (sandwich A X B) Y = hs X (sandwich Aᴴ Y Bᴴ) := by
  rw [sandwich,hs_right,hs_left,sandwich,Matrix.mul_assoc]

theorem gram_adjoint (X A B : M I) : gram X Aᴴ Bᴴ = gram X A B := by
  rw [gram,gram,hs_sandwich,conjTranspose_conjTranspose,conjTranspose_conjTranspose,hs_pos.sym]

theorem gram_pos {X : M I} (hx : X.PosSemidef) : Positive (gram X) where
  sym A B := Mirror.cross_symm X A B |>.symm.trans (by rw [hx.isHermitian.eq]; rfl)
  nn A := Mirror.reflected_nonneg hx _
  add A B C := by simp only [gram,sandwich,add_mul,hs_pos.add]
  scale t A B := by simp only [gram,sandwich,smul_mul_assoc,hs_pos.scale]

end Nematic.RP
