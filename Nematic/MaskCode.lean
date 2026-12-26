module

public import Nematic.MaskTest
public import Nematic.RadixOuter

/-!
# Injective positional evaluations of signed two-dimensional masks
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic.Mask

open Finset Spectral

def index (x : Cell) := (x.1+16).toNat + 32*(x.2+16).toNat

def position (i : ℕ) : Cell := (↑(i%32)-16, ↑(i/32)-16)

def narrow (x : Cell) : Prop := -16 ≤ x.1 ∧ x.1 < 16 ∧ -16 ≤ x.2 ∧ x.2 < 16
instance (x : Cell) : Decidable (narrow x) := by unfold narrow; infer_instance

theorem position_index {x : Cell} (h : narrow x) :
    index x < 1024 ∧ position (index x) = x := by
  unfold narrow at h
  refine ⟨by unfold index; omega,?_⟩
  ext <;> simp [position,index] <;> omega

def absMass (p : Wave) := (p.map fun u => u.2.natAbs).sum
def place (w : ℕ) (p : Wave) := (p.map fun u => u.2 * ((2:ℤ)^w)^(index u.1)).sum
def digit (p : Wave) (i : ℕ) :=
  (p.map fun u => if index u.1 = i then u.2 else 0).sum

variable {w : ℕ} {p q : Wave}

@[simp] theorem digit_cons (x : Cell × ℤ) (p : Wave) (i : ℕ) :
    digit (x::p) i = (if index x.1 = i then x.2 else 0) + digit p i := by
  simp [digit]

theorem digit_le (p : Wave) (i : ℕ) : |digit p i| ≤ (absMass p:ℤ) := by
  induction p with
  | nil => simp [digit]
  | cons x p ih =>
    rw [digit_cons,show absMass (x::p) = _ from
      (show absMass (x::p) = x.2.natAbs + absMass p by simp [absMass]),Nat.cast_add]
    exact (abs_add_le _ _).trans (add_le_add (by split <;> simp) ih)

theorem digit_sum {M : Type} [AddCommGroup M] (f : ℕ → M)
    (h : ∀ x ∈ p, narrow x.1) :
    ∑ i ∈ range 1024, digit p i • f i = (p.map fun u => u.2 • f (index u.1)).sum := by
  induction p with
  | nil => simp [digit]
  | cons x p ih =>
    have hx := position_index (h x List.mem_cons_self)
    simp only [digit_cons,add_smul,sum_add_distrib,ite_smul,zero_smul]
    rw [ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]
    simp [hx.1]

theorem place_eq (w : ℕ) (h : ∀ x ∈ p, narrow x.1) :
    place w p = Radix.encode w 1024 (digit p) := by
  simpa [place,Radix.encode] using
    (digit_sum (fun i => ((2:ℤ)^w)^i) h).symm

theorem field_digit (h : ∀ x ∈ p, narrow x.1) (f : Cell → Symbol) :
    field f p = ∑ i ∈ range 1024, digit p i • f (position i) := by
  rw [digit_sum (fun i => f (position i)) h,field]
  congr 1
  exact List.map_congr_left fun x hx => by
    rw [(position_index (h x hx)).2]
    exact Int.cast_smul_eq_zsmul ℝ _ _

theorem recover_digit (hw : 0 < w) (h : ∀ x ∈ p, narrow x.1)
    (hp : absMass p < 2^(w-1)) {i : ℕ} (hi : i < 1024) :
    (Radix.limb w (Radix.write w w 1024 (place w p)) i:ℤ) = digit p i + 2^(w-1) := by
  rw [place_eq w h]
  exact Radix.recover hw hw le_rfl (fun j _ => (digit_le p j).trans_lt (by exact_mod_cast hp)) hi

theorem place_sound (hw : 0 < w)
    (hp : ∀ x ∈ p, narrow x.1) (hq : ∀ x ∈ q, narrow x.1)
    (hu : absMass p < 2^(w-1)) (hv : absMass q < 2^(w-1))
    (hz : place w p = place w q) (f : Cell → Symbol) :
    field f p = field f q := by
  rw [field_digit hp,field_digit hq]
  refine sum_congr rfl fun i hi => ?_
  have ha := recover_digit hw hp hu (mem_range.mp hi)
  rw [hz,recover_digit hw hq hv (mem_range.mp hi)] at ha
  rw [add_right_cancel ha]

end Nematic.Mask
