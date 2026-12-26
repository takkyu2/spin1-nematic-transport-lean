module

public import Nematic.MaskProduct
public import Nematic.GreenNumbers

/-!
# One-sided integer prices for the constant and the two bond coefficients
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic.Mask

open Finset Spectral

open Enclosure

def priceAt (x : Cell) (c : ℤ) : ℤ := c * (price x:ℤ) + max c 0
def spend (p : Wave) := (p.map fun z => priceAt z.1 z.2).sum
def valid (p : Wave) := ∀ z ∈ p, upper z.1 < 15
instance (p : Wave) : Decidable (valid p) := by unfold valid; infer_instance

variable {p q : Wave} {u w J : ℝ} {ω : State}

theorem priceAt_spec {x : Cell} (hx : upper x < 15) (c : ℤ) :
    (scale:ℝ) * ((c:ℝ) * green (cs x)) ≤ (priceAt x c:ℝ) := by
  obtain ⟨hl,hu⟩ := price_spec x hx
  rcases le_total c 0 with hc | hc
  · have he := mul_le_mul_of_nonpos_left hl (by exact_mod_cast hc : (c:ℝ) ≤ 0)
    simp only [priceAt,max_eq_right hc,add_zero,Int.cast_mul,Int.cast_natCast]
    linarith only [he]
  · have he := mul_le_mul_of_nonneg_left hu (by exact_mod_cast hc : 0 ≤ (c:ℝ))
    simp only [priceAt,max_eq_left hc,Int.cast_add,Int.cast_mul,Int.cast_natCast]
    linarith only [he]

theorem spend_spec (hv : valid p) :
    (scale:ℝ) * green (field cs p) ≤ (spend p:ℝ) := by
  induction p with
  | nil => simp [spend]
  | cons x p ih =>
    specialize ih (fun z hz => hv z (List.mem_cons_of_mem _ hz))
    rw [field_cons,map_add,map_smul,smul_eq_mul,mul_add]
    simpa only [spend,List.map_cons,List.sum_cons,Int.cast_add] using
      add_le_add (priceAt_spec (hv x List.mem_cons_self) x.2) ih

def stars (t : ℤ) (p : Wave) : Wave :=
  p.flatMap fun z =>
    [(z.1,4*z.2),(z.1+step false,t*z.2),(z.1-step false,t*z.2),
      (z.1+step true,t*z.2),(z.1-step true,t*z.2)]

theorem stars_eq (t : ℤ) (p : Wave) :
    field cs (stars t p) =
      (4:ℝ) • ((1 + (t:ℝ) • gamma) * field cs p) := by
  induction p with
  | nil => simp [stars]
  | cons x p ih =>
    rw [stars,List.flatMap_cons,← stars,field_append,ih,field_cons cs x p,mul_add,smul_add]
    congr 1
    rw [add_mul,one_mul,smul_mul_assoc,mul_smul_comm,mul_comm gamma,gamma,mul_smul_comm,mul_add]
    simp only [field_cons,field_nil,Int.cast_mul,Int.cast_ofNat,cs_mul]
    module

def permitted (a : Test) := valid a.source ∧ valid (stars (-1) a.probe) ∧ valid (stars 1 a.probe)
instance (a : Test) : Decidable (permitted a) := by unfold permitted; infer_instance

structure Cost where
  fixed : ℤ
  minus : ℤ
  plus : ℤ
deriving DecidableEq

def tab (a : Test) : Cost :=
  ⟨spend a.source,12 * spend (stars (-1) a.probe),12 * spend (stars 1 a.probe)⟩

def Cost.val (g : Cost) (u w : ℝ) := (g.fixed:ℝ) + u * g.minus + w * g.plus

theorem tab_spec {a : Test} (hv : permitted a) (hu : 0 ≤ u) (hw : 0 ≤ w) :
    (scale:ℝ)*green (bill u w a) ≤ (tab a).val u w := by
  obtain ⟨h1,h2,h3⟩ := hv
  have hp := spend_spec h2
  have hq := spend_spec h3
  rw [stars_eq] at hp hq
  norm_num only [Int.cast_neg,Int.cast_one,neg_smul,one_smul,← sub_eq_add_neg,
    map_smul,smul_eq_mul,add_mul,map_add] at hp hq
  simp only [bill,massAt,add_mul,smul_mul_assoc,map_add,map_smul,smul_eq_mul,
    tab,Cost.val,Int.cast_mul,Int.cast_ofNat]
  linarith only [spend_spec h1,mul_le_mul_of_nonneg_left hp hu,mul_le_mul_of_nonneg_left hq hw]

theorem certified (h : Minimizes J 1 ω) (ht : 0 ≤ 1+2*J) (hu : 0 ≤ -J)
    (hs : PointGroup.Symmetric ω) {a : Test} (ha : Admissible a)
    (hv : permitted a) (hm : 0 ≤ mass a.overlap) :
    (scale:ℝ) * 16 * eval (qCorr ω 0) a.overlap ≤
      (tab a).val (lowCoeff J 1 ω false) (highCoeff J 1 ω false) +
        (scale:ℝ) * 16 * (mass a.overlap : ℝ) * (bragg ω/20) := by
  obtain ⟨hl,hr⟩ := coeff_pos h ht hu (hs.low J 1) (hs.high J 1)
  linarith only [tab_spec hv hl hr,mul_le_mul_of_nonneg_left (allowance h ht hu hs ha hm)
    (Nat.cast_nonneg (α:=ℝ) scale)]

end Nematic.Mask
