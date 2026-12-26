module

public import Nematic.Filtered

/-!
# Real and imaginary parts of finitely supported test filters
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic.Mask

open Finset Spectral

abbrev Wave := List (Cell × ℤ)

def field (f : Cell → Symbol) (p : Wave) :=
  (p.map fun x => (x.2:ℝ) • f x.1).sum

def eval (f : Cell → ℝ) (p : Wave) :=
  (p.map fun x => (x.2:ℝ) * f x.1).sum

def mass (p : Wave) := (p.map Prod.snd).sum

def merge (x y : Cell × ℤ) : Cell × ℤ := (x.1-y.1,x.2*y.2)
def cross (p q : Wave) : Wave := p.flatMap fun x => q.map (merge x)

@[simp] theorem field_cons (f : Cell → Symbol) (x : Cell × ℤ) (p : Wave) :
    field f (x::p) = (x.2:ℝ) • f x.1 + field f p := by simp [field]

@[simp] theorem eval_cons (f : Cell → ℝ) (x : Cell × ℤ) (p : Wave) :
    eval f (x::p) = (x.2:ℝ) * f x.1 + eval f p := by simp [eval]

@[simp] theorem field_nil (f : Cell → Symbol) : field f [] = 0 := by simp [field]
@[simp] theorem eval_nil (f : Cell → ℝ) : eval f [] = 0 := by simp [eval]
@[simp] theorem field_append (f : Cell → Symbol) (p q : Wave) :
    field f (p++q) = field f p + field f q := by simp [field]

theorem field_map (f : Cell → Symbol) (S : Functional) (p : Wave) :
    S (field f p) = eval (fun x => S (f x)) p := by
  induction p with
  | nil => simp
  | cons x p ih => simp [ih]

theorem eval_mass (p : Wave) : eval (fun _ => 1) p = (mass p:ℝ) := by
  simp [eval,mass,Function.comp_def]

theorem field_trig (p : Wave) : Trig (field cs p) := by
  induction p with
  | nil => simpa using Trig.zero
  | cons x p ih => rw [field_cons]; exact (Trig.scale _ (Trig.wave _)).add ih

theorem field_one (p : Wave) : field cs p 1 = (mass p:ℝ) := by
  induction p with
  | nil => simp [mass]
  | cons x p ih =>
    rw [field_cons,ContinuousMap.add_apply,ContinuousMap.smul_apply,ih]
    simp [mass,cs,plane]

theorem cross_eval (p q : Wave) (k : Zone) :
    field cs (cross p q) k = field cs p k * field cs q k + field sn p k * field sn q k := by
  have ha (x : Cell × ℤ) : field cs (q.map (merge x)) k =
      (x.2:ℝ)*(cs x.1 k * field cs q k + sn x.1 k * field sn q k) := by
    induction q with
    | nil => simp
    | cons y q ih =>
      rw [List.map_cons,field_cons,ContinuousMap.add_apply,ih]
      simp only [field_cons,merge,ContinuousMap.add_apply,ContinuousMap.smul_apply,smul_eq_mul,
        Int.cast_mul,cs_sub]
      ring
  induction p with
  | nil => simp [cross]
  | cons x p ih =>
    rw [cross,List.flatMap_cons,← cross,field_append,ContinuousMap.add_apply,ha,ih]
    simp only [field_cons,ContinuousMap.add_apply,ContinuousMap.smul_apply,smul_eq_mul]
    ring

theorem cross_nn (p : Wave) (k : Zone) : 0 ≤ field cs (cross p p) k := by
  rw [cross_eval]
  exact add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)

theorem cross_bound (p q : Wave) (k : Zone) {m : ℝ} (hm : 0 ≤ m) :
    Real.sqrt (3/4 * m) * (16 * field cs (cross p q) k) ≤
      field cs (cross p p) k + 48 * m * field cs (cross q q) k := by
  let b := Real.sqrt (3/4*m)
  have hb : b^2 = 3/4 * m := Real.sq_sqrt (by positivity)
  have hu (x y : ℝ) : b * (16 * (x*y)) ≤ x*x + 48*m*(y*y) := by
    linarith only [sq_nonneg (x-8*b*y),congrArg (· * y^2) hb]
  rw [cross_eval,cross_eval,cross_eval]
  linarith only [hu (field cs p k) (field cs q k),hu (field sn p k) (field sn q k)]

end Nematic.Mask
