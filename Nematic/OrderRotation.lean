module

public import Nematic.OrderTensor

/-!
# Equivariance of the joint order law at every degree
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic.OrderMean

open Matrix MeasureTheory

def spinChange (R : RMat) (m : List Ind → ℂ) : List Ind → ℂ
  | [] => m []
  | i::l => ∑ j, entry R i j * spinChange R (fun t => m (j::t)) l

def rotate (R : RMat) (M : Joint Cell) : Joint Cell := fun w l =>
  turn R (fun v => spinChange R (M v) l) w

variable {U : Ultrafilter ℕ} {ω : State} {M : Joint Cell} {R : RMat} {μ : Measure Axes}

theorem avg_change {F : Cell → List Ind → ℂ} {m : List Ind → ℂ}
    (h : ∀ l, HasAvg U (fun x => F x l) (m l)) (R : RMat) (l : List Ind) :
    HasAvg U (fun x => spinChange R (F x) l) (spinChange R m l) := by
  induction l generalizing F m with
  | nil => simpa only [spinChange] using h []
  | cons i l ih =>
    simp only [spinChange]
    exact sum fun j => (ih (F:=fun x t => F x (j::t)) (m:=fun t => m (j::t))
      (fun t => h (j::t))).mul (entry R i j)

theorem Coherent.rotate (h : Coherent U M) (R : RMat) :
    Coherent U (OrderMean.rotate R M) := by
  intro w i l
  induction w generalizing M with
  | nil =>
    simp only [OrderMean.rotate,List.nil_append,turn,spinChange]
    exact sum fun j => (avg_change (F:=fun x => M [(x,j)]) (m:=fun t => M [] (j::t))
      (fun t => h [] j t) R l).mul (entry R i j)
  | cons z w ih =>
    obtain ⟨x,b⟩ := z
    have hc (j) : Coherent U (fun v => M ((x,j)::v)) := fun v i t => h ((x,j)::v) i t
    simp only [OrderMean.rotate,List.cons_append,turn]
    exact sum fun j => (ih (hc j)).mul (entry R b j)

theorem isotropic_moments (h : Local ω) (hi : Isotropic ω) (U : Ultrafilter ℕ) (hr : Frame R)
    (l : List Ind) :
    spinChange R (joint U ω []) l = joint U ω [] l := by
  have he : rotate R (joint U ω) = joint U ω := by
    refine ((coherent h U).rotate R).ext (coherent h U) ?_
    funext w
    simp only [base,rotate,spinChange,joint,hi R hr]
  have hm := congrFun (congrFun he []) l
  simpa only [rotate,turn] using hm

def moved (R : RMat) (n : C → ℝ) (i : C) := ∑ j, R i j * n j

theorem moved_unit (hr : Frame R) {n : C → ℝ} (hn : ∑ i, n i^2 = 1) :
    ∑ i, moved R n i ^ 2 = 1 := by
  have he (i) : moved R n i ^2 = ∑ j, ∑ k, (R i j*R i k)*(n j*n k) := by
    simp only [moved,sq,Finset.sum_mul,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  simp_rw [he]
  rw [Finset.sum_comm]
  refine Eq.trans (b:=∑ j, n j^2) (Finset.sum_congr rfl fun j _ => ?_) hn
  rw [Finset.sum_comm]
  simp [← Finset.sum_mul,hr.contract,ite_mul,sq]

def moveAxis (hr : Frame R) (z : Axes) : Axes :=
  ⟨(z.val.1,moved R z.val.2),z.property.1,moved_unit hr z.property.2⟩

theorem move_continuous (hr : Frame R) : Continuous (moveAxis hr) := by
  unfold moveAxis moved
  fun_prop

theorem move_entry (hr : Frame R) (z : Axes) (i : Ind) :
    mon (moveAxis hr z) [i] = ∑ j, (entry R i j).re * mon z [j] := by
  obtain ⟨b,c⟩ := i
  have hh (x y : C) :
      (entry R (b,c) (x,y)).re * mon z [(x,y)] =
        (if x=y then (1-z.val.1)/3 * (R b x * R c x) else 0) +
          z.val.1 * (R b x * z.val.2 x) * (R c y * z.val.2 y) := by
    rw [mon_one,entry,Complex.ofReal_re]
    dsimp only
    split_ifs with hx
    · subst y; ring
    ring
  rw [mon_one,Fintype.sum_prod_type]
  simp only [hh,Finset.sum_add_distrib,Finset.sum_ite_eq,Finset.mem_univ,ite_true,
    ← Finset.mul_sum,← Finset.sum_mul]
  have h := hr.inv.contract b c
  simp only [transpose_apply] at h
  rw [h]
  simp [moveAxis,moved,mul_ite]

theorem mon_cons (z : Axes) (i : Ind) (l : List Ind) :
    mon z (i::l) = mon z [i] * mon z l := by simp [mon,axis]

theorem spin_integral [IsFiniteMeasure μ] {m : List Ind → ℂ} {u : Axes → ℝ}
    (hu : Continuous u) (hm : ∀ l, (m l).re = ∫ z, u z * mon z l ∂μ)
    (hr : Frame R) (l : List Ind) :
    (spinChange R m l).re = ∫ z, u z * mon (moveAxis hr z) l ∂μ := by
  induction l generalizing m u with
  | nil => simpa [spinChange,mon] using hm []
  | cons i l ih =>
    have hh (j : Ind) : (spinChange R (fun t => m (j::t)) l).re =
        ∫ z, (u z * mon z [j]) * mon (moveAxis hr z) l ∂μ := by
      apply ih (hu.mul (mon_cont [j]))
      intro t
      simp only [hm,mon_cons _ j t,Pi.mul_apply,mul_assoc]
    have he (z) : u z * mon (moveAxis hr z) (i::l) =
        ∑ j, (entry R i j).re * (u z * mon z [j] * mon (moveAxis hr z) l) := by
      rw [mon_cons,move_entry]
      simp only [Finset.sum_mul,Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    have hi (j : Ind) : Integrable (fun z =>
        (entry R i j).re * (u z * mon z [j] * mon (moveAxis hr z) l)) μ :=
      (continuous_const.mul ((hu.mul (mon_cont [j])).mul
        ((mon_cont l).comp (move_continuous hr)))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hr' (j) : (entry R i j).im = 0 := rfl
    simp only [spinChange,Complex.re_sum,Complex.mul_re,hr',zero_mul,sub_zero,hh,he,
      integral_finsetSum _ (fun j _ => hi j),integral_const_mul]

theorem Law.rotate (hl : Law (joint U ω) μ) (h : Local ω) (hi : Isotropic ω) (hr : Frame R) :
    Law (joint U ω) (μ.map (moveAxis hr)) := by
  have := hl.1
  have hc := move_continuous hr
  refine ⟨⟨by rw [Measure.map_apply hc.measurable MeasurableSet.univ]; simp⟩,fun l => ?_⟩
  rw [integral_map hc.measurable.aemeasurable (mon_cont l).measurable.aestronglyMeasurable]
  have hh := spin_integral (m:=joint U ω []) (μ:=μ) (u:=fun _ => 1)
    continuous_const (by simpa using hl.2) hr l
  simpa only [isotropic_moments h hi U hr,one_mul] using hh

end Nematic.OrderMean
