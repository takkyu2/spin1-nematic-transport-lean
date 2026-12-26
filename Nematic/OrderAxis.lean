module

public import Nematic.OrderFace

/-!
# Uniaxial components with the same energy density and site means
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic.OrderMean


variable {U : Ultrafilter ℕ} {M : Joint Cell} {ω : State} {J K : ℝ} {A : Mat}

theorem sector_mirror (hu : Expands U) (hm : M ∈ (sector U J K).extremePoints ℝ)
    (ha : Mirror A) (w : Word Cell) (l : List Ind) :
    push A M w l = push A M [] [] * M w l := by
  let d := (size A + 1)⁻¹
  have hn := size_nn A
  have hd : 0 < d := by unfold d; positivity
  have hd' : 0 ≤ 1-d := sub_nonneg.mpr (inv_le_one_of_one_le₀ (by linarith : 1 ≤ size A+1))
  have hN : ‖(d • push A M) [] []‖ < 1 := by
    change ‖d • (push A M [] [])‖ < 1
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hd]
    refine (mul_le_mul_of_nonneg_left (push_bound A (sector_bound hm.1) _ _) hd.le).trans_lt ?_
    rw [mul_one,show d = (size A+1)⁻¹ from rfl,inv_mul_lt_iff₀ (by linarith : 0 < size A+1),mul_one]
    linarith
  have hc : Convex ℝ (sector U J K) := convex_closedConvexHull
  have hp : M + d • push A M ∈ rays (sector U J K) := by
    convert rays_add hc (rays_smul hd' (rays_self hm.1))
      (rays_smul hd.le (sector_plus hu ha hm.1)) using 1
    module
  have hneg := sector_plus hu ha.neg hm.1
  have hn' : push (-A) M = -push A M := by ext : 2; simp [push_apply]
  rw [hn'] at hneg
  have hq : M - d • push A M ∈ rays (sector U J K) := by
    convert rays_add hc (rays_smul hd' (rays_self hm.1))
      (rays_smul hd.le hneg) using 1
    module
  have he := split_extreme (fun _ => sector_unit) hm hN hp hq w l
  simp only [Pi.smul_apply,Complex.real_smul,mul_assoc] at he
  exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hd.ne') he

theorem sector_product (hu : Expands U)
    (hm : M ∈ (sector U J K).extremePoints ℝ) : ProductForm M := by
  intro w l
  induction l using List.reverseRecOn with
  | nil => simp
  | append_singleton l i ih =>
    have he : factorErr M w l i = 0 := factor_err_zero w l
      (fun _ ha => sub_eq_zero.mpr (sector_mirror hu hm ha w l)) i
    rw [show M w (l ++ [i]) = _ from sub_eq_zero.mp he,ih,List.map_append,List.prod_append]
    simp [mul_comm,mul_left_comm]


theorem sector_nonneg (h : M ∈ sector U J K) (f : Joint Cell →L[ℝ] Joint Cell)
    (hf : ∀ η, Minimizes J K η → 0 ≤ (f (joint U η) [] []).re) : 0 ≤ (f M [] []).re := by
  refine lift_closed h (fun N => 0 ≤ (f N [] []).re)
    (isClosed_le continuous_const (by fun_prop)) ?_ hf
  intro x hx y hy a b ha hb _
  simp only [map_add,map_smul,Pi.add_apply,Pi.smul_apply,Complex.add_re,Complex.real_smul,
    Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  exact add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy)

theorem pair (hu : Expands U) (h : Local ω) (A B : Mat)
    (hp : ∀ x y, x ≠ y → 0 ≤ (tailAt (tailAt ω y B) x A []).re) :
    0 ≤ (push A (push B (joint U ω)) [] []).re := by
  have hc := coherent h U
  apply ((hc.push B).move A []).nonneg hu ∅
  intro x _
  have ht (w) := hc.move B w
  simp_rw [base_joint] at ht
  have hh : HasAvg U (fun y => tailAt (tailAt ω y B) x A [])
      (tailAt (base (push B (joint U ω))) x A []) :=
    sum fun i => (ht [(x,i)]).mul (A i.1 i.2)
  exact hh.nonneg hu {x} fun y hy => hp x y (Ne.symm (by simpa using hy))

theorem triple (hu : Expands U) (h : Local ω) (A B D : Mat)
    (hp : ∀ x y z, x ≠ y → y ≠ z → x ≠ z →
      0 ≤ (tailAt (tailAt (tailAt ω z D) y B) x A []).re) :
    0 ≤ (push A (push B (push D (joint U ω))) [] []).re := by
  have hc := coherent h U
  apply (((hc.push D).push B).move A []).nonneg hu ∅
  intro x _
  have hh : HasAvg U (fun y => tailAt (tailAt (base (push D (joint U ω))) y B) x A [])
      (tailAt (base (push B (push D (joint U ω)))) x A []) :=
    sum fun i => ((hc.push D).move B [(x,i)]).mul (A i.1 i.2)
  apply hh.nonneg hu {x}
  intro y hy
  have ht (w) := hc.move D w
  simp_rw [base_joint] at ht
  have hg : HasAvg U (fun z => tailAt (tailAt (tailAt ω z D) y B) x A [])
      (tailAt (tailAt (base (push D (joint U ω))) y B) x A []) :=
    sum fun i => (sum fun j => (ht [(x,i),(y,j)]).mul (B j.1 j.2)).mul (A i.1 i.2)
  apply hg.nonneg hu {x,y}
  intro z hz
  simp at hz hy
  exact hp x y z (Ne.symm hy) (Ne.symm hz.2) (Ne.symm hz.1)

theorem oriented (hu : Expands U) (hj : Interior J K) (hm : M ∈ sector U J K)
    (h : ProductForm M) : Oriented (center M) := by
  have ht := sector_unit hm
  have hl := (min_base hm).1.1
  have hp (A : Mat) (z : ℂ) (N : Joint Cell) : push A (z • N) = z • push A N := by
    ext w l : 2
    simp [push_apply,Finset.mul_sum,mul_left_comm]
  have hs {η} (hη : Minimizes J K η) := hη.signed hj (selected_self hη.1.1)
  constructor
  · ext i j
    simp only [Matrix.conjTranspose_apply,center,Matrix.of_apply,sector_point hu hm,Complex.star_def]
    exact (hl.conj [(0,j,i)]).symm
  · simp only [Matrix.trace,Matrix.diag_apply,center,Matrix.of_apply,sector_point hu hm]
    exact (hl.trace 0 []).trans hl.unit
  · intro R hr a
    rw [orbit_eval]
    simp only [center,Matrix.of_apply,sector_point hu hm]
    exact (hl.turns hr).diag 0 a
  · intro R hr a b
    have e := sector_nonneg hm ((push (blade R (a,b))).comp (push (blade R (a,b))))
      fun η hη => pair hu hη.1.1 _ _ fun x y hxy => ((hs hη).2 R hr).1 x y hxy a b
    simpa only [ContinuousLinearMap.comp_apply,h.eval,hp,Pi.smul_apply,smul_eq_mul,ht,mul_one] using e
  · intro R hr a b c
    have e := sector_nonneg hm ((push (blade R (a,b))).comp ((push (blade R (b,c))).comp
      (push (blade R (c,a))))) fun η hη => triple hu hη.1.1 _ _ _ fun x y z e f g =>
        ((hs hη).2 R hr).2 x y z e f g a b c
    simp only [ContinuousLinearMap.comp_apply,h.eval,hp,Pi.smul_apply,smul_eq_mul,ht,mul_one] at e
    convert e using 2
    ring

def canonical (η : State) (p : ℝ) (n : C → ℝ) : Joint Cell :=
  fun w l => η w * (l.map (axis p n)).prod

def components (J K : ℝ) := {N : Joint Cell | ∃ (η : State) (p : ℝ) (n : C → ℝ),
    Minimizes J K η ∧ p ∈ Set.Icc (0:ℝ) 1 ∧ (∑ i, n i ^ 2) = 1 ∧
      (∀ i : Ind, η [(0,i)] = axis p n i) ∧ N = canonical η p n}

theorem mixture (hu : Expands U) (h : Minimizes J K ω) (hj : Interior J K) :
    joint U ω ∈ closedConvexHull ℝ (components J K) := by
  have hm := member U h
  rw [← closure_convexHull_extremePoints (sector_compact U J K) convex_closedConvexHull] at hm
  apply closure_minimal (convexHull_min _ convex_closedConvexHull) isClosed_closedConvexHull hm
  intro M hM
  have hf := sector_product hu hM
  obtain ⟨p,n,hp,hn,he⟩ := (oriented hu hj hM.1 hf).axis_form
  have hfun : (fun i => M [] [i]) = axis p n := funext fun i => he i
  refine subset_closedConvexHull ⟨_,p,n,min_base hM.1,hp,hn,?_,?_⟩
  · intro i
    rw [base,← sector_point hu hM.1]
    exact congrFun hfun i
  · funext w l
    rw [hf w l,hfun]
    rfl

end Nematic.OrderMean
